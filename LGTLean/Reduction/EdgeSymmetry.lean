/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EdgeDressing

/-!
# The conditions on the dressed states as fixed points of involutions

The states without strings of a system with an auxiliary `ℤ₂` field on a graph `Γ` of positions
(`LGT.PositionParity.dressedSubspace`) are the common fixed points of

* the signs of the idle factors (`LGT.PositionParity.idleEnd`);
* the Gauss laws of the auxiliary field (`LGT.PositionParity.gaussEnd`);
* the flips of the edges of the plaquettes of `Γ`, times the change of the sign `W`
  (`LGT.PositionParity.fluxEnd`);
* the lifted operators `U'_i`.

The first three are self-adjoint involutions, and the flips commute with each other, with the Gauss
laws, and with the dressed terms (`LGT.PositionParity.commute_fluxEnd_edgeEnd`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.YangMills.MatterSites
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [Fintype F] [DecidableEq F]

local notation "𝐂" => configBasisL2 (S ⊕ F) (α × Bool)

/-- The configuration with the qubits `δ` added. -/
def addToEdges (δ : F → Bool) (K : S ⊕ F → α × Bool) : S ⊕ F → α × Bool :=
  Sum.elim (fun s ↦ K (.inl s)) fun f ↦ ((K (.inr f)).1, xor (K (.inr f)).2 (δ f))

omit [Fintype F] [DecidableEq F] in
theorem edgeBits_addToEdges (δ : F → Bool) (K : S ⊕ F → α × Bool) :
    edgeBits (addToEdges δ K) = addBits (edgeBits K) δ := rfl

omit [Fintype F] [DecidableEq F] in
theorem addToEdges_addToEdges (δ δ' : F → Bool) (K : S ⊕ F → α × Bool) :
    addToEdges δ (addToEdges δ' K) = addToEdges δ' (addToEdges δ K) :=
  funext fun s ↦ by
    rcases s with s | f
    · rfl
    · exact Prod.ext rfl (by
        change xor (xor (K (.inr f)).2 (δ' f)) (δ f) = xor (xor (K (.inr f)).2 (δ f)) (δ' f)
        rw [Bool.xor_assoc, Bool.xor_comm (δ' f), Bool.xor_assoc])

omit [Fintype F] [DecidableEq F] in
theorem addToEdges_self (δ : F → Bool) (K : S ⊕ F → α × Bool) :
    addToEdges δ (addToEdges δ K) = K :=
  funext fun s ↦ by
    rcases s with s | f
    · rfl
    · exact Prod.ext rfl (by
        change xor (xor (K (.inr f)).2 (δ f)) (δ f) = _
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false])

omit [Fintype F] in
theorem flipEdges_eq (R : Finset F) (K : S ⊕ F → α × Bool) :
    flipEdges R K = addToEdges (bitsOf R) K := rfl

/-! ### Diagonal signs -/

/-- A diagonal operator fixes a function if and only if the function vanishes where the value is not
one. -/
theorem extendL2_diagonalEnd_eq_iff {X : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis X ℂ M} {s : X → ℂ} (hs : ∀ x, s x * s x = 1) (φ : ℓ²(X, ℂ)) :
    extendL2 B (diagonalEnd B s) φ = φ ↔ ∀ x, s x ≠ 1 → φ x = 0 := by
  have h1 : ∀ x, extendL2 B (diagonalEnd B s) φ x = s x * φ x := fun x ↦
    extendL2_diagonalEnd_apply zero_le_one (fun x ↦ (norm_eq_one_of_mul_self (hs x)).le) φ x
  constructor
  · intro h x hx
    have h2 := h1 x
    rw [h] at h2
    by_contra h0
    exact hx (mul_right_cancel₀ h0 (h2.symm.trans (one_mul _).symm))
  · intro h
    refine lp.ext (funext fun x ↦ ?_)
    rw [h1]
    by_cases hx : s x = 1
    · rw [hx, one_mul]
    · rw [h x hx, mul_zero]

/-- A product of diagonal operators of the sites. -/
theorem isSiteProduct_diagonalEnd {𝔼 X M : Type*} [Fintype 𝔼] [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis X ℂ M} {s : (𝔼 → X) → ℂ} {d : 𝔼 → X → ℂ} (h : ∀ k, s k = ∏ y, d y (k y)) :
    IsSiteProduct B (diagonalEnd (configBasisL2 𝔼 X) s) fun y ↦ diagonalEnd B (d y) :=
  fun J K ↦ by
    classical
    simp only [diagonalEnd_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, ← h]
    congr 1
    split_ifs with hK
    · subst hK
      simp
    · obtain ⟨y, hy⟩ := Function.ne_iff.1 hK
      exact (Finset.prod_eq_zero (Finset.mem_univ y) (ite_eq_right hy)).symm

/-- The state of a site or an edge is idle: the qubit of a site, the state of an edge. -/
def IsIdleAt (o : α) (y : S ⊕ F) (l : α × Bool) : Prop :=
  Sum.elim (fun _ ↦ l.2 = false) (fun _ ↦ l.1 = o) y

open Classical in
/-- The sign of the idle factor at `y`. -/
def idleSignAt (o : α) (y : S ⊕ F) (l : α × Bool) : ℂ := if IsIdleAt o y l then 1 else -1

omit [Fintype F] [DecidableEq F] in
theorem idleSignAt_mul_self (o : α) (y : S ⊕ F) (l : α × Bool) :
    idleSignAt o y l * idleSignAt o y l = 1 := by
  rw [idleSignAt]
  split_ifs <;> norm_num

/-- **The sign of the idle factor** at `y`. -/
def idleEnd (o : α) (y : S ⊕ F) : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) :=
  diagonalEnd (configBasisL2 (S ⊕ F) (α × Bool)) fun K ↦ idleSignAt o y (K y)

variable [LinearOrder P] {Γ : Lattice P F} {w : P → (S → α) → ℂ} {o : α}

/-- The sign of the Gauss law at the position `x`. -/
def gaussSign (Γ : Lattice P F) (w : P → (S → α) → ℂ) (x : P) (K : S ⊕ F → α × Bool) : ℂ :=
  (w x fun s ↦ (K (.inl s)).1) * vertexSign Γ (edgeBits K) x

variable (Γ w) in
/-- **The Gauss law of the auxiliary field** at the position `x`, as an operator. -/
def gaussEnd (x : P) : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) :=
  diagonalEnd (configBasisL2 (S ⊕ F) (α × Bool)) (gaussSign Γ w x)

omit [DecidableEq F] in
theorem gaussSign_mul_self (hw : ∀ x k, w x k * w x k = 1) (x : P) (K : S ⊕ F → α × Bool) :
    gaussSign Γ w x K * gaussSign Γ w x K = 1 := by
  rw [gaussSign]
  linear_combination (vertexSign Γ (edgeBits K) x * vertexSign Γ (edgeBits K) x) * hw x _ +
    vertexSign_mul_self (Λ := Γ) (edgeBits K) x

/-! ### The flips -/

variable [Fintype P]

variable (S α Γ) in
/-- **The flip of the edges `δ`, times the change of the sign `W`.** -/
def fluxEnd (δ : F → Bool) : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) :=
  (configBasisL2 (S ⊕ F) (α × Bool)).constr ℂ fun K ↦
    (edgeSign Γ (addBits (edgeBits K) δ) * edgeSign Γ (edgeBits K)) •
      configBasisL2 (S ⊕ F) (α × Bool) (addToEdges δ K)

theorem fluxEnd_basis (δ : F → Bool) (K : S ⊕ F → α × Bool) : fluxEnd S α Γ δ (𝐂 K) =
    (edgeSign Γ (addBits (edgeBits K) δ) * edgeSign Γ (edgeBits K)) • 𝐂 (addToEdges δ K) := by
  rw [fluxEnd, Module.Basis.constr_basis]

theorem fluxEnd_mul_self (δ : F → Bool) : fluxEnd S α Γ δ * fluxEnd S α Γ δ = 1 :=
  (𝐂).ext fun K ↦ by
    rw [mul_apply_eq_comp, fluxEnd_basis, map_smul, fluxEnd_basis, addToEdges_self,
      edgeBits_addToEdges, addBits_addBits_cancel, smul_smul, one_apply_eq_self]
    have h1 := edgeSign_mul_self (Γ := Γ) (edgeBits K)
    have h2 := edgeSign_mul_self (Γ := Γ) (addBits (edgeBits K) δ)
    have h3 : edgeSign Γ (addBits (edgeBits K) δ) * edgeSign Γ (edgeBits K) *
        (edgeSign Γ (edgeBits K) * edgeSign Γ (addBits (edgeBits K) δ)) = 1 := by
      linear_combination edgeSign Γ (addBits (edgeBits K) δ) *
        edgeSign Γ (addBits (edgeBits K) δ) * h1 + h2
    rw [h3, one_smul]

theorem commute_fluxEnd (δ δ' : F → Bool) :
    Commute (fluxEnd S α Γ δ) (fluxEnd S α Γ δ') := by
  have key : ∀ δ δ' K, fluxEnd S α Γ δ (fluxEnd S α Γ δ' (𝐂 K)) =
      (edgeSign Γ (addBits (addBits (edgeBits K) δ') δ) * edgeSign Γ (edgeBits K)) •
        𝐂 (addToEdges δ (addToEdges δ' K)) := fun δ δ' K ↦ by
    rw [fluxEnd_basis, map_smul, fluxEnd_basis, edgeBits_addToEdges, smul_smul]
    congr 1
    linear_combination edgeSign Γ (addBits (addBits (edgeBits K) δ') δ) *
      edgeSign Γ (edgeBits K) * edgeSign_mul_self (Γ := Γ) (addBits (edgeBits K) δ')
  refine (𝐂).ext fun K ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, key, key, addToEdges_addToEdges δ δ',
    addBits_assoc (edgeBits K) δ δ', addBits_assoc' (edgeBits K) δ δ']

/-- **The flips of closed sets of edges commute with the Gauss laws.** -/
theorem commute_fluxEnd_gaussEnd {δ : F → Bool} (hδ : ∀ x, vertexSign Γ δ x = 1) (x : P) :
    Commute (fluxEnd S α Γ δ) (gaussEnd Γ w x) :=
  (𝐂).ext fun K ↦ by
    have h1 : gaussSign Γ w x (addToEdges δ K) = gaussSign Γ w x K := by
      rw [gaussSign, gaussSign, edgeBits_addToEdges, vertexSign_addBits, hδ, mul_one]
      rfl
    rw [mul_apply_eq_comp, mul_apply_eq_comp, gaussEnd, diagonalEnd_basis, map_smul, fluxEnd_basis,
      map_smul, diagonalEnd_basis, h1, smul_comm]

/-- The flips commute with the signs of the idle factors. -/
theorem commute_fluxEnd_idleEnd (δ : F → Bool) (y : S ⊕ F) :
    Commute (fluxEnd S α Γ δ) (idleEnd o y) :=
  (𝐂).ext fun K ↦ by
    have h1 : idleSignAt o y (addToEdges δ K y) = idleSignAt o y (K y) := by
      rcases y with s | f <;> rfl
    rw [mul_apply_eq_comp, mul_apply_eq_comp, idleEnd, diagonalEnd_basis, map_smul, fluxEnd_basis,
      map_smul, diagonalEnd_basis, h1, smul_comm]

/-- **The flips of closed sets of edges commute with the operators of the edges in the dressed
terms**: the flips of an empty set or of one edge `f`, with the signs of the edges that dress it. -/
theorem commute_fluxEnd_edgeEnd {δ : F → Bool} (hδ : ∀ x, vertexSign Γ δ x = 1) {R : Finset F}
    (hR : R = ∅ ∨ ∃ f, R = {f}) :
    Commute (fluxEnd S α Γ δ) (edgeEnd S α R (R.biUnion Γ.dressing)) := by
  -- the signs in terms of `W` and of the Gauss laws
  obtain ⟨I, hI⟩ : ∃ I : Finset P, ∀ ε : F → Bool, ∏ g ∈ R.biUnion Γ.dressing, bitSign (ε g) =
      edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ x ∈ I, vertexSign Γ ε x := by
    rcases hR with rfl | ⟨f, rfl⟩
    · have h0 : bitsOf (∅ : Finset F) = fun _ ↦ false := funext fun f ↦ by simp [bitsOf]
      exact ⟨∅, fun ε ↦ by rw [h0, addBits_zero, edgeSign_mul_self]; simp⟩
    · have h0 : bitsOf ({f} : Finset F) = oneBit f := funext fun g ↦ by simp [bitsOf, oneBit]
      refine ⟨Γ.interval f, fun ε ↦ ?_⟩
      have h1 := edgeSign_mul_edgeSign (Γ := Γ) (S := Empty) (α := Unit)
        (w := fun x _ ↦ vertexSign Γ ε x) (ε := ε) (k := fun _ ↦ ()) (fun _ ↦ rfl) f
      rw [h0, Finset.singleton_biUnion, h1]
      have h2 := edgeSign_mul_self (Γ := Γ) ε
      have h3 := edgeSign_mul_self (Γ := Γ) (addBits ε (oneBit f))
      linear_combination -(∏ g ∈ Γ.dressing f, bitSign (ε g)) *
        (edgeSign Γ (addBits ε (oneBit f)) * edgeSign Γ (addBits ε (oneBit f)) * h2 + h3)
  refine (𝐂).ext fun K ↦ ?_
  have h4 : ∏ x ∈ I, vertexSign Γ (addBits (edgeBits K) δ) x =
      ∏ x ∈ I, vertexSign Γ (edgeBits K) x :=
    Finset.prod_congr rfl fun x _ ↦ by rw [vertexSign_addBits, hδ, mul_one]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, edgeEnd_basis, map_smul, fluxEnd_basis, fluxEnd_basis,
    map_smul, edgeEnd_basis, flipEdges_eq, flipEdges_eq, addToEdges_addToEdges δ, smul_smul,
    smul_smul, edgeBits_addToEdges, edgeBits_addToEdges, hI, hI, h4,
    addBits_assoc (edgeBits K) δ (bitsOf R), addBits_assoc' (edgeBits K) δ (bitsOf R)]
  congr 1
  have h2 := edgeSign_mul_self (Γ := Γ) (addBits (edgeBits K) (bitsOf R))
  have h3 := edgeSign_mul_self (Γ := Γ) (addBits (edgeBits K) δ)
  linear_combination (∏ x ∈ I, vertexSign Γ (edgeBits K) x) * edgeSign Γ (edgeBits K) *
    edgeSign Γ (addBits (edgeBits K) (addBits δ (bitsOf R))) * (h2 - h3)

/-- The flips commute with the operators of the sites. -/
theorem commute_liftEnd_fluxEnd (X : Module.End ℂ ((S → α) →₀ ℂ)) (δ : F → Bool) :
    Commute (liftEnd F X) (fluxEnd S α Γ δ) := by
  let g : Frame S α F → Frame S α F := fun r ↦ (r.1, fun f ↦ ((r.2 f).1, xor (r.2 f).2 (δ f)))
  let c : Frame S α F → ℂ := fun r ↦ edgeSign Γ (addBits (fun f ↦ (r.2 f).2) δ) *
    edgeSign Γ fun f ↦ (r.2 f).2
  have h1 : ∀ r x, fluxEnd S α Γ δ (frameEnd r x) = c r • frameEnd (g r) x := fun r x ↦ by
    have h2 : fluxEnd S α Γ δ ∘ₗ frameEnd r = c r • frameEnd (g r) :=
      (configBasisL2 S α).ext fun k ↦ by
        rw [LinearMap.comp_apply, frameEnd_basis, fluxEnd_basis, LinearMap.smul_apply,
          frameEnd_basis]
        have h3 : addToEdges δ (frameEmb r k) = frameEmb (g r) k :=
          funext fun s ↦ by rcases s with s | f <;> rfl
        rw [h3]
        rfl
    exact LinearMap.congr_fun h2 x
  refine end_ext fun r k ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, map_smul, liftEnd_frameEnd, liftEnd_frameEnd, h1]

end PositionParity

end LGT

end
