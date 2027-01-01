/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.InterlacingCutSign
import LGTLean.Gauge.Z2Chains
import LGTLean.Net.ProductFormula.MomentGrowth
import LGTLean.Net.SiteAction
import LGTLean.Reduction.BoxEntropy
import LGTLean.Reduction.PositionSign

/-!
# The gap after an auxiliary `ℤ₂` field on a graph of positions is added

Let `K` be the space of the functions that are fixed by operators `U_i` that do not change the
parities at the positions, such as the gauge transformations of a group. The map `J` of
`LGTLean/Reduction/PositionParity.lean`, followed by the sign `W` of
`LGTLean/Reduction/PositionSign.lean`, maps `K`, in one sector, onto the functions that obey the
Gauss law of the auxiliary field, are fixed by the lifted operators, and change by the sign of `W`
if a plaquette of `Γ` is added to `ε` (`LGT.PositionParity.dressedSubspace`). This needs that every
closed set of edges of `Γ` is a sum of plaquettes. So **a gap on `K` in the sector is a gap for the
dressed Hamiltonian** (`LGT.PositionParity.isGappedGroundStateOn_dress_lift`).

**`W` increases the entropy by at most `log 2` for every edge of the boundary**
(`LGT.PositionParity.configEntropy_dress_le`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.Z2Chains LGT.InterlacingSign
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*}

/-- The qubits of the edges in a configuration. -/
def edgeBits (K : S ⊕ F → α × Bool) : F → Bool := fun f ↦ (K (.inr f)).2

@[simp] theorem edgeBits_addEdges (o : α) (ε : F → Bool) (k : S → α) :
    edgeBits (addEdges o ε k) = ε := rfl

variable [Fintype F] [DecidableEq F]

/-! ### Operators that do not change the parities -/

section Lifted

variable [DecidableEq P] {Γ : Lattice P F} {w : P → (S → α) → ℂ} {o : α}

omit [DecidableEq F] in
/-- An operator that does not change the parities preserves the sector. -/
theorem ShiftsParity.mem_sector {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    (h : ShiftsParity Γ w (fun _ ↦ false) T) {ψ : ConfigL2 S α} (hψ : ψ ∈ sector Γ w) :
    T ψ ∈ sector Γ w := by
  -- `ψ` and `T ψ` are given by their images under `J`
  have h1 : ∀ k, (∀ ε, ¬IsSolution Γ w ε k) → T ψ k = 0 := fun k hk ↦ by
    have h2 : ∀ j, T (ketL2 j) k ≠ 0 → ψ j = 0 := fun j hj ↦ hψ j fun ε hε ↦ hk ε fun x ↦ by
      rw [h j k hj x, vertexSign_zero, one_mul, hε x]
    have h3 : T ψ k = ∑' j, T (ketL2 j) k * ψ j := by
      have h4 := (hasSum_smul_ketL2 ψ).mapL ((lp.evalCLM ℂ (fun _ : S → α ↦ ℂ) 2 k) ∘L T)
      refine Eq.trans h4.tsum_eq.symm (tsum_congr fun j ↦ ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [h3]
    refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    by_cases hj : T (ketL2 j) k = 0
    · rw [hj, zero_mul]
    · rw [h2 j hj, mul_zero]
  exact h1

variable {I Q : Type*} (Γ w o)

/-- **The functions on the range of `J`** that are fixed by the operators `U'_i`: the idle factors
are idle, `ε` obeys the Gauss law, and the function does not change if a plaquette is added. -/
def liftedSubspace (plaq : Q → Σ x : P, Γ.Path x x)
    (U' : I → ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)) :
    Submodule ℂ (ConfigL2 (S ⊕ F) (α × Bool)) where
  carrier := {φ | (∀ K, ¬IsIdle o K → φ K = 0) ∧
    (∀ ε k, ¬IsSolution Γ w ε k → φ (addEdges o ε k) = 0) ∧
    (∀ p ε k, φ (addEdges o (addBits ε (pathBits (plaq p).2)) k) = φ (addEdges o ε k)) ∧
    ∀ i, U' i φ = φ}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ map_zero _⟩
  add_mem' h h' := ⟨fun K hK ↦ by rw [lp.coeFn_add, Pi.add_apply, h.1 K hK, h'.1 K hK, add_zero],
    fun ε k hk ↦ by rw [lp.coeFn_add, Pi.add_apply, h.2.1 ε k hk, h'.2.1 ε k hk, add_zero],
    fun p ε k ↦ by rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, h.2.2.1, h'.2.2.1],
    fun i ↦ by rw [map_add, h.2.2.2, h'.2.2.2]⟩
  smul_mem' c φ h := ⟨fun K hK ↦ by rw [lp.coeFn_smul, Pi.smul_apply, h.1 K hK, smul_zero],
    fun ε k hk ↦ by rw [lp.coeFn_smul, Pi.smul_apply, h.2.1 ε k hk, smul_zero],
    fun p ε k ↦ by rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, h.2.2.1],
    fun i ↦ by rw [map_smul, h.2.2.2]⟩

variable {Γ w o} {plaq : Q → Σ x : P, Γ.Path x x} {U : I → ConfigL2 S α →L[ℂ] ConfigL2 S α}
  {U' : I → ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}

theorem lift_mem_liftedSubspace (hU : ∀ i ψ, U' i (lift Γ w o ψ) = lift Γ w o (U i ψ))
    {ψ : ConfigL2 S α} (hψ : ∀ i, U i ψ = ψ) :
    lift Γ w o ψ ∈ liftedSubspace Γ w o plaq U' := by
  classical
  refine ⟨fun K hK ↦ lift_of_not_isIdle ψ hK, fun ε k hk ↦ ?_, fun p ε k ↦ ?_, fun i ↦ ?_⟩
  · rw [lift_addEdges, ite_eq_right hk, mul_zero]
  · rw [lift_addEdges, lift_addEdges]
    have h1 : ∀ x, vertexSign Γ (pathBits (plaq p).2) x = 1 := fun x ↦ by
      rw [vertexSign_pathBits, Bool.xor_self]; rfl
    have h2 : IsSolution Γ w (addBits ε (pathBits (plaq p).2)) k ↔ IsSolution Γ w ε k := by
      refine ⟨fun h ↦ ?_, fun h ↦ h.add_closed h1⟩
      have h3 := h.add_closed h1
      rwa [addBits_addBits_cancel] at h3
    rw [if_congr h2 rfl rfl]
  · rw [hU, hψ]

theorem colift_of_mem_liftedSubspace (hfill : IsFilledBy Γ plaq)
    (hU : ∀ i ψ, U' i (lift Γ w o ψ) = lift Γ w o (U i ψ))
    (hs : ∀ i, ShiftsParity Γ w (fun _ ↦ false) (U i))
    {φ : ConfigL2 (S ⊕ F) (α × Bool)} (hφ : φ ∈ liftedSubspace Γ w o plaq U') :
    (∀ i, U i (colift Γ w o φ) = colift Γ w o φ) ∧ lift Γ w o (colift Γ w o φ) = φ := by
  have hJ : lift Γ w o (colift Γ w o φ) = φ := lift_colift hφ.1 hφ.2.1 fun ε ζ k hζ ↦
    hfill (fun ε ↦ φ (addEdges o ε k)) (fun p ε ↦ hφ.2.2.1 p ε k) ε ζ hζ
  refine ⟨fun i ↦ ?_, hJ⟩
  have h1 := hU i (colift Γ w o φ)
  rw [hJ, hφ.2.2.2 i] at h1
  rw [← colift_lift (o := o) ((hs i).mem_sector (colift_mem (o := o) φ)), ← h1]

/-- **The gap of the enlarged system.** -/
theorem isGappedGroundStateOn_lift (hfill : IsFilledBy Γ plaq)
    (hU : ∀ i ψ, U' i (lift Γ w o ψ) = lift Γ w o (U i ψ))
    (hs : ∀ i, ShiftsParity Γ w (fun _ ↦ false) (U i)) {K : Submodule ℂ (ConfigL2 S α)}
    (hK : ∀ ψ, ψ ∈ K ↔ ∀ i, U i ψ = ψ) {d : (S → α) → ℝ} {d' : (S ⊕ F → α × Bool) → ℝ}
    (hd : ∀ ε k, d' (addEdges o ε k) = d k) {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    {T' : ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}
    (hT : ∀ ψ, T' (lift Γ w o ψ) = lift Γ w o (T ψ)) {Ω : ConfigL2 S α} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn (K ⊓ sector Γ w) d T Ω E₀ Δ) :
    IsGappedGroundStateOn (liftedSubspace Γ w o plaq U') d' T' (lift Γ w o Ω) E₀ Δ :=
  hΩ.map_isometry (R := colift Γ w o) (fun _ hx ψ ↦ inner_lift hx.2 ψ)
    (fun x hx ↦ lift_mem_liftedSubspace hU ((hK x).1 hx.1))
    (fun y hy ↦ by
      have h1 := colift_of_mem_liftedSubspace hfill hU hs hy
      exact ⟨⟨(hK _).2 h1.1, colift_mem y⟩, h1.2⟩)
    (fun _ hy ↦ finite_support_colift hy) (fun _ _ hη ↦ lift_diag hd hη) hT

end Lifted

/-! ### The sign -/

section Dress

variable [LinearOrder P] [Fintype P] (Γ : Lattice P F)

omit [DecidableEq F] in
theorem norm_eq_one_of_mul_self {z : ℂ} (hz : z * z = 1) : ‖z‖ = 1 := by
  rcases mul_self_eq_one_iff.1 hz with h | h <;> rw [h] <;> simp

/-- **The multiplication with the sign `W`** of the edges. -/
def dress : ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool) :=
  extendL2 (configBasisL2 (S ⊕ F) (α × Bool))
    (diagonalEnd (configBasisL2 (S ⊕ F) (α × Bool)) fun K ↦ edgeSign Γ (edgeBits K))

variable {Γ}

theorem dress_apply (φ : ConfigL2 (S ⊕ F) (α × Bool)) (K : S ⊕ F → α × Bool) :
    dress Γ φ K = edgeSign Γ (edgeBits K) * φ K :=
  extendL2_diagonalEnd_apply zero_le_one
    (fun K ↦ (norm_eq_one_of_mul_self (edgeSign_mul_self (Γ := Γ) (edgeBits K))).le) φ K

theorem dress_dress (φ : ConfigL2 (S ⊕ F) (α × Bool)) : dress Γ (dress Γ φ) = φ :=
  lp.ext (funext fun K ↦ by
    rw [dress_apply, dress_apply, ← mul_assoc, edgeSign_mul_self, one_mul])

theorem inner_dress (φ χ : ConfigL2 (S ⊕ F) (α × Bool)) :
    ⟪dress Γ φ, dress Γ χ⟫_ℂ = ⟪φ, χ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun K ↦ ?_
  have h1 := norm_eq_one_of_mul_self (edgeSign_mul_self (Γ := Γ) (edgeBits K))
  have h2 := Complex.mul_conj' (edgeSign Γ (edgeBits K))
  rw [h1, Complex.ofReal_one, one_pow] at h2
  rw [dress_apply, dress_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  linear_combination (χ K * (starRingEnd ℂ) (φ K)) * h2

theorem norm_dress (φ : ConfigL2 (S ⊕ F) (α × Bool)) : ‖dress Γ φ‖ = ‖φ‖ := by
  have h1 := inner_dress (Γ := Γ) φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)

/-- The sign commutes with the restriction to a set of configurations. -/
theorem cut_dress (A : Set (S ⊕ F → α × Bool)) (φ : ConfigL2 (S ⊕ F) (α × Bool)) :
    cut A (dress Γ φ) = dress Γ (cut A φ) :=
  lp.ext (funext fun K ↦ by
    rw [dress_apply]
    by_cases hK : K ∈ A
    · rw [cut_apply_of_mem hK, cut_apply_of_mem hK, dress_apply]
    · rw [cut_apply_of_notMem hK, cut_apply_of_notMem hK, mul_zero])

variable {w : P → (S → α) → ℂ} {o : α} {I Q : Type*} {plaq : Q → Σ x : P, Γ.Path x x}
  {U : I → ConfigL2 S α →L[ℂ] ConfigL2 S α}
  {U' : I → ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}

variable (Γ w o plaq U') in
/-- **The states of the enlarged system without strings.** -/
def dressedSubspace : Submodule ℂ (ConfigL2 (S ⊕ F) (α × Bool)) :=
  (liftedSubspace Γ w o plaq U').comap (dress Γ).toLinearMap

/-- **The gap of the enlarged system without strings.** -/
theorem isGappedGroundStateOn_dress_lift (hfill : IsFilledBy Γ plaq)
    (hU : ∀ i ψ, U' i (lift Γ w o ψ) = lift Γ w o (U i ψ))
    (hs : ∀ i, ShiftsParity Γ w (fun _ ↦ false) (U i)) {K : Submodule ℂ (ConfigL2 S α)}
    (hK : ∀ ψ, ψ ∈ K ↔ ∀ i, U i ψ = ψ) {d : (S → α) → ℝ} {d' : (S ⊕ F → α × Bool) → ℝ}
    (hd : ∀ ε k, d' (addEdges o ε k) = d k) {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    {T' : ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}
    (hT : ∀ ψ, dress Γ (T' (dress Γ (lift Γ w o ψ))) = lift Γ w o (T ψ))
    {Ω : ConfigL2 S α} {E₀ Δ : ℝ} (hΩ : IsGappedGroundStateOn (K ⊓ sector Γ w) d T Ω E₀ Δ) :
    IsGappedGroundStateOn (dressedSubspace Γ w o plaq U') d' T'
      (dress Γ (lift Γ w o Ω)) E₀ Δ := by
  have h1 := isGappedGroundStateOn_lift (T' := dress Γ ∘L T' ∘L dress Γ) hfill hU hs hK hd
    (fun ψ ↦ hT ψ) hΩ
  refine h1.map_isometry (R := dress Γ) (fun _ _ ψ ↦ inner_dress _ ψ) (fun x hx ↦ ?_)
    (fun y hy ↦ ⟨hy, dress_dress y⟩) (fun y hy ↦ hy.subset fun K hK h ↦ hK ?_)
    (fun ψ η h K ↦ ?_) fun ψ ↦ ?_
  · change dress Γ (dress Γ x) ∈ liftedSubspace Γ w o plaq U'
    rwa [dress_dress]
  · rw [dress_apply, h, mul_zero]
  · rw [dress_apply, dress_apply, h]
    ring
  · exact (dress_dress _).symm

/-- **The conditions on the states without strings**, if the operators `U'_i` commute with the
sign: the condition for a plaquette is changed by the sign of `W`. -/
theorem mem_dressedSubspace_iff (hc : ∀ i, Commute (U' i) (dress Γ))
    {φ : ConfigL2 (S ⊕ F) (α × Bool)} : φ ∈ dressedSubspace Γ w o plaq U' ↔
      (∀ K, ¬IsIdle o K → φ K = 0) ∧ (∀ ε k, ¬IsSolution Γ w ε k → φ (addEdges o ε k) = 0) ∧
      (∀ p ε k, edgeSign Γ (addBits ε (pathBits (plaq p).2)) * edgeSign Γ ε *
        φ (addEdges o (addBits ε (pathBits (plaq p).2)) k) = φ (addEdges o ε k)) ∧
      ∀ i, U' i φ = φ := by
  have hne : ∀ ε : F → Bool, edgeSign Γ ε ≠ 0 := fun ε h ↦ by
    have h1 := edgeSign_mul_self (Γ := Γ) ε
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  change ((∀ K, ¬IsIdle o K → dress Γ φ K = 0) ∧
    (∀ ε k, ¬IsSolution Γ w ε k → dress Γ φ (addEdges o ε k) = 0) ∧
    (∀ p ε k, dress Γ φ (addEdges o (addBits ε (pathBits (plaq p).2)) k) =
      dress Γ φ (addEdges o ε k)) ∧ ∀ i, U' i (dress Γ φ) = dress Γ φ) ↔ _
  simp only [dress_apply, edgeBits_addEdges, mul_eq_zero, hne, false_or]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (forall_congr' fun i ↦ ?_)))
  · refine forall_congr' fun p ↦ forall_congr' fun ε ↦ forall_congr' fun k ↦ ?_
    have h1 := edgeSign_mul_self (Γ := Γ) ε
    constructor
    · intro h
      linear_combination edgeSign Γ ε * h + φ (addEdges o ε k) * h1
    · intro h
      linear_combination edgeSign Γ ε * h - (edgeSign Γ (addBits ε (pathBits (plaq p).2)) *
        φ (addEdges o (addBits ε (pathBits (plaq p).2)) k)) * h1
  · have h1 : U' i (dress Γ φ) = dress Γ (U' i φ) := DFunLike.congr_fun (hc i).eq φ
    rw [h1]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    rw [← dress_dress (Γ := Γ) (U' i φ), h, dress_dress]

/-- **The entropy after the sign**: at most `log 2` more for every edge between `A` and its
complement, if the positions in `A` come first and an edge belongs to the side of its first end. -/
theorem configEntropy_dress_le [DecidableEq S] {A : Finset P} (hA : ∀ x ∈ A, ∀ y ∉ A, x < y)
    {R : Finset (S ⊕ F)} (hR : ∀ f, .inr f ∈ R ↔ Γ.src f ∈ A)
    {φ : ConfigL2 (S ⊕ F) (α × Bool)} (hφ : ‖φ‖ = 1) :
    configEntropy (dress Γ φ) R ≤
      configEntropy φ R + ENNReal.ofReal ((Γ.crossing A).card * Real.log 2) := by
  classical
  -- the sites that carry the edges in the statement for a lattice gauge theory
  let R' : Finset (F ⊕ P) := Finset.univ.filter fun s ↦ ∃ f, s = .inl f ∧ .inr f ∈ R
  have hR' : ∀ f, .inl f ∈ R' ↔ .inr f ∈ R := fun f ↦ by simp [R']
  obtain ⟨J, K, β, γ, u, v, hcard, hu, hv, h1⟩ :=
    exists_configSign_eq_mul (Λ := Γ) (s := bitSign) (m := Unit) bitSign_mul_self hA
      (S := R') fun f ↦ (hR' f).trans (hR f)
  let x' : ({s // s ∈ R} → α × Bool) → {s // s ∈ R'} → Bool × Unit := fun x s ↦
    match s with
    | ⟨.inl f, h⟩ => ((x ⟨.inr f, (hR' f).1 h⟩).2, ())
    | ⟨.inr _, _⟩ => (false, ())
  let y' : ({s // s ∉ R} → α × Bool) → {s // s ∉ R'} → Bool × Unit := fun y s ↦
    match s with
    | ⟨.inl f, h⟩ => ((y ⟨.inr f, fun h' ↦ h ((hR' f).2 h')⟩).2, ())
    | ⟨.inr _, _⟩ => (false, ())
  have key : splitMatrix (dress Γ φ) R =
      fun x y ↦ u (x' x) (β (y' y)) * (v (y' y) (γ (x' x)) * splitMatrix φ R x y) := by
    funext x y
    rw [splitMatrix, dress_apply, ← mul_assoc, ← h1]
    refine congrArg (· * splitMatrix φ R x y) ?_
    rw [edgeSign, configSign]
    congr 1
    funext f
    congr 1
    by_cases h : .inr f ∈ R
    · rw [edgeBits, dite_eq_left h, dite_eq_left ((hR' f).2 h)]
    · rw [edgeBits, dite_eq_right h, dite_eq_right fun h' ↦ h ((hR' f).1 h')]
  rw [configEntropy, key]
  refine (SiteEntropy.entanglementEntropy_controlled_le (sum_norm_sq_splitMatrix_le hφ R)
    (fun y ↦ β (y' y)) (fun x ↦ γ (x' x)) (u := fun x q ↦ u (x' x) q) (v := fun y q ↦ v (y' y) q)
    (fun x q ↦ (norm_eq_one_of_mul_self (hu _ q)).le)
    fun y q ↦ (norm_eq_one_of_mul_self (hv _ q)).le).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
    ← hcard]
  push_cast
  rw [Real.log_pow, Real.log_pow, add_mul, add_comm (K.card * Real.log 2 : ℝ)]
  rfl

end Dress

end PositionParity

end LGT

end
