/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EdgeLift
import LGTLean.Reduction.PositionParityGap

/-!
# Terms of a Hamiltonian dressed with flips and signs of edges

* `LGT.PositionParity.edgeEnd` flips the qubits of the edges in a set and multiplies by the signs of
  the edges in another set. It is a product of unitary operators of single edges
  (`LGT.PositionParity.isSiteProduct_edgeEnd`).
* `LGT.PositionParity.isSiteTerm_dressedEnd`: a term made of operators on single sites, times such
  an operator, is a term made of operators on single sites and edges.
* **The terms with strings** (`LGT.PositionParity.dressedEnd_dress_lift`): let `T` change the
  parities at the boundary of the edges in `R`, and let `T = χ_ε Y` on the functions that obey the
  Gauss law with `ε`, where `χ_ε` is the change of the sign `W` from `ε` to `ε + R` times the signs
  of the edges in `Z`. Then `W J T = Y' W J`, with `Y'` the operator `Y` dressed with the flips `R`
  and the signs `Z`. So the string in `T` is absorbed.

The file mentions no gauge theory.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.Z2Chains
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace LocalCutoff

/-- **A product of contractions** over the sites is a sum of one product. -/
theorem IsSiteProduct.isProductSum {𝔼 κ M : Type*} [Fintype 𝔼] [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis κ ℂ M} {X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {A : 𝔼 → Module.End ℂ M}
    (h : IsSiteProduct B X A) {C : ℝ} (hC : 0 ≤ C) (hX : IsL2Bounded (configBasisL2 𝔼 κ) X C)
    (hA : ∀ s, IsL2Bounded B (A s) 1) {S : Finset 𝔼} (hS : ∀ s ∉ S, A s = 1) :
    IsProductSum S X 1 := by
  refine ⟨⟨C, hC, hX⟩, Unit, inferInstance, fun _ ↦ 1, fun _ s ↦ extendL2 B (A s), by simp, by simp,
    fun _ s ↦ norm_extendL2_le zero_le_one (hA s), fun _ s hs ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only
    rw [hS s hs]
    exact extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
  · rw [← toL2_configBasisL2, extendL2_toL2 hX, toL2_apply, h, Fintype.sum_unique, one_mul]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← toL2_basis_eq_ketL2 (b := B), extendL2_toL2 (hA s), toL2_apply]

end LocalCutoff

namespace PositionParity

variable {S α P F : Type*}

/-! ### One qubit -/

section Qubit

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (B : Module.Basis α ℂ M)

/-- **The operator of one edge**: the flip of the qubit if `r` is set, after the sign of the qubit
if `z` is set. -/
def qubitOp (r z : Bool) : Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)) :=
  (qubitBasis B).constr ℂ fun l ↦
    (if z then bitSign l.2 else 1) • qubitBasis B (l.1, xor l.2 r)

variable {B}

theorem qubitOp_basis (r z : Bool) (l : α × Bool) : qubitOp B r z (qubitBasis B l) =
    (if z then bitSign l.2 else 1) • qubitBasis B (l.1, xor l.2 r) := by
  rw [qubitOp, Module.Basis.constr_basis]

theorem qubitOp_false : qubitOp B false false = 1 :=
  (qubitBasis B).ext fun l ↦ by rw [qubitOp_basis, Bool.xor_false]; exact one_smul _ _

/-- The adjoint of `qubitOp`. -/
def qubitOpAdjoint (B : Module.Basis α ℂ M) (r z : Bool) : Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)) :=
  (if r && z then (-1 : ℂ) else 1) • qubitOp B r z

theorem qubitOpAdjoint_mul (r z : Bool) : qubitOpAdjoint B r z * qubitOp B r z = 1 :=
  (qubitBasis B).ext fun l ↦ by
    obtain ⟨a, t⟩ := l
    rw [mul_apply_eq_comp, qubitOpAdjoint, LinearMap.smul_apply, qubitOp_basis, map_smul,
      qubitOp_basis, one_apply_eq_self]
    cases r <;> cases z <;> cases t <;> simp [bitSign]

theorem qubitOp_mul_adjoint (r z : Bool) : qubitOp B r z * qubitOpAdjoint B r z = 1 := by
  rw [qubitOpAdjoint, mul_smul_comm, ← smul_mul_assoc]
  exact qubitOpAdjoint_mul r z

theorem isAdjoint_qubitOp (r z : Bool) :
    IsAdjoint (qubitBasis B) (qubitOp B r z) (qubitOpAdjoint B r z) := by
  classical
  refine isAdjoint_iff.2 fun l l' ↦ ?_
  obtain ⟨a, t⟩ := l
  obtain ⟨a', t'⟩ := l'
  rw [qubitOpAdjoint, LinearMap.smul_apply, qubitOp_basis, qubitOp_basis, map_smul, map_smul,
    map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : a = a'
  · subst h
    cases r <;> cases z <;> cases t <;> cases t' <;> simp [bitSign]
  · simp [h, Ne.symm h]

theorem isL2Bounded_qubitOp (r z : Bool) : IsL2Bounded (qubitBasis B) (qubitOp B r z) 1 :=
  isL2Bounded_of_mem_isometrySubmonoid
    ((isAdjoint_qubitOp r z).mem_isometrySubmonoid (qubitOpAdjoint_mul r z))

end Qubit

/-! ### The operators of the edges -/

/-- The set `R` of edges as the values of the qubits. -/
def bitsOf [DecidableEq F] (R : Finset F) : F → Bool := fun f ↦ decide (f ∈ R)

/-- The configuration with the qubits of the edges in `R` flipped. -/
def flipEdges [DecidableEq F] (R : Finset F) (K : S ⊕ F → α × Bool) : S ⊕ F → α × Bool :=
  Sum.elim (fun s ↦ K (.inl s)) fun f ↦ ((K (.inr f)).1, xor (K (.inr f)).2 (bitsOf R f))

variable [DecidableEq F] (R Z : Finset F)

local notation "𝐂" => configBasisL2 (S ⊕ F) (α × Bool)

variable (S α) in
/-- **The flips of the edges in `R` after the signs of the edges in `Z`.** -/
def edgeEnd : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) :=
  (configBasisL2 (S ⊕ F) (α × Bool)).constr ℂ fun K ↦
    (∏ g ∈ Z, bitSign (edgeBits K g)) • configBasisL2 (S ⊕ F) (α × Bool) (flipEdges R K)

variable {R Z}

theorem edgeEnd_basis (K : S ⊕ F → α × Bool) :
    edgeEnd S α R Z (𝐂 K) = (∏ g ∈ Z, bitSign (edgeBits K g)) • 𝐂 (flipEdges R K) := by
  rw [edgeEnd, Module.Basis.constr_basis]

/-- **The operators of the edges commute with those of the sites.** -/
theorem commute_liftEnd_edgeEnd (X : Module.End ℂ ((S → α) →₀ ℂ)) :
    Commute (liftEnd F X) (edgeEnd S α R Z) := by
  -- the flip as a change of the data of the frame
  let g : Frame S α F → Frame S α F := fun r ↦
    (r.1, fun f ↦ ((r.2 f).1, xor (r.2 f).2 (bitsOf R f)))
  have h1 : ∀ r x, edgeEnd S α R Z (frameEnd r x) =
      (∏ e ∈ Z, bitSign (r.2 e).2) • frameEnd (g r) x := fun r x ↦ by
    have h2 : edgeEnd S α R Z ∘ₗ frameEnd r = (∏ e ∈ Z, bitSign (r.2 e).2) • frameEnd (g r) :=
      (configBasisL2 S α).ext fun k ↦ by
        rw [LinearMap.comp_apply, frameEnd_basis, edgeEnd_basis, LinearMap.smul_apply,
          frameEnd_basis]
        have h3 : flipEdges R (frameEmb r k) = frameEmb (g r) k :=
          funext fun s ↦ by rcases s with s | f <;> rfl
        rw [h3]
        rfl
    exact LinearMap.congr_fun h2 x
  refine end_ext fun r k ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, map_smul, liftEnd_frameEnd, liftEnd_frameEnd, h1]

section Product

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {B : Module.Basis α ℂ M} [Fintype S] [Fintype F]

/-- The factors of `edgeEnd`. -/
def edgeFactors (S : Type*) (B : Module.Basis α ℂ M) (R Z : Finset F) :
    S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)) :=
  Sum.elim (fun _ ↦ 1) fun f ↦ qubitOp B (bitsOf R f) (bitsOf Z f)

theorem isSiteProduct_edgeEnd :
    IsSiteProduct (qubitBasis B) (edgeEnd S α R Z) (edgeFactors S B R Z) := fun J K ↦ by
  classical
  rw [edgeEnd_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Fintype.prod_sum_type]
  simp only [edgeFactors, Sum.elim_inl, Sum.elim_inr, one_apply_eq_self, Module.Basis.repr_self,
    qubitOp_basis, map_smul, _root_.smul_apply, Finsupp.single_apply, smul_eq_mul]
  have h1 : (∏ f, if bitsOf Z f then bitSign (K (.inr f)).2 else 1) =
      ∏ g ∈ Z, bitSign (edgeBits K g) := by
    simp only [bitsOf, decide_eq_true_eq]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  rw [Finset.prod_mul_distrib, h1]
  by_cases h : J = flipEdges R K
  · subst h
    have h2 : (∏ s, if flipEdges R K (.inl s) = K (.inl s) then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun s _ ↦ ite_eq_left rfl
    have h3 : (∏ f, if flipEdges R K (.inr f) =
        ((K (.inr f)).1, xor (K (.inr f)).2 (bitsOf R f)) then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun f _ ↦ ite_eq_left rfl
    rw [ite_eq_left rfl, h2, h3, one_mul]
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨s | f, hs⟩ := Function.ne_iff.1 h
    · rw [Finset.prod_eq_zero (i := s) (Finset.mem_univ s) (ite_eq_right hs), zero_mul]
    · rw [Finset.prod_eq_zero (i := f) (s := (Finset.univ : Finset F)) (Finset.mem_univ f)
        (ite_eq_right hs), mul_zero, mul_zero]

variable (S α R Z) in
/-- The adjoint of `edgeEnd`. -/
def edgeEndAdjoint : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) :=
  (∏ f, if bitsOf R f && bitsOf Z f then (-1 : ℂ) else 1) • edgeEnd S α R Z

/-- The factors of the adjoint. -/
def edgeFactorsAdjoint (S : Type*) (B : Module.Basis α ℂ M) (R Z : Finset F) :
    S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)) :=
  Sum.elim (fun _ ↦ 1) fun f ↦ qubitOpAdjoint B (bitsOf R f) (bitsOf Z f)

theorem isSiteProduct_edgeEndAdjoint : IsSiteProduct (qubitBasis B) (edgeEndAdjoint S α R Z)
    (edgeFactorsAdjoint S B R Z) := fun J K ↦ by
  rw [edgeEndAdjoint, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
    isSiteProduct_edgeEnd (B := B), Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [edgeFactors, edgeFactorsAdjoint, Sum.elim_inl, Sum.elim_inr, qubitOpAdjoint,
    LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  ring

omit [Fintype S] [Fintype F] in
theorem edgeFactors_unitary (s : S ⊕ F) :
    IsAdjoint (qubitBasis B) (edgeFactors S B R Z s) (edgeFactorsAdjoint S B R Z s) ∧
      edgeFactorsAdjoint S B R Z s * edgeFactors S B R Z s = 1 ∧
      edgeFactors S B R Z s * edgeFactorsAdjoint S B R Z s = 1 := by
  rcases s with s | f
  · exact ⟨.one, one_mul 1, one_mul 1⟩
  · exact ⟨isAdjoint_qubitOp _ _, qubitOpAdjoint_mul _ _, qubitOp_mul_adjoint _ _⟩

omit [Fintype S] [Fintype F] in
theorem edgeFactors_eq_one {s : S ⊕ F}
    (hs : s ∉ (R ∪ Z).map (Function.Embedding.inr (α := S))) : edgeFactors S B R Z s = 1 := by
  rcases s with s | f
  · rfl
  · have h1 : f ∉ R ∪ Z := fun h ↦ hs (Finset.mem_map_of_mem _ h)
    rw [Finset.mem_union, not_or] at h1
    simp only [edgeFactors, Sum.elim_inr, bitsOf, h1.1, h1.2, decide_false]
    exact qubitOp_false

theorem isL2Bounded_edgeEnd : IsL2Bounded 𝐂 (edgeEnd S α R Z) 1 :=
  (isSiteProduct_edgeEnd (B := (Finsupp.basisSingleOne : Module.Basis α ℂ (α →₀ ℂ)))).isL2Bounded
    isSiteProduct_edgeEndAdjoint (fun s ↦ (edgeFactors_unitary s).1)
      fun s ↦ (edgeFactors_unitary s).2.1

theorem isAdjoint_edgeEnd : IsAdjoint 𝐂 (edgeEnd S α R Z) (edgeEndAdjoint S α R Z) :=
  (isSiteProduct_edgeEnd (B := (Finsupp.basisSingleOne : Module.Basis α ℂ (α →₀ ℂ)))).isAdjoint
    isSiteProduct_edgeEndAdjoint fun s ↦ (edgeFactors_unitary s).1

theorem isProductSum_edgeEnd :
    IsProductSum ((R ∪ Z).map Function.Embedding.inr) (edgeEnd S α R Z) 1 := by
  refine (isSiteProduct_edgeEnd (B := (Finsupp.basisSingleOne :
    Module.Basis α ℂ (α →₀ ℂ)))).isProductSum zero_le_one isL2Bounded_edgeEnd (fun s ↦ ?_)
      fun s hs ↦ edgeFactors_eq_one hs
  exact isL2Bounded_of_mem_isometrySubmonoid ((edgeFactors_unitary s).1.mem_isometrySubmonoid
    (edgeFactors_unitary s).2.1)

theorem norm_prod_sign_eq_one {ι : Type*} (s : Finset ι) (p : ι → Bool) :
    ‖∏ i ∈ s, if p i then (-1 : ℂ) else 1‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> simp

omit [Fintype S] [Fintype F] in
theorem raisesBy_edgeEnd (f : α → ℕ) (y : S ⊕ F) :
    RaisesBy 𝐂 (fun K ↦ f (K y).1) 0 (edgeEnd S α R Z) := by
  classical
  intro K J hJ
  rw [edgeEnd_basis, map_smul, _root_.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul] at hJ
  have h1 := (ite_ne_right_iff.1 (right_ne_zero_of_mul hJ)).1
  rw [h1]
  rcases y with s | g <;> exact le_rfl

/-- **A dressed term** is made of operators on single sites and edges. -/
theorem isSiteTerm_dressedEnd [DecidableEq S] {f : α → ℕ} {A : Finset S}
    {X X' : Module.End ℂ ((S → α) →₀ ℂ)} {C : ℝ} {N : ℕ} (h : IsSiteTerm f A X X' C N) :
    IsSiteTerm (fun l : α × Bool ↦ f l.1)
      (A.map Function.Embedding.inl ∪ (R ∪ Z).map Function.Embedding.inr)
      (liftEnd F X * edgeEnd S α R Z) (liftEnd F X' * edgeEndAdjoint S α R Z) C N := by
  have h1 := isSiteTerm_liftEnd (F := F) h
  have hd : Disjoint (A.map (Function.Embedding.inl (β := F)))
      ((R ∪ Z).map (Function.Embedding.inr (α := S))) := by
    refine Finset.disjoint_left.2 fun s hs hs' ↦ ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨f, -, h2⟩ := Finset.mem_map.1 hs'
    exact Sum.inr_ne_inl h2
  have hc : ∀ X : Module.End ℂ ((S → α) →₀ ℂ),
      Commute (liftEnd F X) (edgeEndAdjoint S α R Z) := fun X ↦
    (commute_liftEnd_edgeEnd X).smul_right _
  have hn : ‖∏ f, if bitsOf R f && bitsOf Z f then (-1 : ℂ) else 1‖ ≤ 1 :=
    (norm_prod_sign_eq_one _ _).le
  exact
    { isAdjoint := by
        have h2 := h1.isAdjoint.mul (isAdjoint_edgeEnd (R := R) (Z := Z))
        rwa [← (hc X').eq] at h2
      nonneg := h.nonneg
      isL2Bounded := (h1.isL2Bounded.mul h.nonneg isL2Bounded_edgeEnd).mono (mul_one C).le
      products := (h1.products.mul isProductSum_edgeEnd hd).mono subset_rfl (mul_one N).le
      products_adjoint := (h1.products_adjoint.mul (isProductSum_edgeEnd.smul hn) hd).mono
        subset_rfl (mul_one N).le
      raisesBy := fun s ↦ (h1.raisesBy s).mul (raisesBy_edgeEnd f s)
      raisesBy_adjoint := fun s ↦ (h1.raisesBy_adjoint s).mul ((raisesBy_edgeEnd f s).smul _) }

end Product

/-! ### The terms on the image of `J` -/

variable [Fintype S] [Fintype F] [LinearOrder P] [Fintype P] {Γ : Lattice P F}
  {w : P → (S → α) → ℂ} {o : α}

omit [LinearOrder P] [Fintype P] in
/-- The operator of the edges on the configurations with given qubits. -/
theorem extendL2_edgeEnd_embedL2 (ε : F → Bool) (ψ : ConfigL2 S α) :
    extendL2 𝐂 (edgeEnd S α R Z) (embedL2 (addEdges o ε) ψ) =
      (∏ g ∈ Z, bitSign (ε g)) • embedL2 (addEdges o (addBits ε (bitsOf R))) ψ := by
  refine DFunLike.congr_fun (ext_ketL2
    (S := extendL2 𝐂 (edgeEnd S α R Z) ∘L (embedL2 (addEdges o ε)).toContinuousLinearMap)
    (T := (∏ g ∈ Z, bitSign (ε g)) •
      (embedL2 (addEdges o (addBits ε (bitsOf R)))).toContinuousLinearMap) fun k ↦ ?_) ψ
  change extendL2 𝐂 (edgeEnd S α R Z) (embedL2 (addEdges o ε) (ketL2 k)) =
    (∏ g ∈ Z, bitSign (ε g)) • embedL2 (addEdges o (addBits ε (bitsOf R))) (ketL2 k)
  rw [embedL2_ketL2, embedL2_ketL2, ← toL2_configBasisL2, extendL2_toL2 isL2Bounded_edgeEnd,
    edgeEnd_basis, map_smul, toL2_configBasisL2]
  have h1 : flipEdges R (addEdges o ε k) = addEdges o (addBits ε (bitsOf R)) k :=
    funext fun s ↦ by rcases s with s | f <;> rfl
  rw [h1, edgeBits_addEdges]

omit [Fintype S] in
theorem dress_embedL2 (ε : F → Bool) (ψ : ConfigL2 S α) :
    dress Γ (embedL2 (addEdges o ε) ψ) = edgeSign Γ ε • embedL2 (addEdges o ε) ψ := by
  refine lp.ext (funext fun K ↦ ?_)
  rw [dress_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hK : ∃ k, addEdges o ε k = K
  · obtain ⟨k, rfl⟩ := hK
    rw [edgeBits_addEdges]
  · rw [embedL2_apply_of_notMem _ _ (not_exists.1 hK), mul_zero, mul_zero]

omit [Fintype S] [LinearOrder P] [Fintype P] in
theorem lift_eq_sum [DecidableEq P] (ψ : ConfigL2 S α) : lift Γ w o ψ =
    (((√(closedCard Γ))⁻¹ : ℝ) : ℂ) • ∑ ε : F → Bool,
      embedL2 (addEdges o ε) (cut {k | IsSolution Γ w ε k} ψ) := by
  rw [lift, smul_apply, sum_apply]
  rfl

omit [DecidableEq F] in
/-- A linear map and a multiple of a sum. -/
private theorem apply_smul_sum {N N' : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup N']
    [Module ℂ N'] {ι : Type*} [Fintype ι] (A : N →ₗ[ℂ] N') (c : ℂ) (u : ι → N) :
    A (c • ∑ i, u i) = c • ∑ i, A (u i) := by
  rw [map_smul, map_sum]

/-- One term of the sum in `dressedEnd_dress_lift`. -/
private theorem dressedEnd_dress_embedL2 {Y : Module.End ℂ ((S → α) →₀ ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hY : IsL2Bounded (configBasisL2 S α) Y C) {φ χ : ConfigL2 S α} {ε : F → Bool}
    (h : χ = (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) •
      extendL2 (configBasisL2 S α) Y φ) :
    extendL2 𝐂 (liftEnd F Y * edgeEnd S α R Z) (dress Γ (embedL2 (addEdges o ε) φ)) =
      dress Γ (embedL2 (addEdges o (addBits ε (bitsOf R))) χ) := by
  have hY' := isL2Bounded_liftEnd (F := F) hC hY
  have h1 : extendL2 𝐂 (liftEnd F Y) (embedL2 (addEdges o (addBits ε (bitsOf R))) φ) =
      embedL2 (addEdges o (addBits ε (bitsOf R))) (extendL2 (configBasisL2 S α) Y φ) := by
    rw [addEdges_eq_frameEmb]
    exact extendL2_liftEnd_embedL2 hC hY _ φ
  rw [dress_embedL2, dress_embedL2, h, map_smul, map_smul,
    extendL2_mul hC hY' isL2Bounded_edgeEnd, mul_apply_eq_comp, extendL2_edgeEnd_embedL2,
    map_smul, h1, smul_smul, smul_smul]
  refine congrArg₂ HSMul.hSMul ?_ rfl
  linear_combination -(edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) *
    edgeSign_mul_self (Γ := Γ) (addBits ε (bitsOf R))

/-- **The strings are absorbed.** Let `T` change the parities at the boundary of `R`, and let
`T = χ_ε Y` on the functions that obey the Gauss law with `ε`, with
`χ_ε = W(ε + R) W(ε) ∏_{g ∈ Z} (-1)^{ε_g}`. Then the operator `Y` dressed with the flips `R` and the
signs `Z` acts on `W J ψ` as `T` acts on `ψ`. -/
theorem dressedEnd_dress_lift {Y : Module.End ℂ ((S → α) →₀ ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hY : IsL2Bounded (configBasisL2 S α) Y C) {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    (hT : ShiftsParity Γ w (bitsOf R) T)
    (h : ∀ ε ψ, T (cut {k | IsSolution Γ w ε k} ψ) =
      (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) •
        extendL2 (configBasisL2 S α) Y (cut {k | IsSolution Γ w ε k} ψ)) (ψ : ConfigL2 S α) :
    extendL2 𝐂 (liftEnd F Y * edgeEnd S α R Z) (dress Γ (lift Γ w o ψ)) =
      dress Γ (lift Γ w o (T ψ)) := by
  let e : (F → Bool) ≃ (F → Bool) := Function.Involutive.toPerm (addBits · (bitsOf R))
    fun ε ↦ addBits_addBits_cancel ε (bitsOf R)
  have h1 : ∑ ε : F → Bool, dress Γ (embedL2 (addEdges o ε)
      (cut {k | IsSolution Γ w ε k} (T ψ))) = ∑ ε : F → Bool, dress Γ (embedL2
        (addEdges o (addBits ε (bitsOf R)))
          (cut {k | IsSolution Γ w (addBits ε (bitsOf R)) k} (T ψ))) :=
    (Equiv.sum_comp e fun ε ↦ dress Γ (embedL2 (addEdges o ε)
      (cut {k | IsSolution Γ w ε k} (T ψ)))).symm
  have h2 := apply_smul_sum
    ((extendL2 𝐂 (liftEnd F Y * edgeEnd S α R Z)).toLinearMap ∘ₗ (dress Γ).toLinearMap)
    (((√(closedCard Γ))⁻¹ : ℝ) : ℂ)
    fun ε ↦ embedL2 (addEdges o ε) (cut {k | IsSolution Γ w ε k} ψ)
  have h3 := apply_smul_sum (dress (S := S) (α := α) Γ).toLinearMap
    (((√(closedCard Γ))⁻¹ : ℝ) : ℂ)
    fun ε ↦ embedL2 (addEdges o ε) (cut {k | IsSolution Γ w ε k} (T ψ))
  rw [lift_eq_sum, lift_eq_sum]
  refine h2.trans (Eq.trans ?_ h3.symm)
  refine congrArg _ (Eq.trans ?_ h1.symm)
  refine Finset.sum_congr rfl fun ε _ ↦ dressedEnd_dress_embedL2 hC hY ?_
  rw [← hT.comp_cut, h]

end PositionParity

end LGT

end
