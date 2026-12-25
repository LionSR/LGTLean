/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.BufferDiscount

/-!
# Products of partial permutations as product terms

A plaquette term of an abelian gauge theory in the flux basis shifts the flux of every link of the
plaquette by a fixed amount. With a cutoff the shift of a link is a partial permutation of its
states: a configuration whose flux leaves the cutoff is mapped to zero. This file treats the
operator

`W σ τ = 1` if `σ v` and `τ v` are related by `r v` for every site `v`, and `0` otherwise,

for relations `r v` that are injective partial functions in both directions
(`LGT.ProductTerms.relMatrix`). Its norm is at most one, across a cut it is one product `c ⊗ d` with
`‖c‖ ‖d‖ ≤ 1`, and `c (W + Wᴴ)` satisfies the bounds of `LGT.ProductTerms.HasProductTerms` with
`J = 2 |c|` and `N = 2` (`LGT.ProductTerms.norm_smul_add_le`,
`LGT.ProductTerms.hasProductDecomposition_smul_add`), whatever the number of states.

The statements mention no gauge theory and belong in QICLean.

## Main definitions

* `LGT.ProductTerms.IsPartialPerm` — a relation that is an injective partial function.
* `LGT.ProductTerms.relMatrix` — the product of partial permutations.
* `LGT.ProductTerms.phaseEnergy` — the energy `λ (1 - Re ∏ φ_v)` of a product of phases.

## Main results

* `LGT.ProductTerms.relMatrix_mem` — its support.
* `LGT.ProductTerms.hasProductDecomposition_smul_add`, `LGT.ProductTerms.norm_smul_add_le`.
* `LGT.ProductTerms.hasProductDecomposition_phaseEnergy` — the energy `λ (1 - Re ∏ φ_v)`, a sum of
  three products.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductTerms

/-- A relation that is an injective partial function. -/
structure IsPartialPerm {α : Type*} (r : α → α → Prop) : Prop where
  right_unique : ∀ a b b', r a b → r a b' → b = b'
  left_unique : ∀ a a' b, r a b → r a' b → a = a'

section General

variable {W : Type*} [Fintype W] [DecidableEq W] {X : W → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **The product of partial permutations**: the matrix element between `σ` and `τ` is one if `σ v`
and `τ v` are related for every `v`. -/
def relMatrix (r : ∀ v, X v → X v → Prop) : Matrix (∀ v, X v) (∀ v, X v) ℂ := by
  classical
  exact Matrix.of fun σ τ ↦ if ∀ v, r v (σ v) (τ v) then 1 else 0

open Classical in
theorem relMatrix_apply (r : ∀ v, X v → X v → Prop) (σ τ : ∀ v, X v) :
    relMatrix r σ τ = if ∀ v, r v (σ v) (τ v) then 1 else 0 := by
  rw [relMatrix, of_apply]

/-- A product of partial permutations has norm at most one. -/
theorem norm_relMatrix_le {r : ∀ v, X v → X v → Prop} (hr : ∀ v, IsPartialPerm (r v)) :
    ‖relMatrix r‖ ≤ 1 := by
  classical
  have h : (relMatrix r)ᴴ * relMatrix r =
      diagonal fun τ ↦ if ∃ σ : ∀ v, X v, ∀ v, r v (σ v) (τ v) then (1 : ℂ) else 0 := by
    ext τ τ'
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [conjTranspose_apply, relMatrix_apply, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul]
    by_cases hex : ∃ σ : ∀ v, X v, ∀ v, r v (σ v) (τ v)
    · obtain ⟨σ, hσ⟩ := hex
      rw [Finset.sum_eq_single σ]
      · rw [ite_eq_left hσ]
        by_cases hτ : τ = τ'
        · subst hτ
          rw [ite_eq_left hσ, ite_eq_left rfl, ite_eq_left ⟨σ, hσ⟩]
        · rw [ite_eq_right hτ, ite_eq_right]
          exact fun h' ↦ hτ (funext fun v ↦ (hr v).right_unique _ _ _ (hσ v) (h' v))
      · intro σ' _ hne
        rw [ite_eq_right]
        exact fun h' ↦ hne (funext fun v ↦ (hr v).left_unique _ _ _ (h' v) (hσ v))
      · simp
    · rw [Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun h' ↦ hex ⟨σ, h'⟩, ite_eq_right hex]
      simp
  have h1 : ‖relMatrix r‖ * ‖relMatrix r‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, h, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun τ ↦ ?_
    split_ifs <;> simp
  nlinarith [norm_nonneg (relMatrix r)]

/-- A product of partial permutations acts on the sites at which the relation is not equality. -/
theorem relMatrix_mem {r : ∀ v, X v → X v → Prop} {D : Finset W}
    (hD : ∀ v ∉ D, ∀ a b, r v a b ↔ a = b) : relMatrix r ∈ ManyBody.supportedOperators X D := by
  classical
  refine ManyBody.mem_supportedOperators_iff.2
    ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [relMatrix_apply, ite_eq_right]
    exact fun h ↦ hne ((hD v hv _ _).1 (h v))
  · rw [relMatrix_apply, relMatrix_apply]
    congr 1
    refine forall_congr fun v ↦ ?_
    by_cases hv : v ∈ D
    · rw [h1 v hv, h2 v hv]
    · rw [eq_iff_iff, hD v hv, hD v hv]
      exact ⟨fun _ ↦ h4 v hv, fun _ ↦ h3 v hv⟩

/-- The adjoint of an operator on a region acts on this region. -/
theorem conjTranspose_mem {D : Finset W} {M : Matrix (∀ v, X v) (∀ v, X v) ℂ}
    (hM : M ∈ ManyBody.supportedOperators X D) : Mᴴ ∈ ManyBody.supportedOperators X D := by
  obtain ⟨h1, h2⟩ := ManyBody.mem_supportedOperators_iff.1 hM
  refine ManyBody.mem_supportedOperators_iff.2
    ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h3 h4 h5 h6 ↦ ?_⟩
  · rw [conjTranspose_apply, h1 _ _ ⟨v, hv, hne.symm⟩, star_zero]
  · rw [conjTranspose_apply, conjTranspose_apply, h2 _ _ _ _ h4 h3 (fun v hv ↦ (h5 v hv).symm)
      fun v hv ↦ (h6 v hv).symm]

end General

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

private theorem ite_zero_mul_ite_zero_one (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Across a cut, a product of partial permutations is one product. -/
theorem cutOperator_relMatrix (B : Finset V) (r : ∀ v, Fin (n v) → Fin (n v) → Prop) :
    ManyBody.cutOperator B (relMatrix r) =
      relMatrix (fun v : {v // v ∈ B} ↦ r v) ⊗ₖ relMatrix (fun v : {v // v ∉ B} ↦ r v) := by
  classical
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [kroneckerMap_apply, relMatrix_apply, relMatrix_apply, ManyBody.cutOperator, reindex_apply,
    submatrix_apply, relMatrix_apply, ite_zero_mul_ite_zero_one]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · have := h v
      rwa [ManyBody.cutEquiv_symm_apply_mem _ _ v.property,
        ManyBody.cutEquiv_symm_apply_mem _ _ v.property] at this
    · have := h v
      rwa [ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property,
        ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property] at this
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ B
    · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hv, ManyBody.cutEquiv_symm_apply_mem _ _ hv]
      exact h1 ⟨v, hv⟩
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hv, ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]
      exact h2 ⟨v, hv⟩

variable {r : ∀ v, Fin (n v) → Fin (n v) → Prop}

theorem norm_smul_add_le (hr : ∀ v, IsPartialPerm (r v)) (c : ℝ) :
    ‖(c : ℂ) • (relMatrix r + (relMatrix r)ᴴ)‖ ≤ 2 * |c| := by
  have h1 := norm_relMatrix_le hr
  have h2 : ‖(relMatrix r)ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (abs_nonneg c)

/-- **Across a cut, `c (W + Wᴴ)` is a sum of two products** with factors of norm at most `|c|`. -/
theorem hasProductDecomposition_smul_add (hr : ∀ v, IsPartialPerm (r v)) (c : ℝ) (B : Finset V) :
    Matrix.HasProductDecomposition
      (ManyBody.cutOperator B ((c : ℂ) • (relMatrix r + (relMatrix r)ᴴ))) (2 * |c|) (2 ^ 2) := by
  set P := relMatrix (fun v : {v // v ∈ B} ↦ r v) with hP
  set Q := relMatrix (fun v : {v // v ∉ B} ↦ r v) with hQ
  have hP1 : ‖P‖ ≤ 1 := norm_relMatrix_le fun v ↦ hr v
  have hQ1 : ‖Q‖ ≤ 1 := norm_relMatrix_le fun v ↦ hr v
  refine ⟨2, ![(c : ℂ) • P, (c : ℂ) • Pᴴ], ![Q, Qᴴ], by norm_num, ?_, fun a ↦ ?_⟩
  · have h1 := cutOperator_relMatrix B r
    have h2 : ManyBody.cutOperator B ((c : ℂ) • (relMatrix r + (relMatrix r)ᴴ)) =
        (c : ℂ) • (ManyBody.cutOperator B (relMatrix r) +
          (ManyBody.cutOperator B (relMatrix r))ᴴ) := rfl
    rw [h2, h1, conjTranspose_kronecker, Fin.sum_univ_two]
    simp [smul_kronecker, ← hP, ← hQ]
  · have h3 : ∀ {P' : Matrix (∀ v : {v // v ∈ B}, Fin (n v)) (∀ v : {v // v ∈ B}, Fin (n v)) ℂ}
        {Q' : Matrix (∀ v : {v // v ∉ B}, Fin (n v)) (∀ v : {v // v ∉ B}, Fin (n v)) ℂ},
        ‖P'‖ ≤ 1 → ‖Q'‖ ≤ 1 → ‖(c : ℂ) • P'‖ * ‖Q'‖ ≤ 2 * |c| := by
      intro P' Q' h4 h5
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      have h6 : ‖P'‖ * ‖Q'‖ ≤ 1 := mul_le_one₀ h4 (norm_nonneg _) h5
      nlinarith [abs_nonneg c]
    fin_cases a
    · exact h3 hP1 hQ1
    · exact h3 (P' := Pᴴ) (Q' := Qᴴ) (by rwa [l2_opNorm_conjTranspose])
        (by rwa [l2_opNorm_conjTranspose])

/-! ### Products of phases -/

private theorem norm_prod_le_one {W : Type*} (s : Finset W) {f : W → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) :
    ‖∏ v ∈ s, f v‖ ≤ 1 :=
  Finset.prod_induction f (fun z ↦ ‖z‖ ≤ 1)
    (fun x y hx hy ↦ by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy) (by simp)
    fun v _ ↦ hf v

/-- The energy `λ (1 - Re ∏ v, φ v (σ v))`, for functions `φ v` of the states of the sites. -/
def phaseEnergy (lam : ℝ) (φ : ∀ v, Fin (n v) → ℂ) (σ : ∀ v, Fin (n v)) : ℝ :=
  lam * (1 - (∏ v, φ v (σ v)).re)

omit [DecidableEq V] in
theorem phaseEnergy_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {φ : ∀ v, Fin (n v) → ℂ}
    (hφ : ∀ v a, ‖φ v a‖ ≤ 1) (σ : ∀ v, Fin (n v)) : 0 ≤ phaseEnergy lam φ σ :=
  mul_nonneg hlam (sub_nonneg.2 ((Complex.re_le_norm _).trans
    (norm_prod_le_one _ fun v ↦ hφ v (σ v))))

/-- The product of the operators `φ v`, each diagonal in the states of its site. -/
def phaseMatrix {W : Type*} [Fintype W] [DecidableEq W] {k : W → ℕ} (φ : ∀ v, Fin (k v) → ℂ) :
    Matrix (∀ v, Fin (k v)) (∀ v, Fin (k v)) ℂ :=
  diagonal fun σ ↦ ∏ v, φ v (σ v)

theorem norm_phaseMatrix_le {W : Type*} [Fintype W] [DecidableEq W] {k : W → ℕ}
    {φ : ∀ v, Fin (k v) → ℂ} (hφ : ∀ v a, ‖φ v a‖ ≤ 1) : ‖phaseMatrix φ‖ ≤ 1 := by
  rw [phaseMatrix, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun σ ↦ norm_prod_le_one _ fun v ↦ hφ v (σ v)

/-- Across a cut, a product of phases is one product. -/
theorem cutOperator_phaseMatrix (B : Finset V) (φ : ∀ v, Fin (n v) → ℂ) :
    ManyBody.cutOperator B (phaseMatrix φ) =
      phaseMatrix (fun v : {v // v ∈ B} ↦ φ v) ⊗ₖ phaseMatrix (fun v : {v // v ∉ B} ↦ φ v) := by
  classical
  rw [phaseMatrix, phaseMatrix, phaseMatrix, diagonal_kronecker_diagonal]
  ext x y
  rw [ManyBody.cutOperator, reindex_apply, submatrix_apply, diagonal_apply, diagonal_apply]
  refine if_congr (Equiv.apply_eq_iff_eq _) ?_ rfl
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v ↦ v ∈ B)]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun v _ ↦ by
      rw [ManyBody.cutEquiv_symm_apply_mem _ _ v.property]
  · exact Finset.prod_congr (by ext; simp) fun v _ ↦ by
      rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property]

theorem diagonal_phaseEnergy (lam : ℝ) (φ : ∀ v, Fin (n v) → ℂ) :
    (diagonal fun σ ↦ (phaseEnergy lam φ σ : ℂ)) =
      (lam : ℂ) • (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) +
        (-(lam / 2) : ℂ) • (phaseMatrix φ + (phaseMatrix φ)ᴴ) := by
  rw [phaseMatrix, diagonal_conjTranspose, diagonal_add, ← diagonal_smul, smul_one_eq_diagonal,
    diagonal_add]
  congr 1
  funext σ
  rw [phaseEnergy, Pi.smul_apply, Pi.star_apply, Complex.star_def, Complex.add_conj, smul_eq_mul]
  push_cast
  ring

private theorem norm_smul_mul_le {k k' : Type*} [Fintype k] [DecidableEq k] [Fintype k']
    [DecidableEq k'] {X : Matrix k k ℂ} {Y : Matrix k' k' ℂ} {z : ℂ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hz : ‖z‖ ≤ lam) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) : ‖z • X‖ * ‖Y‖ ≤ lam := by
  rw [norm_smul]
  calc ‖z‖ * ‖X‖ * ‖Y‖ ≤ lam * 1 * 1 := by gcongr
    _ = lam := by ring

private theorem norm_one_le (k : Type*) [Fintype k] [DecidableEq k] :
    ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

private theorem norm_half_le {lam : ℝ} (hlam : 0 ≤ lam) : ‖(-(lam / 2) : ℂ)‖ = lam / 2 := by
  rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hlam, Complex.norm_ofNat]

theorem norm_phaseEnergy_le {lam : ℝ} (hlam : 0 ≤ lam) {φ : ∀ v, Fin (n v) → ℂ}
    (hφ : ∀ v a, ‖φ v a‖ ≤ 1) :
    ‖(diagonal fun σ ↦ (phaseEnergy lam φ σ : ℂ))‖ ≤ 2 * lam := by
  have h1 := norm_phaseMatrix_le hφ
  have h2 : ‖(phaseMatrix φ)ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have h3 : ‖phaseMatrix φ + (phaseMatrix φ)ᴴ‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  rw [diagonal_phaseEnergy]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_half_le hlam, Complex.norm_real, Real.norm_of_nonneg hlam]
  have h4 := mul_le_mul_of_nonneg_left (norm_one_le (∀ v, Fin (n v))) hlam
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ lam / 2)
  linarith

/-- **Across a cut, `λ (1 - Re ∏ φ_v)` is a sum of three products** with factors of norm at most
`λ`, whatever the number of states. -/
theorem hasProductDecomposition_phaseEnergy {lam : ℝ} (hlam : 0 ≤ lam)
    {φ : ∀ v, Fin (n v) → ℂ} (hφ : ∀ v a, ‖φ v a‖ ≤ 1) (B : Finset V) :
    Matrix.HasProductDecomposition
      (ManyBody.cutOperator B (diagonal fun σ ↦ (phaseEnergy lam φ σ : ℂ))) lam 3 := by
  set P := phaseMatrix (fun v : {v // v ∈ B} ↦ φ v) with hP
  set Q := phaseMatrix (fun v : {v // v ∉ B} ↦ φ v) with hQ
  have hP1 : ‖P‖ ≤ 1 := norm_phaseMatrix_le fun v ↦ hφ v
  have hQ1 : ‖Q‖ ≤ 1 := norm_phaseMatrix_le fun v ↦ hφ v
  have hz1 : ‖(lam : ℂ)‖ ≤ lam := by rw [Complex.norm_real, Real.norm_of_nonneg hlam]
  have hz2 : ‖(-(lam / 2) : ℂ)‖ ≤ lam := by rw [norm_half_le hlam]; linarith
  refine ⟨3, ![(lam : ℂ) • 1, (-(lam / 2) : ℂ) • P, (-(lam / 2) : ℂ) • Pᴴ], ![1, Q, Qᴴ], le_rfl,
    ?_, fun a ↦ ?_⟩
  · have h1 : ManyBody.cutOperator B ((lam : ℂ) • 1 +
        (-(lam / 2) : ℂ) • (phaseMatrix φ + (phaseMatrix φ)ᴴ)) =
        (lam : ℂ) • ManyBody.cutOperator B 1 + (-(lam / 2) : ℂ) •
          (ManyBody.cutOperator B (phaseMatrix φ) +
            (ManyBody.cutOperator B (phaseMatrix φ))ᴴ) := rfl
    have h2 : ManyBody.cutOperator B (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) =
        (1 : Matrix (∀ v : {v // v ∈ B}, Fin (n v)) _ ℂ) ⊗ₖ
          (1 : Matrix (∀ v : {v // v ∉ B}, Fin (n v)) _ ℂ) := by
      rw [one_kronecker_one]
      exact submatrix_one_equiv _
    rw [diagonal_phaseEnergy, h1, h2, cutOperator_phaseMatrix, conjTranspose_kronecker,
      Fin.sum_univ_three]
    simp only [cons_val_zero, cons_val_one, cons_val, smul_kronecker, ← hP, ← hQ, smul_add]
    rw [add_assoc]
  · fin_cases a
    · exact norm_smul_mul_le hlam hz1 (norm_one_le _) (norm_one_le _)
    · exact norm_smul_mul_le hlam hz2 hP1 hQ1
    · exact norm_smul_mul_le (X := Pᴴ) (Y := Qᴴ) hlam hz2 (by rwa [l2_opNorm_conjTranspose])
        (by rwa [l2_opNorm_conjTranspose])

end Cut

/-- Product decompositions add up. -/
theorem _root_.Matrix.HasProductDecomposition.add {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Y Y' : Matrix (α × β) (α × β) ℂ} {J J' : ℝ} {N N' : ℕ}
    (h : Y.HasProductDecomposition J N) (h' : Y'.HasProductDecomposition J' N') {J₀ : ℝ} {N₀ : ℕ}
    (hJ : J ≤ J₀) (hJ' : J' ≤ J₀) (hN : N + N' ≤ N₀) :
    (Y + Y').HasProductDecomposition J₀ N₀ := by
  obtain ⟨M, c, d, hM, rfl, hcd⟩ := h
  obtain ⟨M', c', d', hM', rfl, hcd'⟩ := h'
  refine ⟨M + M', Fin.addCases c c', Fin.addCases d d', by omega, ?_, fun a ↦ ?_⟩
  · rw [Fin.sum_univ_add]
    simp
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
    · simpa using (hcd i).trans hJ
    · simpa using (hcd' i).trans hJ'

end ProductTerms

end LGT

end
