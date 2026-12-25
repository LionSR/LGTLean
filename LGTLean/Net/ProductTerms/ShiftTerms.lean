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

## Main results

* `LGT.ProductTerms.relMatrix_mem` — its support.
* `LGT.ProductTerms.hasProductDecomposition_smul_add`, `LGT.ProductTerms.norm_smul_add_le`.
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

end Cut

end ProductTerms

end LGT

end
