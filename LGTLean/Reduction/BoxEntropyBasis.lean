/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchmidtEntropy
import LGTLean.Reduction.BoxEntropy

/-!
# The entropy of a set of sites does not depend on the basis of a site

`LGT.BoxEntropy.configEntropy Ω A` is defined from the coefficients `Ω k`, `k : 𝔼 → κ`, of a vector
in a product basis. Let `Ω' k'`, `k' : 𝔼 → κ'`, be the coefficients in the product basis of another
orthonormal basis of the states of a site, each of whose vectors is a finite combination of the
first. Then the entropy of `Ω'` is at most that of `Ω`
(`LGT.BoxEntropy.configEntropy_le_of_change`); with the two bases exchanged, it is the same. The
entropy is therefore that of the vector in the tensor product of the spaces of the sites.

*Proof.* A finite section of the coefficients of `Ω'` is `U M Vᵀ` with a finite section `M` of the
coefficients of `Ω` and matrices `U`, `V` with orthonormal rows, and contractions do not increase
the weighted entropy (`LGT.SiteEntropy.weightedEntropy_mul_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix ManyBody LGT.SiteEntropy
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace BoxEntropy

variable {𝔼 κ κ' : Type*}

/-- Products of orthonormal rows are orthonormal, so that their matrix is a contraction. -/
theorem norm_of_prod_le_one {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq κ']
    {s : Finset κ} [DecidableEq s] {r : κ' → κ → ℂ} {k : ℕ} {f : Fin k → I → κ'}
    (hf : Function.Injective f)
    (h : ∀ i i' e, ∑ j : s, r (f i e) j * star (r (f i' e) j) = if f i e = f i' e then 1 else 0) :
    ‖(Matrix.of fun i (x : I → s) ↦ ∏ e, r (f i e) (x e))‖ ≤ 1 := by
  set U : Matrix (Fin k) (I → s) ℂ := Matrix.of fun i x ↦ ∏ e, r (f i e) (x e)
  have h1 : U * Uᴴ = 1 := by
    ext i i'
    rw [Matrix.mul_apply]
    have h2 : ∀ x : I → s, U i x * Uᴴ x i' = ∏ e, r (f i e) (x e) * star (r (f i' e) (x e)) :=
      fun x ↦ by
        rw [conjTranspose_apply, Finset.prod_mul_distrib, ← star_prod]
        rfl
    rw [Finset.sum_congr rfl fun x _ ↦ h2 x,
      ← Fintype.prod_sum fun e (j : s) ↦ r (f i e) j * star (r (f i' e) j),
      Finset.prod_congr rfl fun e _ ↦ h i i' e, Matrix.one_apply]
    split_ifs with hi
    · subst hi
      simp
    · obtain ⟨e, he⟩ := Function.ne_iff.1 fun h ↦ hi (hf h)
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
  have h3 := l2_opNorm_conjTranspose_mul_self Uᴴ
  rw [conjTranspose_conjTranspose, h1, l2_opNorm_conjTranspose] at h3
  have h4 : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  nlinarith [norm_nonneg U]

variable [Fintype 𝔼] [DecidableEq 𝔼]

/-- **The entropy of a set of sites for another basis of the states of a site.** Let `r l j` be the
coefficients of an orthonormal change of the basis of a site, with `r l j = 0` for `j` outside the
finite set `S l`, and let `Ω'(k') = ∑_x ∏_e r(k'_e, x_e) Ω(x)`. Then the entropy of `Ω'` is at most
that of `Ω`, for every set of sites. -/
theorem configEntropy_le_of_change {r : κ' → κ → ℂ} {S : κ' → Finset κ}
    (hr : ∀ (s : Finset κ) (l l' : κ'), S l ⊆ s → S l' ⊆ s →
      ∑ j : s, r l j * star (r l' j) = open Classical in if l = l' then 1 else 0)
    {Ω : (𝔼 → κ) → ℂ} {Ω' : (𝔼 → κ') → ℂ}
    (hΩ : ∀ (s : Finset κ) (k' : 𝔼 → κ'), (∀ e, S (k' e) ⊆ s) →
      Ω' k' = ∑ x : 𝔼 → s, (∏ e, r (k' e) (x e)) * Ω fun e ↦ x e) (A : Finset 𝔼) :
    configEntropy Ω' A ≤ configEntropy Ω A := by
  classical
  refine entanglementEntropy_le fun k l f g ↦ ?_
  let s : Finset κ := (Finset.univ.biUnion fun p : Fin k × {e // e ∈ A} ↦ S (f p.1 p.2)) ∪
    Finset.univ.biUnion fun p : Fin l × {e // e ∉ A} ↦ S (g p.1 p.2)
  have hf : ∀ i e, S (f i e) ⊆ s := fun i e ↦ Finset.subset_union_left.trans' fun x hx ↦
    Finset.mem_biUnion.2 ⟨(i, e), Finset.mem_univ _, hx⟩
  have hg : ∀ j e, S (g j e) ⊆ s := fun j e ↦ Finset.subset_union_right.trans' fun x hx ↦
    Finset.mem_biUnion.2 ⟨(j, e), Finset.mem_univ _, hx⟩
  let U : Matrix (Fin k) ({e // e ∈ A} → s) ℂ := Matrix.of fun i x ↦ ∏ e, r (f i e) (x e)
  let V : Matrix (Fin l) ({e // e ∉ A} → s) ℂ := Matrix.of fun j y ↦ ∏ e, star (r (g j e) (y e))
  let M : Matrix ({e // e ∈ A} → s) ({e // e ∉ A} → s) ℂ :=
    Matrix.of fun x y ↦ splitMatrix Ω A (fun e ↦ x e) fun e ↦ y e
  have hU : ‖U‖ ≤ 1 := norm_of_prod_le_one f.injective fun i i' e ↦ by
    rw [hr s _ _ (hf i e) (hf i' e)]
  have hV : ‖V‖ ≤ 1 := norm_of_prod_le_one (r := fun l j ↦ star (r l j)) g.injective
    fun j j' e ↦ by
      have h1 := congrArg star (hr s _ _ (hg j e) (hg j' e))
      rw [star_sum] at h1
      simp only [star_mul', star_star] at h1 ⊢
      rw [h1]
      split_ifs <;> simp
  have hM : (Matrix.of fun i j ↦ splitMatrix Ω' A (f i) (g j)) = U * M * Vᴴ := by
    ext i j
    rw [of_apply, splitMatrix, hΩ s _ fun e ↦ ?_, Matrix.mul_apply]
    swap
    · by_cases he : e ∈ A
      · rw [dite_eq_left he]; exact hf i _
      · rw [dite_eq_right he]; exact hg j _
    rw [← (cutEquiv (fun _ : 𝔼 ↦ s) A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : ∏ e, r (if h : e ∈ A then f i ⟨e, h⟩ else g j ⟨e, h⟩)
        ((cutEquiv (fun _ : 𝔼 ↦ s) A).symm (x, y) e) =
          (∏ e : {e // e ∈ A}, r (f i e) (x e)) * ∏ e : {e // e ∉ A}, r (g j e) (y e) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun e ↦ e ∈ A)]
      congr 1
      · exact Finset.prod_congr (by ext; simp) fun e _ ↦ by
          rw [cutEquiv_symm_apply_mem _ _ e.property, dite_eq_left e.property]
      · exact Finset.prod_congr (by ext; simp) fun e _ ↦ by
          rw [cutEquiv_symm_apply_not_mem _ _ e.property, dite_eq_right e.property]
    have h2 : (Ω fun e ↦ ((cutEquiv (fun _ : 𝔼 ↦ s) A).symm (x, y) e : κ)) = M x y := by
      refine congrArg Ω (funext fun e ↦ ?_)
      by_cases he : e ∈ A
      · rw [cutEquiv_symm_apply_mem _ _ he, dite_eq_left he]
      · rw [cutEquiv_symm_apply_not_mem _ _ he, dite_eq_right he]
    have h3 : Vᴴ y j = ∏ e : {e // e ∉ A}, r (g j e) (y e) := by
      change star (∏ e : {e // e ∉ A}, star (r (g j e) (y e))) = _
      rw [star_prod]
      simp only [star_star]
    rw [h1, h2, h3]
    change _ = (∏ e : {e // e ∈ A}, r (f i e) (x e)) * M x y * _
    ring
  rw [hM]
  refine (ENNReal.ofReal_le_ofReal ((weightedEntropy_mul_le _ ?_).trans
    (weightedEntropy_mul_left_le M hU))).trans ?_
  · rwa [l2_opNorm_conjTranspose]
  · exact ofReal_weightedEntropy_le (splitMatrix Ω A)
      (f := fun (x : {e // e ∈ A} → s) e ↦ (x e : κ))
      (g := fun (y : {e // e ∉ A} → s) e ↦ (y e : κ))
      (fun a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
      fun a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e)

end BoxEntropy

end LGT

end
