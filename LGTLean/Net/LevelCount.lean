/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SimpleTopEigenvalue

/-!
# The eigenvalues of a real symmetric matrix and subspaces of complex functions

Let `M` be a real symmetric matrix.

* `LGT.LevelCount.eigenvalues_le_of_pos`: **if the entries of `M` outside of the diagonal are not
  negative and `M` has a positive eigenvector, then its eigenvalue is the largest one.**
* `LGT.LevelCount.finrank_le_of_card_le`: **if at most `n` eigenvalues of `M` are larger than `κ`,
  then a space of complex functions `f` with `κ ‖f‖² < ⟨f, M f⟩` for `f ≠ 0` has dimension at most
  `n`.** So a bound on the number of the eigenvalues is one on the number of the levels of an
  operator on complex wave functions that has real entries.
-/

open Finset Matrix

noncomputable section

namespace LGT.LevelCount

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}

/-- **The eigenvalue of a positive eigenvector bounds the quadratic form.** -/
theorem sum_mul_mulVec_le (hM : M.IsHermitian) (hpos : ∀ x y, x ≠ y → 0 ≤ M x y) {Ω : X → ℝ}
    (hΩ : ∀ x, 0 < Ω x) {l : ℝ} (hl : M *ᵥ Ω = l • Ω) (f : X → ℝ) :
    ∑ x, f x * (M *ᵥ f) x ≤ l * ∑ x, f x ^ 2 := by
  have hsymm : ∀ x y, M x y = M y x := fun x y ↦ by simpa using (hM.apply x y).symm
  have h1 : ∀ x y, f x * (M x y * f y) ≤
      (M x y * Ω y * (f x ^ 2 / Ω x) + M y x * Ω x * (f y ^ 2 / Ω y)) / 2 := fun x y ↦ by
    have hx := hΩ x
    have hy := hΩ y
    have h2 : (M x y * Ω y * (f x ^ 2 / Ω x) + M y x * Ω x * (f y ^ 2 / Ω y)) / 2 -
        f x * (M x y * f y) = M x y * ((f x * Ω y - f y * Ω x) ^ 2 / (2 * Ω x * Ω y)) := by
      rw [hsymm y x]
      field_simp
      ring
    refine sub_nonneg.1 (h2 ▸ ?_)
    by_cases hne : x = y
    · subst hne
      simp
    · exact mul_nonneg (hpos x y hne) (by positivity)
  have h3 : ∀ x, ∑ y, M x y * Ω y * (f x ^ 2 / Ω x) = l * f x ^ 2 := fun x ↦ by
    have h4 : ∑ y, M x y * Ω y = l * Ω x := congrFun hl x
    rw [← sum_mul, h4]
    field_simp [(hΩ x).ne']
  calc ∑ x, f x * (M *ᵥ f) x = ∑ x, ∑ y, f x * (M x y * f y) := by
        simp only [mulVec, dotProduct, mul_sum]
    _ ≤ ∑ x, ∑ y, (M x y * Ω y * (f x ^ 2 / Ω x) + M y x * Ω x * (f y ^ 2 / Ω y)) / 2 :=
        sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h1 x y
    _ = (∑ x, ∑ y, M x y * Ω y * (f x ^ 2 / Ω x) +
          ∑ y, ∑ x, M y x * Ω x * (f y ^ 2 / Ω y)) / 2 := by
        have h5 : ∑ x, ∑ y, M y x * Ω x * (f y ^ 2 / Ω y) =
          ∑ y, ∑ x, M y x * Ω x * (f y ^ 2 / Ω y) := sum_comm
        simp only [← sum_div, sum_add_distrib]
        rw [h5]
    _ = l * ∑ x, f x ^ 2 := by
        simp only [h3, ← mul_sum]
        ring

/-- **The eigenvalue of a positive eigenvector is the largest one.** -/
theorem eigenvalues_le_of_pos (hM : M.IsHermitian) (hpos : ∀ x y, x ≠ y → 0 ≤ M x y) {Ω : X → ℝ}
    (hΩ : ∀ x, 0 < Ω x) {l : ℝ} (hl : M *ᵥ Ω = l • Ω) (i : X) : hM.eigenvalues i ≤ l := by
  have h1 := sum_mul_mulVec_le hM hpos hΩ hl (hM.eigenfunction i)
  have h2 : ∑ U, hM.eigenfunction i U ^ 2 = 1 := by
    simpa [sq] using hM.sum_eigenfunction_mul i i
  rwa [hM.energy_eigenfunction, h2, mul_one, mul_one] at h1

/-- The real and the imaginary part of a coefficient. -/
theorem coefficient_re_im (hM : M.IsHermitian) (f : X → ℂ) (i : X) :
    (hM.coefficient f i).re = hM.realCoefficient (fun x ↦ (f x).re) i ∧
      (hM.coefficient f i).im = hM.realCoefficient (fun x ↦ (f x).im) i := by
  simp [Matrix.IsHermitian.coefficient, Matrix.IsHermitian.realCoefficient]

/-- **At most `n` levels on complex functions**, if at most `n` eigenvalues are larger than `κ`. -/
theorem finrank_le_of_card_le (hM : M.IsHermitian) {κ : ℝ} {n : ℕ}
    (hn : #{i | κ < hM.eigenvalues i} ≤ n) (W : Submodule ℂ (X → ℂ))
    (hW : ∀ f ∈ W, f ≠ 0 → κ * ∑ x, ‖f x‖ ^ 2 <
      ∑ x, ((f x).re * (M *ᵥ fun y ↦ (f y).re) x + (f x).im * (M *ᵥ fun y ↦ (f y).im) x)) :
    Module.finrank ℂ W ≤ n := by
  let A : W →ₗ[ℂ] ({i // κ < hM.eigenvalues i} → ℂ) :=
    { toFun := fun f i ↦ hM.coefficient f.val i
      map_add' := fun f f' ↦ funext fun i ↦ by
        simp [Matrix.IsHermitian.coefficient, mul_add, sum_add_distrib]
      map_smul' := fun z f ↦ funext fun i ↦ by
        simp only [Matrix.IsHermitian.coefficient, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring }
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun f hf ↦ ?_
    by_contra hne
    have h1 := hW f.val f.property fun h ↦ hne (Subtype.ext h)
    refine absurd h1 (not_lt.2 ?_)
    have h2 : ∀ u : X → ℝ, (∀ i, κ < hM.eigenvalues i → hM.realCoefficient u i = 0) →
        ∑ x, u x * (M *ᵥ u) x ≤ κ * ∑ x, u x ^ 2 := fun u hu ↦ by
      rw [hM.sum_mul_mulVec, hM.sum_sq, mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : κ < hM.eigenvalues i
      · rw [hu i hi]
        simp
      · exact mul_le_mul_of_nonneg_right (not_lt.1 hi) (sq_nonneg _)
    have h3 : ∀ i, κ < hM.eigenvalues i → hM.coefficient f.val i = 0 := fun i hi ↦
      congrFun hf ⟨i, hi⟩
    have h4 := h2 (fun x ↦ (f.val x).re) fun i hi ↦ by
      rw [← (coefficient_re_im hM f.val i).1, h3 i hi, Complex.zero_re]
    have h5 := h2 (fun x ↦ (f.val x).im) fun i hi ↦ by
      rw [← (coefficient_re_im hM f.val i).2, h3 i hi, Complex.zero_im]
    have h6 : ∑ x, ‖f.val x‖ ^ 2 = ∑ x, (f.val x).re ^ 2 + ∑ x, (f.val x).im ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [sum_add_distrib, h6, mul_add]
    exact add_le_add h4 h5
  have h7 := LinearMap.finrank_le_finrank_of_injective hA
  rw [Module.finrank_pi, Fintype.card_subtype] at h7
  exact h7.trans hn

end LGT.LevelCount

end
