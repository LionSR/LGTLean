/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassHeatKernel

/-!
# The Laplacian of a finite group with a class function as weight

For a class function `w ≥ 0` with `w(g⁻¹) = w(g)` on a finite group, `h = Σ_g w(g) (1 - Θ_g)` has
the coefficients `c(g) = δ_{g,1} Σ_u w(u) - w(g)` (`LGT.ClassHeat.laplace`). These are the real
bi-invariant operators with `h 1 = 0` and nonpositive coefficients off the identity. If the elements
with `w(g) ≠ 0` generate the group, `h` has a gap above the constants
(`LGT.ClassHeat.exists_isGappedKernel_laplace`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace ClassHeat

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The coefficients of `Σ_g w(g) (1 - Θ_g)`. -/
def laplace (w : G → ℝ) (g : G) : ℝ := (if g = 1 then ∑ u, w u else 0) - w g

/-- A nonnegative class function, invariant under inversion. -/
structure IsLaplaceWeight (w : G → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ w g
  conj : ∀ g k, w (k * g * k⁻¹) = w g
  inv : ∀ g, w g⁻¹ = w g

variable {w : G → ℝ} (hw : IsLaplaceWeight w)

include hw in
theorem isReal_laplace : IsReal (laplace w) where
  conj g k := by
    have h1 : k * g * k⁻¹ = 1 ↔ g = 1 := conj_eq_one_iff
    simp only [laplace, hw.conj, h1]
  inv g := by simp only [laplace, hw.inv, inv_eq_one]
  sum_eq_zero := by simp [laplace, sum_sub_distrib]

include hw in
theorem laplace_nonpos (g : G) (hg : g ≠ 1) : laplace w g ≤ 0 := by
  rw [laplace, ite_eq_right hg, zero_sub]
  exact neg_nonpos.2 (hw.nonneg g)

/-- The action of `h` on functions. -/
theorem sum_laplace_mul (w : G → ℝ) (ψ : G → ℂ) (x : G) :
    ∑ h, (laplace w h : ℂ) * ψ (h⁻¹ * x) = ∑ h, (w h : ℂ) * (ψ x - ψ (h⁻¹ * x)) := by
  simp only [laplace, Complex.ofReal_sub, sub_mul, sum_sub_distrib, mul_sub]
  congr 1
  rw [sum_eq_single 1 (fun g _ hg ↦ by simp [hg]) (fun h ↦ (h (mem_univ _)).elim)]
  simp [sum_mul]

include hw in
/-- **The quadratic form of the Laplacian.** -/
theorem quadraticForm_laplace (ψ : G → ℂ) :
    (∑ x, star (ψ x) * ∑ h, (laplace w h : ℂ) * ψ (h⁻¹ * x)).re =
      1 / 2 * ∑ h, w h * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2 := by
  have h1 : ∀ h : G, ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2 =
      2 * (∑ x, star (ψ x) * (ψ x - ψ (h⁻¹ * x))).re := fun h ↦ by
    have h2 : ∑ x, ‖ψ (h⁻¹ * x)‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun x ↦ rfl
    have h3 : ∀ a b : ℂ, ‖a - b‖ ^ 2 = 2 * (star a * (a - b)).re + (‖b‖ ^ 2 - ‖a‖ ^ 2) :=
      fun a b ↦ by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, h2, sub_self, add_zero, ← mul_sum,
      Complex.re_sum]
  simp only [sum_laplace_mul, h1, mul_sum]
  rw [sum_comm]
  simp only [Complex.re_sum, mul_sum]
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun x _ ↦ ?_
  have h2 : star (ψ x) * ((w h : ℂ) * (ψ x - ψ (h⁻¹ * x))) =
      (w h : ℂ) * (star (ψ x) * (ψ x - ψ (h⁻¹ * x))) := by ring
  rw [h2, Complex.re_ofReal_mul]
  ring

include hw in
/-- **The Laplacian has a gap** if the elements with a nonzero weight generate the group. -/
theorem exists_isGappedKernel_laplace
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) :
    ∃ γ : ℝ, IsGappedKernel (fun g ↦ (laplace w g : ℂ)) γ := by
  have hreal := isReal_laplace hw
  set Q : EuclideanSpace ℂ G → ℝ := fun ψ ↦
    1 / 2 * ∑ h, w h * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2 with hQ
  have hQc : Continuous Q := by
    rw [hQ]
    fun_prop
  set S : Set (EuclideanSpace ℂ G) := Metric.sphere 0 1 ∩ {ψ | ∑ x, ψ x = 0} with hS
  have hSc : IsCompact S := (isCompact_sphere 0 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  -- the form is positive on the sphere
  have hpos : ∀ ψ ∈ S, 0 < Q ψ := by
    rintro ψ ⟨h1, h2⟩
    have h0 : 0 ≤ Q ψ := mul_nonneg (by norm_num)
      (sum_nonneg fun h _ ↦ mul_nonneg (hw.nonneg h) (sum_nonneg fun x _ ↦ sq_nonneg _))
    refine lt_of_le_of_ne h0 fun h3 ↦ ?_
    have h4 : ∑ h, w h * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2 = 0 := by
      have h5 : 1 / 2 * ∑ h, w h * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2 = 0 := h3.symm
      linarith
    have h5 : ∀ h, w h ≠ 0 → ∀ x, ψ (h⁻¹ * x) = ψ x := fun h hh x ↦ by
      have h6 := (sum_eq_zero_iff_of_nonneg fun h _ ↦
        mul_nonneg (hw.nonneg h) (sum_nonneg fun x _ ↦ sq_nonneg _)).1 h4 h (mem_univ h)
      have h7 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).1
        ((mul_eq_zero.1 h6).resolve_left hh) x (mem_univ x)
      exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))).symm
    have h6 : ∀ g x, ψ (g⁻¹ * x) = ψ x := fun g ↦ by
      have hg : g ∈ Subgroup.closure {g | w g ≠ 0} := hgen ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem g hg => exact h5 g hg
      | one => simp
      | mul a b _ _ ha hb =>
        intro x
        rw [_root_.mul_inv_rev, mul_assoc, hb, ha]
      | inv a _ ha =>
        intro x
        rw [← ha (a⁻¹⁻¹ * x)]
        congr 1
        group
    have h7 : ∀ x, ψ x = ψ 1 := fun x ↦ by
      have := h6 x x
      rwa [inv_mul_cancel, eq_comm] at this
    have h8 : ψ 1 = 0 := by
      have h9 : ∑ x, ψ x = 0 := h2
      simp only [h7, sum_const, card_univ, nsmul_eq_mul] at h9
      exact (mul_eq_zero.1 h9).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h9 : ψ = 0 := by
      ext x
      rw [h7, h8]
      rfl
    rw [h9, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ ψ ∈ S, γ ≤ Q ψ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun ψ hψ ↦ by rw [h] at hψ; exact hψ.elim⟩
    · obtain ⟨ψ₀, h1, h2⟩ := hSc.exists_isMinOn h hQc.continuousOn
      exact ⟨Q ψ₀, hpos ψ₀ h1, fun ψ hψ ↦ h2 hψ⟩
  refine ⟨γ, hγ0, fun g k ↦ by rw [hreal.conj], fun g ↦ ?_, ?_, fun ψ hψ ↦ ?_⟩
  · rw [hreal.inv, Complex.star_def, Complex.conj_ofReal]
  · exact_mod_cast hreal.sum_eq_zero
  rw [quadraticForm_laplace hw]
  set f : EuclideanSpace ℂ G := WithLp.toLp 2 ψ with hf
  have hn : ∑ x, ‖ψ x‖ ^ 2 = ‖f‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  by_cases h0 : f = 0
  · rw [hn, h0, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (by norm_num)
      (sum_nonneg fun h _ ↦ mul_nonneg (hw.nonneg h) (sum_nonneg fun x _ ↦ sq_nonneg _))
  have hf0 : 0 < ‖f‖ := norm_pos_iff.2 h0
  have h1 := hγ (((‖f‖⁻¹ : ℝ) : ℂ) • f) ⟨by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hf0.ne'], by
      change ∑ x, ((‖f‖⁻¹ : ℝ) : ℂ) * ψ x = 0
      rw [← mul_sum, hψ, mul_zero]⟩
  have h2 : Q (((‖f‖⁻¹ : ℝ) : ℂ) • f) =
      (‖f‖⁻¹) ^ 2 * (1 / 2 * ∑ h, w h * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2) := by
    have h3 : ∀ x y : G, ‖((‖f‖⁻¹ : ℝ) : ℂ) * ψ x - ((‖f‖⁻¹ : ℝ) : ℂ) * ψ y‖ ^ 2 =
        (‖f‖⁻¹) ^ 2 * ‖ψ x - ψ y‖ ^ 2 := fun x y ↦ by
      rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, norm_inv, norm_norm]
    change 1 / 2 * ∑ h, w h * ∑ x, ‖((‖f‖⁻¹ : ℝ) : ℂ) * ψ x -
      ((‖f‖⁻¹ : ℝ) : ℂ) * ψ (h⁻¹ * x)‖ ^ 2 = _
    simp only [h3, ← mul_sum]
    have h4 : ∀ r : ℝ, ∑ h, w h * (r * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2) =
        r * ∑ h, w h * ∑ x, ‖ψ x - ψ (h⁻¹ * x)‖ ^ 2 := fun r ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun h _ ↦ by ring
    rw [h4]
    ring
  rw [h2, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  rwa [hn]

end ClassHeat

end LGT

end
