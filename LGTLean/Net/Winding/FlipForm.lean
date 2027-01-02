/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Power

/-!
# The energy above the ground state as a form in flips

Let `Ω` be a finite set, `τ_a`, `a ∈ ι`, involutions of `Ω` (the flips of single spins), `b > 0`,
and `V` a real function on `Ω`. Consider on `ℓ²(Ω)` the Hamiltonian

`(H v)(x) = b ∑_a (v(x) - v(τ_a x)) + V(x) v(x)`

and a real eigenvector `H ψ = E ψ`. Two statements are proved.

* For every complex function `f` on `Ω`,
  `Re ⟨f ψ, H f ψ⟩ - E ‖f ψ‖² ≤ (b/2) ∑_{a,x} |ψ(x)| |ψ(τ_a x)| |f(τ_a x) - f(x)|²`. The
  eigenvalue equation removes the potential `V`. For `ψ ≥ 0` the proof gives an equality.
* If `ψ > 0`, the flips commute with each other and `V(x) - V(τ_a x) ≤ D` for all `a` and `x`,
  then `ψ(τ_a x) ≤ (1 + D/b) ψ(x)`. To see this, consider the configuration at which the quotient
  `ψ(τ_a x) / ψ(x)` is maximal and compare the eigenvalue equations at `x` and `τ_a x`.

Here `f ψ` is `LGT.Winding.trial ψ f` and the double sum is `LGT.Winding.flipForm ψ τ f`.

## Main results

* `LGT.Winding.form_le_of_flips`: the bound for the energy.
* `LGT.Winding.amplitude_ratio_le`: the bound for neighbouring amplitudes.
-/

open Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {b E : ℝ} {ψ : EuclideanSpace ℂ Ω}

private theorem re_norm_sq (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem pair_re (z w : ℂ) :
    ((z - w) * conj z).re + ((w - z) * conj w).re = ‖w - z‖ ^ 2 := by
  rw [← Complex.add_re, ← re_norm_sq, map_sub]
  congr 1
  ring

/-- Let `(H v)(x) = b ∑_a (v(x) - v(τ_a x)) + V(x) v(x)` with involutions `τ_a`, `b ≥ 0` and a
real potential `V`, and let `ψ` be a real eigenvector with eigenvalue `E`, of any sign. Then for
every function `f`, `Re ⟨f ψ, H f ψ⟩ - E ‖f ψ‖² ≤ (b/2) flipForm ψ τ f`. -/
theorem form_le_of_flips (ht : ∀ a, Function.Involutive (τ a)) (hb : 0 ≤ b)
    (V : Ω → ℝ) (hH : ∀ (v : EuclideanSpace ℂ Ω) x,
      H v x = b * (∑ a, (v x - v (τ a x))) + V x * v x)
    (hψ : H ψ = (E : ℂ) • ψ) (w : Ω → ℝ) (hw : ∀ x, ψ x = w x) (f : Ω → ℂ) :
    (⟪trial ψ f, H (trial ψ f)⟫_ℂ).re - E * ‖trial ψ f‖ ^ 2 ≤ b / 2 * flipForm ψ τ f := by
  let y := trial ψ f
  have he (x) : (H y - (E : ℂ) • y) x =
      b * ∑ a, (f x - f (τ a x)) * ψ (τ a x) := by
    have hg : (E : ℂ) * ψ x = H ψ x := by rw [hψ]; rfl
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hH, show y x = f x * ψ x from rfl,
      mul_left_comm (E : ℂ), hg, hH]
    simp only [y, trial_apply, mul_add, mul_sum]
    rw [add_sub_add_comm]
    have hV : V x * (f x * ψ x) - f x * (V x * ψ x) = 0 := by ring
    rw [hV, add_zero, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  let D (a : ι) (x : Ω) :=
    w x * w (τ a x) * ((f x - f (τ a x)) * conj (f x)).re
  have hi : (⟪y, H y⟫_ℂ).re - E * ‖y‖ ^ 2 = b * ∑ a, ∑ x, D a x := by
    have hsub : (⟪y, H y⟫_ℂ).re - E * ‖y‖ ^ 2 = (⟪y, H y - (E : ℂ) • y⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right,
        show ⟪y, y⟫_ℂ = (‖y‖ : ℂ) ^ 2 from inner_self_eq_norm_sq_to_K _,
        Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsub, PiLp.inner_apply, Complex.re_sum, sum_comm (f := D), mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, he, mul_sum, sum_mul, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [D, y, trial_apply, hw, map_mul, Complex.conj_ofReal]
    rw [show (b : ℂ) * ((f x - f (τ a x)) * w (τ a x)) * (conj (f x) * w x) =
        ((b * (w x * w (τ a x)) : ℝ) : ℂ) * ((f x - f (τ a x)) * conj (f x))
      by push_cast; ring]
    simp [Complex.mul_re, mul_assoc]
  have hD (a) : 2 * ∑ x, D a x ≤
      ∑ x, ‖ψ x‖ * ‖ψ (τ a x)‖ * ‖f (τ a x) - f x‖ ^ 2 := by
    have h : ∑ x, D a x = ∑ x, D a (τ a x) :=
      (Fintype.sum_bijective (τ a) (ht a).bijective _ _ (fun _ ↦ rfl)).symm
    rw [two_mul]
    conv_lhs => rhs; rw [h]
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    simp only [D, ht a x, hw, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_comm (w (τ a x)) (w x), ← mul_add, pair_re, ← abs_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  rw [hi]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun a _ ↦ hD a)) hb
  rw [← mul_sum] at h
  unfold flipForm
  linarith only [h]



omit [Fintype Ω] in
/-- Let `w > 0` satisfy `b ∑_a (w(x) - w(τ_a x)) + V(x) w(x) = E w(x)` with commuting involutions
`τ_a` and `b > 0`. If `V(x) - V(τ_a x) ≤ D` for all `a` and `x`, with `D ≥ 0`, then
`w(τ_a x) ≤ (1 + D/b) w(x)`. -/
theorem amplitude_ratio_le [Finite Ω] (ht : ∀ a, Function.Involutive (τ a))
    (hcomm : ∀ a c x, τ a (τ c x) = τ c (τ a x)) (hb : 0 < b)
    {D : ℝ} (hD : 0 ≤ D) {V : Ω → ℝ} (hV : ∀ a x, V x - V (τ a x) ≤ D)
    {w : Ω → ℝ} (hw : ∀ x, 0 < w x)
    (he : ∀ x, b * ∑ a, (w x - w (τ a x)) + V x * w x = E * w x) (a : ι) (x : Ω) :
    w (τ a x) ≤ (1 + D / b) * w x := by
  let _ := Fintype.ofFinite Ω
  let R (y : Ω) := w (τ a y) / w y
  obtain ⟨y, _, hy⟩ := exists_max_image univ R ⟨x, mem_univ _⟩
  suffices R y ≤ 1 + D / b from (div_le_iff₀ (hw x)).mp ((hy x (mem_univ _)).trans this)
  by_cases h : R y ≤ 1
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  let z := τ a y
  have heq : R y * w y = w z := div_mul_cancel₀ _ (hw _).ne'
  have hyz : w y ≤ w z := by
    rw [← heq]
    exact le_mul_of_one_le_left (hw y).le (not_le.mp h).le
  let F (c : ι) := R y * w (τ c y) - w (τ c z)
  have hF (c) : 0 ≤ F c := by
    unfold F z
    rw [hcomm c a]
    exact sub_nonneg.mpr ((div_le_iff₀ (hw (τ c y))).mp (hy _ (mem_univ _)))
  have ha : R y * w z - w y ≤ ∑ c, F c := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := F) (fun c _ ↦ hF c) (mem_univ a))
    unfold F z
    rw [ht]
  have hid : ∑ c, F c = (∑ c, (w z - w (τ c z))) - R y * ∑ c, (w y - w (τ c y)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    unfold F
    rw [mul_sub, heq]
    ring
  have hsum : b * ∑ c, F c = (V y - V z) * w z := by
    rw [hid]
    linear_combination he z - R y * he y + (V y - E) * heq
  have h' : b * (R y * w z - w y) ≤ D * w z := by
    exact (mul_le_mul_of_nonneg_left ha hb.le).trans (hsum.le.trans
      (mul_le_mul_of_nonneg_right (hV a y) (hw z).le))
  apply (mul_le_mul_iff_left₀ (hw z)).mp
  rw [add_mul, one_mul, div_mul_eq_mul_div D b, ← sub_le_iff_le_add', le_div_iff₀ hb]
  linarith only [h', mul_le_mul_of_nonneg_left hyz hb.le]

end LGT.Winding
