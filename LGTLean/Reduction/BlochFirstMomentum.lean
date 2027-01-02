/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochQuadraticMinimum

/-!
# The least nonzero momentum of the torus

Let `w(k) = momentumWeight k = ∑_μ (1 - cos k_μ)`, half the symbol of the nearest-neighbour
Laplacian. For the momenta `k` of the nontrivial characters of `(ℤ/L)^D`, `L ≥ 2`, the least value
of `w` is `1 - cos (2π/L)`, attained by one unit of momentum in one direction, and
`8 / L² ≤ 1 - cos (2π/L) ≤ 2π² / L²`.

## Main definitions

* `LGT.firstMomentumWeight`: the number `1 - cos (2π/L)`.

## Main results

* `LGT.firstMomentumWeight_bounds`, `LGT.firstMomentumWeight_le_of_ne_one`,
  `LGT.exists_firstMomentumWeight`.
-/

open Matrix

noncomputable section

namespace LGT

variable {L D : ℕ}

/-- The number `1 - cos (2π/L)`, for `L ≥ 2` the least positive value of `∑_μ (1 - cos k_μ)` at the
momenta of the torus of period `L`. -/
def firstMomentumWeight (L : ℕ) : ℝ := 1 - Real.cos (2 * Real.pi / L)

theorem firstMomentumWeight_le_two (L : ℕ) : firstMomentumWeight L ≤ 2 := by
  unfold firstMomentumWeight
  linarith only [Real.neg_one_le_cos (2 * Real.pi / L)]

/-- For `L ≥ 2`, `8 / L² ≤ 1 - cos (2π/L) ≤ 2π² / L²`. -/
theorem firstMomentumWeight_bounds (hL : 2 ≤ L) :
    8 / (L : ℝ) ^ 2 ≤ firstMomentumWeight L ∧
      firstMomentumWeight L ≤ 2 * Real.pi ^ 2 / L ^ 2 := by
  have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h' : (0 : ℝ) < L := by linarith
  have hp := Real.pi_pos
  have he : firstMomentumWeight L = 2 * Real.sin (Real.pi / L) ^ 2 := by
    rw [firstMomentumWeight, mul_div_assoc, Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq (Real.pi / L)]
  have hx : 0 ≤ Real.pi / L := by positivity
  have hy : Real.pi / L ≤ Real.pi / 2 := div_le_div_of_nonneg_left hp.le (by norm_num) h
  have hl : 2 / (L : ℝ) ≤ Real.sin (Real.pi / L) := by
    have := Real.mul_le_sin hx hy
    rwa [show 2 / Real.pi * (Real.pi / L) = 2 / (L : ℝ) by field_simp] at this
  rw [he]
  constructor
  · have := pow_le_pow_left₀ (by positivity) hl 2
    rw [div_pow] at this
    norm_num at this
    rw [show (8 : ℝ) / L ^ 2 = 2 * (4 / L ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  · have := pow_le_pow_left₀ ((by positivity : 0 ≤ 2 / (L : ℝ)).trans hl) (Real.sin_le hx) 2
    rw [div_pow] at this
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num)

theorem firstMomentumWeight_pos (hL : 2 ≤ L) : 0 < firstMomentumWeight L := by
  have : 0 < L := by omega
  exact lt_of_lt_of_le (by positivity) (firstMomentumWeight_bounds hL).1

private theorem cos_le_of_pow_eq_one (hL : 0 < L) {x : ℝ}
    (hne : Complex.exp (Complex.I * x) ≠ 1)
    (hp : Complex.exp (Complex.I * x) ^ L = 1) :
    Real.cos x ≤ Real.cos (2 * Real.pi / L) := by
  let z := Complex.exp (Complex.I * x)
  have he : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have hn : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
    simpa only [hn, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  have hw : Complex.exp ((L : ℂ) * (z.arg * Complex.I)) = 1 := by
    rw [Complex.exp_natCast_mul, he]
    exact hp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hw
  have hr : (L : ℝ) * z.arg = (n : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using congrArg Complex.im hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    have ha : z.arg = 0 := by
      rw [Int.cast_zero, zero_mul] at hr
      exact (mul_eq_zero.mp hr).resolve_left (by positivity)
    apply hne
    simpa only [ha, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using he.symm
  have ha : 2 * Real.pi / (L : ℝ) ≤ |z.arg| := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < L)).2
    rw [mul_comm |z.arg|, ← abs_of_pos (by positivity : (0 : ℝ) < L), ← abs_mul, hr, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hn0)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi z) ha
  rw [Real.cos_abs, ← Complex.exp_ofReal_mul_I_re, he] at hc
  unfold z at hc
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] at hc
  exact hc

variable [NeZero L]

/-- If `k` is the momentum of a nontrivial character of the torus,
`1 - cos (2π/L) ≤ ∑_μ (1 - cos k_μ)`. -/
theorem firstMomentumWeight_le_of_ne_one {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (hχ : χ ≠ 1) :
    firstMomentumWeight L ≤ momentumWeight k := by
  obtain ⟨i, hi⟩ : ∃ μ, χ (Pi.single μ 1) ≠ 1 := by
    by_contra! h
    apply hχ
    ext z
    rw [addChar_eq_exp_momentumPairing (k := 0) (fun μ ↦ by simp [h]) z]
    simp [momentumPairing]
  have hp : χ (Pi.single i 1) ^ L = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show L • (Pi.single i 1 : Fin D → ZMod L) = 0 from ?_,
      AddChar.map_zero_eq_one]
    ext μ
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [hk] at hi hp
  have hc := cos_le_of_pow_eq_one (NeZero.pos L) hi hp
  exact (sub_le_sub_left hc 1).trans (Finset.single_le_sum (f := fun μ ↦ 1 - Real.cos (k μ))
    (fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)) (Finset.mem_univ i))

/-- For every direction `μ` there is a character of the torus with a momentum `k` such that
`∑_i (1 - cos k_i) = 1 - cos (2π/L)`. -/
theorem exists_firstMomentumWeight (μ : Fin D) :
    ∃ (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℝ),
      (∀ i, χ (Pi.single i 1) = Complex.exp (Complex.I * k i)) ∧
        momentumWeight k = firstMomentumWeight L := by
  let φ : (Fin D → ZMod L) →+ ZMod L :=
    { toFun := fun x ↦ x μ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let k : Fin D → ℝ := Pi.single μ (2 * Real.pi / L)
  refine ⟨(ZMod.stdAddChar (N := L)).compAddMonoidHom φ, k, fun i ↦ ?_, ?_⟩
  · change ZMod.stdAddChar ((Pi.single i (1 : ZMod L) : Fin D → ZMod L) μ) = _
    by_cases hi : i = μ
    · subst i
      simp only [k, Pi.single_eq_same]
      have h := ZMod.stdAddChar_coe (N := L) 1
      rw [Int.cast_one, Int.cast_one, mul_one] at h
      rw [h]
      congr 1
      push_cast
      ring
    simp [k, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm hi)]
  · unfold momentumWeight
    rw [Finset.sum_eq_single μ]
    · simp [k, firstMomentumWeight]
    · intro i _ hi
      simp [k, Pi.single_eq_of_ne hi]
    · simp

end LGT
