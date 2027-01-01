/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusFrequency
import LGTLean.Net.InfraredMoments

/-!
# Real Fourier modes of the square torus

To test a real quadratic form at momentum `k`, sum its values on the two
real components of `wave k`. This convention works also at `k = -k`,
where one component vanishes. It gives the same normalization for the
spectral moments at all momenta, as needed in Section 1 of
`docs/conjectures/z2_phase_diagram.md`.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ} [NeZero L]

/-- The two real components of the unnormalized character `wave k`. -/
def mode (k : ZMod L × ZMod L) (r : Bool) (x : ZMod L × ZMod L) : ℝ :=
  if r then (wave k x).im else (wave k x).re

@[simp] theorem mode_zero (r : Bool) (x : ZMod L × ZMod L) :
    mode 0 r x = if r then 0 else 1 := by simp [mode, wave]

theorem neg_laplacian_mode (k : ZMod L × ZMod L) (r : Bool) (x : ZMod L × ZMod L) :
    -laplacian (mode k r) x = symbol k * mode k r x := by
  cases r
  · simpa [mode, laplacian] using congrArg Complex.re (neg_laplacian_wave k x)
  · simpa [mode, laplacian] using congrArg Complex.im (neg_laplacian_wave k x)

theorem sum_mode_mul (k x y : ZMod L × ZMod L) :
    ∑ r, mode k r x * mode k r y = (wave k (x - y)).re := by
  have hn : wave k (-y) = conj (wave k y) := by
    simp only [wave, Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, AddChar.map_neg_eq_conj]
  rw [sub_eq_add_neg, wave_add_right, hn, Fintype.sum_bool]
  simp [mode, Complex.mul_re]
  ring

theorem sum_mode_sq (k x : ZMod L × ZMod L) : ∑ r, mode k r x ^ 2 = 1 := by
  simp only [sq, sum_mode_mul, sub_self]
  simp [wave]

theorem sum_sum_mode_sq (k : ZMod L × ZMod L) :
    ∑ r, ∑ x, mode k r x ^ 2 = (L : ℝ) ^ 2 := by
  rw [sum_comm]
  simp only [sum_mode_sq, sum_const, card_univ, Fintype.card_prod, ZMod.card]
  simp [sq]

/-- Rayleigh's identity for each real Fourier mode. -/
theorem sum_coulombField_mode_sq (k : ZMod L × ZMod L) (r : Bool) :
    ∑ e, coulombField (mode k r) e ^ 2 = symbol k * ∑ x, mode k r x ^ 2 := by
  simp only [sq, sum_coulombField_mul, divergence_coulombField, neg_laplacian_mode]
  rw [mul_sum]
  exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

/-- Parseval for the two real components together. -/
theorem sum_mode_transform_sq (f : ZMod L × ZMod L → ℝ) :
    ∑ k, ∑ r, (∑ x, mode k r x * f x) ^ 2 = (L : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have hp : ∀ x y, ∑ k : ZMod L × ZMod L, ∑ r, mode k r x * mode k r y =
      if x = y then (L : ℝ) ^ 2 else 0 := by
    intro x y
    simp only [sum_mode_mul, ← Complex.re_sum, sum_wave, sub_eq_zero]
    by_cases h : x = y <;> simp [h, sq, Complex.mul_re]
  have hh : ∀ k r, (∑ x, mode k r x * f x) ^ 2 =
      ∑ x, ∑ y, mode k r x * mode k r y * (f x * f y) := fun k r ↦ by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hh]
  rw [← Fintype.sum_prod_type', sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  have h : ∀ y, (∑ p : (ZMod L × ZMod L) × Bool,
      mode p.1 p.2 x * mode p.1 p.2 y * (f x * f y)) =
      (if x = y then (L : ℝ) ^ 2 else 0) * (f x * f y) := fun y ↦ by
    rw [← sum_mul, Fintype.sum_prod_type, hp]
  simp only [h, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, sq]

/-- A sufficient condition for order from two spectral moments.
Both `X` and `Y` are normalized to sum to the square of the volume. In the
Ising application, `M` is the transverse magnetization summed over all sites.
The constant `1/3000` is uniform in the indicated range of couplings. -/
theorem zero_mode_lower_bound (he : Even L) (hL : 50000 ≤ L)
    {X Y : ZMod L × ZMod L → ℝ} {a b M : ℝ} (hb : 0 < b) (hba : 2 * b ≤ 5 * a)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (hXsum : ∑ i, X i = ((L : ℝ) ^ 2) ^ 2)
    (hYsum : ∑ i, Y i = ((L : ℝ) ^ 2) ^ 2) (hcs : ∀ i, M ^ 2 ≤ X i * Y i)
    (hir : ∀ i, a * (frequency i * X i) ^ 2 ≤ b * (L : ℝ) ^ 2 * M) :
    (L : ℝ) ^ 4 ≤ 3000 * X 0 := by
  have ha : 0 < a := by linarith
  have hl : (50000 : ℝ) ≤ L := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  let c : ℝ := 607 / 400
  have hc : 0 < c := by unfold c; norm_num
  have h5 : √5 ≤ 22361 / 10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hb' : √5 * b ^ 2 ≤ 4 * (a ^ 2 * c ^ 3) := by
    have hh := pow_le_pow_left₀ (by positivity) hba 2
    unfold c
    linarith only [mul_le_mul_of_nonneg_right h5 (sq_nonneg b), hh, sq_nonneg a]
  have hbound : b ^ 2 * (L : ℝ) ^ 2 ≤
      a ^ 2 * c ^ 3 * ∑ k : ZMod L × ZMod L, frequency k := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < √5)
    linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg (L : ℝ)),
      mul_le_mul_of_nonneg_left (le_sum_frequency (L := L) (by omega))
        (by positivity : 0 ≤ a ^ 2 * c ^ 3)]
  have hu := Infrared.frequency_mul_le frequency_nonneg hX hY
    (by positivity : 0 < (L : ℝ) ^ 2) ha hb hYsum hcs hir hc.le hbound
  have h := Infrared.sum_le_zero_mode_add frequency_zero (fun _ hk ↦ frequency_pos hk) hXsum hu
  have h' := mul_le_mul_of_nonneg_left (sum_inv_frequency_le he)
    (by positivity : 0 ≤ c * L ^ 2)
  unfold c at h h'
  linarith only [h, h', mul_le_mul_of_nonneg_right hl (pow_nonneg hl0.le 3), pow_nonneg hl0.le 4]

end LGT.SquareTorus
