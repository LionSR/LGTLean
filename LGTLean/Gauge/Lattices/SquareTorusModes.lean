/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusFrequency
import LGTLean.Net.InfraredMoments

/-!
# Real Fourier modes of the square torus

For a momentum `k ∈ (ℤ/L)²` let `mode k r x` be the real part (`r = false`) or the imaginary part
(`r = true`) of the character `wave k x = e^{2πi k·x/L}`. Both are eigenfunctions of minus the
lattice Laplacian with the eigenvalue `symbol k = 4 - 2 cos(2π k₁/L) - 2 cos(2π k₂/L)`. Sums over
both components have the same normalization for all `k`, also for `k = -k`, where the imaginary part
vanishes: `∑_r ∑_x (mode k r x)² = L²`, and `∑_k ∑_r (∑_x mode k r x f x)² = L² ∑_x (f x)²`.

The last theorem is a lower bound for the zero mode: if nonnegative numbers `X k`, `Y k` have the
sum `L⁴`, `X k Y k ≥ M²`, and `a symbol(k) (X k)² ≤ b L² M`, with `b > 0`, `2b ≤ 5a` and `L ≥ 50000`
even, then `X 0 ≥ L⁴ / 3000`. It is used for the spectral moments in Section 1 of
`docs/conjectures/z2_phase_diagram.md`.

## Main definitions

* `LGT.SquareTorus.mode`.

## Main results

* `LGT.SquareTorus.sum_mode_transform_sq`, `LGT.SquareTorus.zero_mode_lower_bound`.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ} [NeZero L]

/-- The real part (`r = false`) or the imaginary part (`r = true`) of the character `wave k`. -/
def mode (k : ZMod L × ZMod L) (r : Bool) (x : ZMod L × ZMod L) : ℝ :=
  if r then (wave k x).im else (wave k x).re

@[simp] theorem mode_zero (r : Bool) (x : ZMod L × ZMod L) :
    mode 0 r x = if r then 0 else 1 := by simp [mode, wave]

/-- Both components are eigenfunctions of minus the Laplacian with the eigenvalue `symbol k`. -/
theorem neg_laplacian_mode (k : ZMod L × ZMod L) (r : Bool) (x : ZMod L × ZMod L) :
    -laplacian (mode k r) x = symbol k * mode k r x := by
  cases r
  · simpa [mode, laplacian] using congrArg Complex.re (neg_laplacian_wave k x)
  · simpa [mode, laplacian] using congrArg Complex.im (neg_laplacian_wave k x)

/-- `∑_r mode k r x · mode k r y = Re wave k (x - y)`. -/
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

/-- The sum over the links of the squared differences of a mode is `symbol k` times the sum over the
vertices of its squares. -/
theorem sum_coulombField_mode_sq (k : ZMod L × ZMod L) (r : Bool) :
    ∑ e, coulombField (mode k r) e ^ 2 = symbol k * ∑ x, mode k r x ^ 2 := by
  simp only [sq, sum_coulombField_mul, divergence_coulombField, neg_laplacian_mode]
  rw [mul_sum]
  exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

/-- Parseval's identity: `∑_k ∑_r (∑_x mode k r x · f x)² = L² ∑_x (f x)²`. -/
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

/-- **A lower bound for the zero mode from two spectral moments.** Let `X k, Y k ≥ 0` have the sum
`(L²)²` over the momenta, and let `X k · Y k ≥ M²` and `a (frequency k · X k)² ≤ b L² M`, where
`frequency k = √(symbol k)`, `b > 0` and `2b ≤ 5a`. If `L ≥ 50000` is even, then `X 0 ≥ L⁴ / 3000`.
In the application to the Ising model `M` is the transverse magnetization summed over all sites. -/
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
