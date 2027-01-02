/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Translation
import LGTLean.Net.BlockShift

/-!
# The average of Ising spins over a square and its translates

On the torus `(ℤ/L)²` let `squareSpinMean n x` be the average of the spins `±1` of the
configuration `x` over the square of side `n` at the origin. In the presence of antiperiodic
boundary conditions in the direction `μ` we use the translation `signedTranslation L μ`, which
flips a spin that crosses the seam and whose `L`-th power is the global flip. Thus the translates

`translatedMean μ n j = squareSpinMean n ∘ (signedTranslation L μ)^j`

are indexed by `j ∈ ℤ/2L`. They are bounded by one, odd under the global flip, and for `n ≤ L`
neighbouring translates differ by at most `2/n`, since one row of `n` spins is replaced by
another.

For a real wave function `ψ` the number
`blockSecondMoment ψ n = ∑_x ψ(x)² (average of the spins over the square)²` measures the order on
the scale `n`. It is at most one for a normalized `ψ`, and equal to one for `n = 1`.

## Main definitions

* `LGT.Ising.squareSpinMean`, `LGT.Ising.translatedMean`, `LGT.Ising.blockSecondMoment`.

## Main results

* `LGT.Ising.translatedMean_translate`, `LGT.Ising.translatedMean_odd`,
  `LGT.Ising.translatedMean_step`: the properties of the translates.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- The average of the spins over the square of side `n` at the origin, as a complex number. -/
def squareSpinMean (n : ℕ) (x : 𝒮) : ℂ := Block.average n 0 (sgn ∘ x)

/-- The average over the square of side `n`, evaluated on the `j`-th signed translate of the
configuration in the direction `μ`, for `j ∈ ℤ/2L`. -/
def translatedMean (μ : Fin 2) (n : ℕ) (j : ZMod (2 * L)) (x : 𝒮) : ℂ :=
  squareSpinMean n ((signedTranslation L μ)^[j.val] x)

theorem translatedMean_zero (μ : Fin 2) (n : ℕ) :
    translatedMean (L := L) μ n 0 = squareSpinMean n := by
  funext x
  simp [translatedMean]

variable (μ : Fin 2)

theorem transverse_ne : μ ≠ μ + 1 := by revert μ; decide

theorem norm_signR_complex (g : ℤ₂) : ‖(sgn g : ℂ)‖ = 1 := by
  rcases GroupElement.sgn_eq g with h | h <;> simp [h]

/-- The average over the square as a double sum along the direction `μ` and the other one. -/
omit [NeZero L] in
theorem squareSpinMean_apply (n : ℕ) (x : 𝒮) :
    squareSpinMean n x =
      (∑ t ∈ range n, ∑ k ∈ range n, (sgn (x (Pi.single (μ + 1) (t : ZMod L) +
        Pi.single μ (k : ZMod L))) : ℂ)) / (n : ℂ) ^ 2 := by
  have he (k t : ℕ) : Block.shift (0 : 𝕍) k t =
      Pi.single 1 (t : ZMod L) + Pi.single 0 (k : ZMod L) := by
    funext j
    fin_cases j <;> simp [Block.shift]
  simp only [squareSpinMean, Block.average, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum, Function.comp_apply,
    he, div_eq_mul_inv]
  rw [mul_comm]
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) μ with h | h
  · rw [h, zero_add, sum_comm]
  rw [h, show (1 : Fin 2) + 1 = 0 by decide]
  simp only [add_comm (Pi.single 1 _ : 𝕍)]

/-- Composition with the signed translation maps the `j`-th translate to the `(j+1)`-st. -/
theorem translatedMean_translate (n : ℕ) (j : ZMod (2 * L)) (x : 𝒮) :
    translatedMean μ n j (signedTranslation L μ x) = translatedMean μ n (j + 1) x := by
  rw [translatedMean, translatedMean, ← Function.iterate_succ_apply]
  have h : j + 1 = ((j.val + 1 : ℕ) : ZMod (2 * L)) := by simp
  by_cases h' : j.val + 1 = 2 * L
  · rw [h, h', ZMod.natCast_self, ZMod.val_zero, show j.val.succ = 2 * L from h',
      signedTranslation_double_period,
      Function.iterate_zero_apply]
  have hlt : j.val + 1 < 2 * L := by have := j.val_lt; omega
  rw [h, ZMod.val_natCast_of_lt hlt]

/-- The translates of the average change sign under the global flip. -/
theorem translatedMean_odd (n : ℕ) (j : ZMod (2 * L)) (x : 𝒮) :
    translatedMean μ n j (flipAll x) = - translatedMean μ n j x := by
  have hf (x : 𝒮) (p : 𝕍) : sgn (flipAll x p) = -sgn (x p) := signR_ofAdd_mul _
  simp only [translatedMean, signedTranslation_even, squareSpinMean_apply 0, hf, Complex.ofReal_neg,
    sum_neg_distrib, neg_div]

/-- For `n > 0` the translates of the average are bounded by one. -/
theorem norm_translatedMean_le (hn : 0 < n) (j : ZMod (2 * L)) (x : 𝒮) :
    ‖translatedMean μ n j x‖ ≤ 1 := by
  rw [translatedMean, squareSpinMean_apply 0, norm_div, norm_pow, Complex.norm_natCast,
    div_le_one (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range n, ∑ _ ∈ range n, (1 : ℝ) :=
      sum_le_sum fun t _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦
        (norm_signR_complex _).le)
    _ = _ := by simp [sq]

/-- Let `T` be a permutation of the configurations whose powers `T^k`, `k < L`, translate the
spins on the line `p_μ = 0` without a sign. Then for `0 < n ≤ L` the average over the square
changes by at most `2/n` under `T`. -/
omit [NeZero L] in
theorem squareSpinMean_step {T : Equiv.Perm 𝒮} (hn : 0 < n) (hL : n ≤ L)
    (haxis : ∀ (z : 𝒮) (p : 𝕍), p μ = 0 → ∀ {k : ℕ}, k < L →
      T^[k] z p = z (p + Pi.single μ (k : ZMod L))) (y : 𝒮) :
    ‖squareSpinMean n (T y) - squareSpinMean n y‖ ≤ 2 / n := by
  rw [squareSpinMean_apply μ, squareSpinMean_apply μ, ← sub_div, ← sum_sub_distrib,
    norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
  let F (z : 𝒮) (p : 𝕍) (k : ℕ) := (sgn (T^[k] z p) : ℂ)
  have he (z : 𝒮) (t k : ℕ) (hk : k ∈ range n) :
      (sgn (z (Pi.single (μ + 1) (t : ZMod L) + Pi.single μ (k : ZMod L))) : ℂ) =
        F z (Pi.single (μ + 1) (t : ZMod L)) k := by
    unfold F
    rw [haxis z _ (Pi.single_eq_of_ne (transverse_ne μ) _)
      ((mem_range.mp hk).trans_le hL)]
  have hs (t : ℕ) :
      ‖(∑ k ∈ range n, (sgn (T y (Pi.single (μ + 1) (t : ZMod L) +
          Pi.single μ (k : ZMod L))) : ℂ)) -
        ∑ k ∈ range n, (sgn (y (Pi.single (μ + 1) (t : ZMod L) +
          Pi.single μ (k : ZMod L))) : ℂ)‖ ≤ 2 := by
    let p : 𝕍 := Pi.single (μ + 1) (t : ZMod L)
    rw [← sum_sub_distrib, sum_congr rfl (g := fun k ↦ F y p (k + 1) - F y p k)
      (fun k hk ↦ by
        rw [he (T y) t k hk, he y t k hk]
        change F (T y) p k - F y p k = _
        simp only [F, Function.iterate_succ_apply]), sum_range_sub]
    refine (norm_sub_le _ _).trans ?_
    simp only [F, norm_signR_complex]
    norm_num
  have hsum := sum_le_sum (s := range n) (fun t _ ↦ hs t)
  exact (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans hsum) (Nat.cast_nonneg n)).trans_eq
    (by simp; ring)

/-- For `0 < n ≤ L` neighbouring translates of the average differ by at most `2/n`. -/
theorem translatedMean_step (hn : 0 < n) (hL : n ≤ L) (j : ZMod (2 * L)) (x : 𝒮) :
    ‖translatedMean μ n (j + 1) x - translatedMean μ n j x‖ ≤ 2 / n := by
  let T := signedTranslation L μ
  let y := T^[j.val] x
  have h : T^[j.val] (T x) = T y := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [← translatedMean_translate]
  change ‖squareSpinMean n (T^[j.val] (T x)) - squareSpinMean n y‖ ≤ _
  rw [h]
  exact squareSpinMean_step μ hn hL (signedTranslation_axis μ) y

open Block

/-- The second moment `∑_x ψ(x)² (average over the square of side n at the origin)²` in the real
wave function `ψ`. -/
def blockSecondMoment (ψ : 𝒮 → ℝ) (n : ℕ) :=
  ∑ x, ψ x ^ 2 * average n 0 (sgn ∘ x) ^ 2

/-- In a normalized state the second moment of the average is at most one. -/
theorem blockSecondMoment_le_one (ψ : 𝒮 → ℝ) (hψ : ∑ x, ψ x ^ 2 = 1) (hn : 0 < n) :
    blockSecondMoment ψ n ≤ 1 := by
  refine le_trans (sum_le_sum (s := univ) (fun x _ ↦ mul_le_of_le_one_right
    (sq_nonneg (ψ x)) ?_)) hψ.le
  rw [← sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  simpa only [translatedMean_zero, squareSpinMean, Complex.norm_real, Real.norm_eq_abs]
    using norm_translatedMean_le 0 hn 0 x

/-- In a normalized state the second moment of a single spin is one. -/
theorem blockSecondMoment_one (ψ : 𝒮 → ℝ) (hψ : ∑ x, ψ x ^ 2 = 1) :
    blockSecondMoment ψ 1 = 1 := by
  refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) hψ
  simp only [average, Nat.cast_one, one_pow, inv_one, range_one, sum_singleton, Function.comp_apply,
    one_mul]
  rcases GroupElement.sgn_eq (x (shift 0 0 0)) with h | h <;> simp [h]

end LGT.Ising
