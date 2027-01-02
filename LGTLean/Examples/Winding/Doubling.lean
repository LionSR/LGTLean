/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Block
import LGTLean.Examples.Winding.Infrared

/-!
# From order on one square to order on larger squares

Let `ψ` be the normalized ground state of the transverse-field Ising model on the torus `(ℤ/L)²`
with coupling `a > 0`, field `b > 0` and periodic or antiperiodic boundary conditions, and let
`q(n) = blockSecondMoment ψ n` be the second moment of the average of the spins over a square of
side `n`. For `2n ≤ L` and every integer `D ≥ 1` we prove

`q(n) - q(2n) ≤ C_D / (2n) + 448 n²/L`, `C_D = 16/D + bD/(2a)`.

Summing over `n, 2n, 4n, …` gives: if `q(n) ≥ d + C_D/n` and `512 (2^k n)² ≤ dL`, then
`q(2^k n) ≥ d/2`. A lower bound for the order on one finite square thus implies order on all
dyadic multiples up to a side of order `L^{1/2}`. The side `L` may be odd.

The average over the square of side `2n` is the mean of the averages over four squares of side
`n`. The variance of four numbers is at most one eighth of the sum of the squared differences
along the four edges of a square, and each of these is bounded by
`LGT.Ising.signed_average_sub_sq_le` with `r = Dn`.

## Main results

* `LGT.Ising.blockSecondMoment_double`, `LGT.Ising.blockSecondMoment_dyadic`: the loss in one and
  in `k` doublings.
* `LGT.Ising.signed_block_order`: order on larger squares.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding Block

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n D : ℕ} [NeZero L] {s : Fin 2 → ℤˣ} {a b d : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

private theorem four_corners (w p q r t : ℝ) (hw : 0 ≤ w) :
    2 * (w * p ^ 2) + 2 * (w * q ^ 2) + 2 * (w * r ^ 2) + 2 * (w * t ^ 2) -
      8 * (w * ((p + q + r + t) / 4) ^ 2) ≤
    w * (p - q) ^ 2 + w * (p - r) ^ 2 + w * (r - t) ^ 2 + w * (q - t) ^ 2 := by
  linarith only [mul_nonneg hw (sq_nonneg (p - q - r + t))]

variable {i : (Fin 2 → ZMod L) → ℤ₂}
  (ha : 0 < a) (hb : 0 < b)
  (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
    (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i)

include ha hb hi

/-- For `0 < 2n ≤ L` and `D ≥ 1`, doubling the side of the square decreases the second moment of
the average of the spins in the ground state by at most `(16/D + bD/(2a)) / (2n) + 448 n²/L`. -/
theorem blockSecondMoment_double (hn : 0 < n) (hL : 2 * n ≤ L) (hD : 0 < D) :
    let ψ := (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i
    blockSecondMoment ψ n - blockSecondMoment ψ (2 * n) ≤
      (16 / (D : ℝ) + b * D / (2 * a)) / (2 * n) + 448 * (n : ℝ) ^ 2 / L := by
  let ψ := (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i
  let y (ν : Fin 2) : 𝕍 := Pi.single ν (n : ZMod L)
  let P (p : 𝕍) (x : 𝒮) := average n p (sgn ∘ x)
  let R (x : 𝒮) := average (2 * n) 0 (sgn ∘ x)
  let w (x) := ψ x ^ 2
  have he (ν μ) : (y ν μ).val = if μ = ν then n else 0 := by
    by_cases h : μ = ν
    · simp [y, h, ZMod.val_natCast_of_lt (by omega : n < L)]
    simp [y, h]
  have hxy (μ) : (y 0 μ).val + (y 1 μ).val + n ≤ L := by
    rw [he, he]
    split_ifs with h h' h'
    · exact absurd (h.symm.trans h') (by decide)
    all_goals omega
  have hx (ν μ) : (y ν μ).val + n ≤ L := by rw [he]; split <;> omega
  have hz (μ) : ((y 0 + y 1) μ).val + n ≤ L := by
    have := hxy μ
    rw [Pi.add_apply, ZMod.val_add_of_lt (by omega)]
    exact this
  have h₁ (p : 𝕍) (hp : ∀ μ, (p μ).val + n ≤ L) :
      ∑ x, w x * P p x ^ 2 = blockSecondMoment ψ n := by
    exact sum_average_translate hb hi p 0 (n := n) (fun μ ↦ by simpa using hp μ)
      (fun z _ ↦ z ^ 2)
  let E := 16 / ((D * n : ℕ) : ℝ) + (b / a) * (D * n : ℕ) / (2 * (n : ℝ) ^ 2) +
    896 * (n : ℝ) ^ 2 / L
  have h₂ (ν : Fin 2) (p : 𝕍) (hp : ∀ μ, (p μ).val + (y ν μ).val + n ≤ L) :
      ∑ x, w x * (P p x - P (p + y ν) x) ^ 2 ≤ E := by
    exact (sum_average_translate hb hi p (y ν) hp (fun z t ↦ (z - t) ^ 2)).trans_le
      (signed_average_sub_sq_le ha hb hn hL (Nat.mul_pos hD hn) ν hi)
  have he₁ := h₂ 0 0 (by intro μ; simpa using hx 0 μ)
  have he₂ := h₂ 1 0 (by intro μ; simpa using hx 1 μ)
  have he₃ := h₂ 0 (y 1) (by intro μ; have := hxy μ; omega)
  have he₄ := h₂ 1 (y 0) hxy
  rw [zero_add] at he₁ he₂
  rw [add_comm (y 1) (y 0)] at he₃
  have hs (x) :
      2 * (w x * P 0 x ^ 2) + 2 * (w x * P (y 0) x ^ 2) +
      2 * (w x * P (y 1) x ^ 2) + 2 * (w x * P (y 0 + y 1) x ^ 2) -
      8 * (w x * R x ^ 2) ≤
      w x * (P 0 x - P (y 0) x) ^ 2 + w x * (P 0 x - P (y 1) x) ^ 2 +
      w x * (P (y 1) x - P (y 0 + y 1) x) ^ 2 + w x * (P (y 0) x - P (y 0 + y 1) x) ^ 2 := by
    have hr : R x = (P 0 x + P (y 0) x + P (y 1) x + P (y 0 + y 1) x) / 4 := by
      unfold R P y
      rw [average_two_mul hn, zero_add, zero_add]
    rw [hr]
    exact four_corners _ _ _ _ _ (sq_nonneg _)
  have h := sum_le_sum (s := univ) (fun x _ ↦ hs x)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  rw [h₁ (y 0) (hx 0), h₁ (y 1) (hx 1), h₁ _ hz] at h
  have h₀ : ∑ x, w x * P 0 x ^ 2 = blockSecondMoment ψ n := rfl
  have h' : ∑ x, w x * R x ^ 2 = blockSecondMoment ψ (2 * n) := rfl
  rw [h₀, h'] at h
  have hE : E = 2 * ((16 / (D : ℝ) + b * D / (2 * a)) / (2 * n) +
      448 * (n : ℝ) ^ 2 / L) := by
    unfold E
    push_cast
    field_simp
    ring
  change blockSecondMoment ψ n - blockSecondMoment ψ (2 * n) ≤ _
  linarith only [h, he₁, he₂, he₃, he₄, hE]

/-- For `2^k n ≤ L` and `D ≥ 1`, the second moments on the squares of sides `n` and `m = 2^k n`
satisfy `q(n) - q(m) ≤ (16/D + bD/(2a)) (1/n - 1/m) + (448/(3L)) (m² - n²)`. -/
theorem blockSecondMoment_dyadic (hn : 0 < n) (hD : 0 < D) (k : ℕ) (hL : 2 ^ k * n ≤ L) :
    let ψ := (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i
    blockSecondMoment ψ n - blockSecondMoment ψ (2 ^ k * n) ≤
      (16 / (D : ℝ) + b * D / (2 * a)) * (1 / n - 1 / ((2 ^ k * n : ℕ) : ℝ)) +
        448 / (3 * L) * (((2 ^ k * n : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := 2 ^ k * n
    have hm : 0 < m := by unfold m; positivity
    have he : 2 ^ (k + 1) * n = 2 * m := by unfold m; ring
    rw [he] at hL ⊢
    have h₁ := ih (by change m ≤ L; omega)
    have h₂ := blockSecondMoment_double ha hb hi hm hL hD
    let C := 16 / (D : ℝ) + b * D / (2 * a)
    have h₃ : C * (1 / n - 1 / (m : ℝ)) + 448 / (3 * L) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) +
        (C / (2 * m) + 448 * (m : ℝ) ^ 2 / L) =
      C * (1 / n - 1 / ((2 * m : ℕ) : ℝ)) +
        448 / (3 * L) * (((2 * m : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
      push_cast
      field_simp
      ring
    dsimp only at h₁ h₂ ⊢
    unfold C at h₃
    unfold m at h₃ h₂ ⊢
    linarith only [h₁, h₂, h₃]

/-- Let `a, b > 0`, `n, D ≥ 1`. If the second moment on the square of side `n` is at least
`d + (16/D + bD/(2a))/n` and `512 (2^k n)² ≤ dL`, then the second moment on the square of side
`2^k n` is at least `d/2`. The signs at the seams and the parity of `L` are arbitrary. -/
theorem signed_block_order (hn : 0 < n) (hD : 0 < D)
    (hbase : d + (16 / (D : ℝ) + b * D / (2 * a)) / n ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i) n)
    (k : ℕ) (hsize : 512 * ((2 ^ k * n : ℕ) : ℝ) ^ 2 ≤ d * L) :
    d / 2 ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i) (2 ^ k * n) := by
  let ψ := (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i
  have hψ : ∑ x, ψ x ^ 2 = 1 := by
    simpa [ψ, sq] using (isHermitian_twistedMatrix (torusSign s) a b).sum_eigenfunction_mul i i
  have hd' : d ≤ 1 :=
    (le_add_of_nonneg_right (by positivity)).trans (hbase.trans (blockSecondMoment_le_one _ hψ hn))
  have hL : 2 ^ k * n ≤ L := by
    have hm : (1 : ℝ) ≤ ((2 ^ k * n : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 ^ k * n by positivity)
    exact_mod_cast (show ((2 ^ k * n : ℕ) : ℝ) ≤ L by
      nlinarith only [hm, hsize, mul_le_of_le_one_left (Nat.cast_nonneg L) hd'])
  have ht := blockSecondMoment_dyadic ha hb hi hn hD k hL
  let C := 16 / (D : ℝ) + b * D / (2 * a)
  have h₁ : C * (1 / n - 1 / ((2 ^ k * n : ℕ) : ℝ)) ≤ C / n := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (show 0 ≤ C by unfold C; positivity)) ?_
    rw [← mul_div_assoc, mul_one]
  have h₂ : 448 / (3 * (L : ℝ)) * (((2 ^ k * n : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) ≤ d / 2 := by
    have hL' := NeZero.pos L
    field_simp
    linarith only [hsize, sq_nonneg (n : ℝ), sq_nonneg ((2 ^ k * n : ℕ) : ℝ)]
  dsimp only at ht
  unfold C at h₁
  linarith only [hbase, ht, h₁, h₂]

end LGT.Ising
