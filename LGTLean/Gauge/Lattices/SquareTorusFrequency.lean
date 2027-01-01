/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusPoisson
import LGTLean.Net.InfraredQuadrature

/-!
# Two moments of the frequencies of a square torus

Let `ω(k)²` be the symbol of the negative Laplacian. For even side `L ≥ 4`
the following bounds are useful together.

* The mean of `1/ω`, with the origin omitted, is at most `3293/5000 + 2/L`.
* The mean of `ω` is at least `4/√5`.

The first estimate uses the square shells of `InfraredQuadrature`. For the
second, the second and fourth moments of `ω` are exactly `4` and `20`.
These are finite-volume estimates for Section 1 of
`docs/conjectures/z2_phase_diagram.md`.
-/

open Finset Real

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

/-- The nonnegative square root of the symbol of minus the Laplacian. -/
def frequency (k : ZMod L × ZMod L) : ℝ := √(symbol k)

theorem symbol_nonneg (k : ZMod L × ZMod L) : 0 ≤ symbol k := by
  unfold symbol
  linarith [cos_le_one (2 * π * k.1.val / L), cos_le_one (2 * π * k.2.val / L)]

theorem frequency_nonneg (k : ZMod L × ZMod L) : 0 ≤ frequency k := sqrt_nonneg _

theorem frequency_sq (k : ZMod L × ZMod L) : frequency k ^ 2 = symbol k :=
  sq_sqrt (symbol_nonneg _)

theorem frequency_pos [NeZero L] {k : ZMod L × ZMod L} (hk : k ≠ 0) : 0 < frequency k :=
  sqrt_pos_of_pos ((symbol_nonneg k).lt_of_ne (symbol_ne_zero hk).symm)

@[simp] theorem frequency_zero : frequency (0 : ZMod L × ZMod L) = 0 := by
  norm_num [frequency, symbol]

variable [NeZero L]

private theorem cos_val_neg (x : ZMod L) :
    cos (2 * π * (-x).val / L) = cos (2 * π * x.val / L) := by
  have hh := stdAddChar_add_neg (-x)
  rw [neg_neg, add_comm, stdAddChar_add_neg, Complex.ofReal_inj] at hh
  linarith

open Infrared

private theorem sum_even_le {n : ℕ} (hL : L = 2 * n) {f : ZMod L → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, f (-i) = f i) :
    ∑ i, f i ≤ ∑ j ∈ range (n + 1), signs j * f j := by
  let T (j : ℕ) : Finset Bool := if j = 0 then {false} else univ
  let S := (range (n + 1)).sigma T
  let g : (Σ _ : ℕ, Bool) → ZMod L := fun p ↦
    if p.2 then -(p.1 : ZMod L) else p.1
  have hall : S.image g = univ := by
    refine eq_univ_of_forall fun x ↦ mem_image.mpr ?_
    have hx := ZMod.val_lt x
    by_cases h : x.val ≤ n
    · exact ⟨⟨x.val, false⟩, mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega), by
        simp [T]; split <;> simp⟩, ZMod.natCast_zmod_val _⟩
    · refine ⟨⟨L - x.val, true⟩, mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega), ?_⟩, ?_⟩
      · simp [T, show L - x.val ≠ 0 by omega]
      · simp [g, Nat.cast_sub hx.le]
  have hi := sum_image_le_of_nonneg (s := S) (g := g) (f := f) fun i _ ↦ hf i
  rw [hall] at hi
  refine hi.trans_eq ?_
  unfold S
  rw [sum_sigma]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0
  · simp [T, signs, g, hj]
  · simp [T, signs, g, hj, hs, two_mul]

private theorem inverseFrequency_eq {n : ℕ} (hL : L = 2 * n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    (frequency ((i : ZMod L), (j : ZMod L)))⁻¹ = inverseFrequency n i j := by
  have hL0 := NeZero.pos L
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have he : (L : ℝ) = 2 * n := by exact_mod_cast hL
  have h : ∀ k : ℕ, k ≤ n →
      cos (2 * π * (k : ZMod L).val / L) = 1 - 2 * sin (π / 2 * (k / (n : ℝ))) ^ 2 := by
    intro k hk
    rw [ZMod.val_natCast_of_lt (by omega), he, show 2 * π * k / (2 * n) =
      2 * (π / 2 * (k / (n : ℝ))) by field_simp, cos_two_mul_eq_one_sub]
  unfold frequency symbol inverseFrequency
  rw [h i hi, h j hj]
  congr 2
  ring

/-- An upper bound for the sum of the reciprocal frequencies, with the
zero mode contributing zero, on every even square torus. -/
theorem sum_inv_frequency_le (he : Even L) :
    ∑ k : ZMod L × ZMod L, (frequency k)⁻¹ ≤
      3293 / 5000 * (L : ℝ) ^ 2 + 2 * L := by
  obtain ⟨n, hn⟩ := he
  have hL : L = 2 * n := by omega
  have hn0 : 0 < n := by have := NeZero.pos L; omega
  let F (i j : ZMod L) := (frequency (i, j))⁻¹
  have hF : ∀ i j, 0 ≤ F i j := fun i j ↦ inv_nonneg.mpr (frequency_nonneg _)
  rw [Fintype.sum_prod_type]
  refine (sum_even_le hL (f := fun i ↦ ∑ j, F i j)
    (fun i ↦ sum_nonneg fun j _ ↦ hF i j) (fun i ↦ ?_)).trans ?_
  · simp only [F, frequency, symbol, cos_val_neg]
  refine le_trans ?_ ((sum_inverseFrequency_le hn0).trans_eq ?_)
  · refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (signs_pos i).le
    refine (sum_even_le hL (hF i) (fun j ↦ by simp only [F, frequency, symbol,
      cos_val_neg])).trans_eq ?_
    exact sum_congr rfl fun j hj ↦ congrArg (signs j * ·)
      (inverseFrequency_eq hL (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj)))
  · rw [show (L : ℝ) = 2 * n by exact_mod_cast hL]
    ring

/-! ### The first two moments of the symbol -/

private theorem sum_laplacian (c : ZMod L × ZMod L → ℂ) (x : ZMod L × ZMod L) :
    ∑ k, c k * (symbol k * wave k x) =
      -laplacian (fun y ↦ ∑ k, c k * wave k y) x := by
  simp only [← neg_laplacian_wave, laplacian, mul_neg, mul_add, mul_sub, sum_neg_distrib,
    sum_add_distrib, sum_sub_distrib]

private theorem sum_symbol_wave (x : ZMod L × ZMod L) :
    ∑ k, (symbol k : ℂ) * wave k x =
      -laplacian (fun y ↦ if y = 0 then (L : ℂ) ^ 2 else 0) x := by
  simpa only [one_mul, sum_wave] using sum_laplacian (fun _ ↦ 1) x

omit [NeZero L] in
private theorem one_ne_zero_of_three_le (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have hh := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 L).mp (by exact_mod_cast h))
  omega

/-- The diagonal of the negative Laplacian is four. -/
theorem sum_symbol (hL : 3 ≤ L) :
    ∑ k : ZMod L × ZMod L, symbol k = 4 * (L : ℝ) ^ 2 := by
  have h := sum_symbol_wave (0 : ZMod L × ZMod L)
  have he : ∀ k : ZMod L × ZMod L, wave k 0 = 1 := fun k ↦ by simp [wave]
  simp only [he, mul_one] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h]
  simp [laplacian, Prod.ext_iff, one_ne_zero_of_three_le hL]
  ring

/-- The diagonal of the square of the Laplacian is `4²+4`. We exclude
sides of length two, where there are parallel links. -/
theorem sum_symbol_sq (hL : 3 ≤ L) :
    ∑ k : ZMod L × ZMod L, symbol k ^ 2 = 20 * (L : ℝ) ^ 2 := by
  have h₂ : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have hh := Nat.le_of_dvd two_pos
      ((ZMod.natCast_eq_zero_iff 2 L).mp (by rw [Nat.cast_two, ← one_add_one_eq_two]; exact h))
    omega
  have h₃ : -(1 : ZMod L) - 1 ≠ 0 := by
    rw [show -(1 : ZMod L) - 1 = -(1 + 1) by abel, neg_ne_zero]
    exact h₂
  have h := sum_laplacian (fun k ↦ (symbol k : ℂ)) (0 : ZMod L × ZMod L)
  have he : ∀ k : ZMod L × ZMod L, wave k 0 = 1 := fun k ↦ by simp [wave]
  simp only [he, mul_one, ← sq, sum_symbol_wave] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h]
  simp [laplacian, Prod.ext_iff, one_ne_zero_of_three_le hL, h₂, h₃]
  ring

/-- Lower bound dual to `sum_inv_frequency_le`. At frequency `t` the
minorant `(15t²-t⁴)/(10√5)` is tangent to `t` at `√5`. -/
theorem le_sum_frequency (hL : 3 ≤ L) :
    4 * (L : ℝ) ^ 2 ≤ √5 * ∑ k : ZMod L × ZMod L, frequency k := by
  have h : ∀ k : ZMod L × ZMod L, 15 * symbol k - symbol k ^ 2 ≤
      10 * √5 * frequency k := by
    intro k
    rw [← frequency_sq]
    have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    have hp := frequency_nonneg k
    have he := mul_nonneg (mul_nonneg hp (sq_nonneg (frequency k - √5)))
      (by positivity : 0 ≤ frequency k + 2 * √5)
    linarith only [he, congrArg (fun x ↦ x * (3 * frequency k ^ 2 - 2 * √5 * frequency k)) h5]
  have hs := sum_le_sum (s := univ) (fun k _ ↦ h k)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_symbol hL, sum_symbol_sq hL] at hs
  linarith

end LGT.SquareTorus
