/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Block

/-!
# The change of averages over squares under single spin flips

On the torus `(ℤ/L)²` let `A_j = translatedMean μ n j`, `j ∈ ℤ/2L`, be the signed translates in
the direction `μ` of the average of the Ising spins over a square of side `n ≤ L`
(`LGT.Ising.translatedMean`). Let `x^p` be the configuration `x` with the spin at `p` flipped. For
every `x`,

`∑_p |A_j(x^p) - A_j(x)|² ≤ 4/n²` and `∑_p (E_j |A_j(x^p) - A_j(x)|)² ≤ 4/(Ln)`,

with `E_j` the mean over `j`. If one also averages over `2L` translations in the other direction,
the bound becomes `4/L²`. Indeed a flip at `p` changes `A_j` by `2/n²` if `p` lies in the `j`-th
translate of the square and by zero otherwise, and a given site lies in a fraction `n/L` of the
translates, or is covered by none of them.

These are the constants that enter the counting of low energy states in
`LGT.Winding.TwistedOrbit`.

## Main definitions

* `LGT.Ising.mask`: the indicator function of an interval.

## Main results

* `LGT.Ising.translatedMean_variation`, `LGT.Ising.translatedMean_average_variation`,
  `LGT.Ising.translatedMean_plane_variation`: the three bounds.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- The number of `k < n` with `u = k` in `ℤ/L`; for `n ≤ L` this is the indicator function of
`{0, …, n-1}`. -/
def mask (n : ℕ) (u : ZMod L) : ℝ :=
  ∑ k ∈ range n, if u = (k : ZMod L) then (1 : ℝ) else 0

omit [NeZero L] in
theorem mask_nonneg (n : ℕ) (u : ZMod L) : 0 ≤ mask n u :=
  sum_nonneg fun _ _ ↦ by split <;> simp

/-- For `n ≤ L` the function `mask n` is one on the representatives less than `n`. -/
theorem mask_eq_one {u : ZMod L} (h : u.val < n) (hn : n ≤ L) : mask n u = 1 := by
  refine sum_eq_single_of_mem u.val (mem_range.mpr h) ?_ |>.trans ?_
  · intro k hk hne
    exact ite_eq_right (fun he ↦ hne (by
      rw [he, ZMod.val_natCast_of_lt ((mem_range.mp hk).trans_le hn)]))
  simp

private theorem mask_le_one (h : n ≤ L) (u : ZMod L) : mask n u ≤ 1 := by
  have he (k : ℕ) (hk : k ∈ range n) : u = (k : ZMod L) ↔ u.val = k := by
    refine ⟨fun h' ↦ ?_, fun h' ↦ by rw [← h', ZMod.natCast_zmod_val]⟩
    rw [h', ZMod.val_natCast_of_lt ((mem_range.mp hk).trans_le h)]
  rw [mask, sum_congr rfl (g := fun k ↦ if u.val = k then (1 : ℝ) else 0)
    (fun k hk ↦ by simp only [he k hk]), sum_ite_eq]
  split <;> simp

private theorem sum_mask (n : ℕ) : ∑ u : ZMod L, mask n u = n := by
  unfold mask
  rw [sum_comm]
  simp

/-- The mean over `j ∈ ℤ/2L` of `mask n (u - j)` is `n/L`. -/
theorem expect_mask (n : ℕ) (u : ZMod L) :
    (𝔼 j : ZMod (2 * L), mask n (u - (j.val : ZMod L))) = (n : ℝ) / L := by
  let g (t : ZMod L) := mask n (u - t)
  have hg (a : ℕ) : ∑ k ∈ range L, g ((a + k : ℕ) : ZMod L) = n := by
    rw [sum_range_natCast_add]
    exact (Equiv.sum_comp (Equiv.subLeft u) (mask n)).trans (sum_mask n)
  have hs : ∑ j : ZMod (2 * L), g (j.val : ZMod L) = 2 * (n : ℝ) := by
    rw [← sum_range_natCast_add (fun j : ZMod (2 * L) ↦ g (j.val : ZMod L)) 0]
    simp only [zero_add]
    trans ∑ j ∈ range (2 * L), g (j : ZMod L)
    · exact sum_congr rfl fun j hj ↦ by rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
    rw [two_mul L, sum_range_add, hg L, two_mul]
    congr 1
    simpa using hg 0
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  change (∑ j : ZMod (2 * L), g (j.val : ZMod L)) / _ = _
  rw [hs]
  push_cast
  field_simp

variable (μ : Fin 2)

private theorem sum_mask_prod (n : ℕ) (u : ZMod L) :
    ∑ p : 𝕍, mask n (p (μ + 1)) * mask n (p μ - u) = (n : ℝ) ^ 2 := by
  have h : ∑ z : ZMod L, mask n (z - u) = n :=
    (Equiv.sum_comp (Equiv.subRight u) (mask n)).trans (sum_mask n)
  rw [← Equiv.sum_comp (LGT.Z2.vertexEquiv L), Fintype.sum_prod_type]
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) μ with hμ | hμ
  · rw [hμ, zero_add]
    change (∑ z : ZMod L, ∑ w : ZMod L, mask n w * mask n (z - u)) = _
    simp only [← sum_mul, ← mul_sum, sum_mask, h, sq]
  rw [hμ, show (1 : Fin 2) + 1 = 0 by decide]
  change (∑ z : ZMod L, ∑ w : ZMod L, mask n z * mask n (w - u)) = _
  simp only [← sum_mul, ← mul_sum, sum_mask, h, sq]

omit [NeZero L] in
private theorem mean_flip_le (hn : 0 < n) (p : 𝕍) (x : 𝒮) :
    ‖squareSpinMean n (flipSpin p x) - squareSpinMean n x‖ ≤
      2 / (n : ℝ) ^ 2 * mask n (p (μ + 1)) * mask n (p μ) := by
  rw [squareSpinMean_apply μ, squareSpinMean_apply μ, ← sub_div, norm_div, norm_pow,
    Complex.norm_natCast, div_le_iff₀ (by positivity), ← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range n, ∑ k ∈ range n,
        2 * (if p (μ + 1) = (t : ZMod L) then (1 : ℝ) else 0) *
          (if p μ = (k : ZMod L) then (1 : ℝ) else 0) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
      let q : 𝕍 := Pi.single (μ + 1) (t : ZMod L) + Pi.single μ (k : ZMod L)
      by_cases h : q = p
      · have ht : p (μ + 1) = (t : ZMod L) := by
          rw [← h]
          simp [q]
        have hk : p μ = (k : ZMod L) := by
          rw [← h]
          simp [q]
        rw [ite_eq_left ht, ite_eq_left hk]
        exact (norm_sub_le _ _).trans (by rw [norm_signR_complex, norm_signR_complex]; norm_num)
      rw [flipSpin, Function.update_of_ne h, sub_self, norm_zero]
      positivity
    _ = _ := by
      simp only [← mul_sum, ← sum_mul, mask]
      field_simp

private theorem translate_flip_le (hn : 0 < n) (j : ZMod (2 * L)) (p : 𝕍) (x : 𝒮) :
    ‖translatedMean μ n j (flipSpin p x) - translatedMean μ n j x‖ ≤
      2 / (n : ℝ) ^ 2 * mask n (p (μ + 1)) * mask n (p μ - (j.val : ZMod L)) := by
  have hf := signedTranslation_flip μ x (p - Pi.single μ (j.val : ZMod L)) j.val
  rw [sub_add_cancel] at hf
  rw [translatedMean, translatedMean, hf]
  have h := mean_flip_le μ hn (p - Pi.single μ (j.val : ZMod L)) ((signedTranslation L μ)^[j.val] x)
  simpa only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne
    (Ne.symm (transverse_ne μ)), sub_zero] using h


private theorem variation_sum (hn : 0 < n) (j : ZMod (2 * L)) (x : 𝒮) :
    ∑ p, ‖translatedMean μ n j (flipSpin p x) - translatedMean μ n j x‖ ≤ 2 := by
  refine (sum_le_sum (s := univ) (fun p _ ↦ translate_flip_le μ hn j p x)).trans_eq ?_
  simp only [mul_assoc, ← mul_sum, sum_mask_prod]
  field_simp

/-- For `0 < n ≤ L` the squared changes of one translate of the average under all single flips add
up to at most `4/n²`. -/
theorem translatedMean_variation (hn : 0 < n) (hL : n ≤ L) (j : ZMod (2 * L)) (x : 𝒮) :
    ∑ p, ‖translatedMean μ n j (flipSpin p x) - translatedMean μ n j x‖ ^ 2 ≤
      4 / (n : ℝ) ^ 2 := by
  let D (p) := ‖translatedMean μ n j (flipSpin p x) - translatedMean μ n j x‖
  have hd (p) : D p ≤ 2 / (n : ℝ) ^ 2 := by
    refine (translate_flip_le μ hn j p x).trans ?_
    have hm := mask_nonneg n (p (μ + 1))
    exact (mul_le_of_le_one_right (by positivity) (mask_le_one hL _)).trans
      (mul_le_of_le_one_right (by positivity) (mask_le_one hL _))
  calc
    _ ≤ ∑ p, D p * (2 / (n : ℝ) ^ 2) := sum_le_sum fun p _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hd p) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (variation_sum μ hn j x) (by positivity :
        0 ≤ 2 / (n : ℝ) ^ 2)).trans_eq (by ring)

/-- For `0 < n ≤ L` let `c_p` be the mean over the translates `j ∈ ℤ/2L` of the absolute changes
under the flip at `p`. Then `∑_p c_p² ≤ 4/(Ln)`. -/
theorem translatedMean_average_variation (hn : 0 < n) (hL : n ≤ L) (x : 𝒮) :
    ∑ p, (𝔼 j, ‖translatedMean μ n j (flipSpin p x) - translatedMean μ n j x‖) ^ 2 ≤
      4 / ((L : ℝ) * n) := by
  let D (p) := 𝔼 j, ‖translatedMean μ n j (flipSpin p x) - translatedMean μ n j x‖
  have hs : ∑ p, D p ≤ 2 := by
    unfold D
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun j _ ↦ variation_sum μ hn j x
  have hd (p) : D p ≤ 2 / ((L : ℝ) * n) := by
    refine (expect_le_expect (s := univ) (fun j _ ↦ translate_flip_le μ hn j p x)).trans ?_
    rw [← mul_expect, expect_mask]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity : 0 ≤ 2 / (n : ℝ) ^ 2) (mask_le_one hL _))
      (by positivity : 0 ≤ (n : ℝ) / L)).trans_eq (by field_simp)
  calc
    _ ≤ ∑ p, D p * (2 / ((L : ℝ) * n)) := sum_le_sum fun p _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hd p) (expect_nonneg fun _ _ ↦ norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2 / ((L : ℝ) * n))).trans_eq
        (by ring)

/-- Let `S` be a permutation of the configurations whose powers carry the flip at a site to the
flip at the site translated in the direction transverse to `μ`. Let `c_p` be the mean over `2L`
translates in both directions of the absolute changes under the flip at `p`. Then
`∑_p c_p² ≤ 4/L²`. -/
theorem translatedMean_plane_variation (hn : 0 < n) {S : Equiv.Perm 𝒮}
    (hs : ∀ (x : 𝒮) (p : 𝕍) (k : ℕ),
      S^[k] (flipSpin (p + Pi.single (μ + 1) (k : ZMod L)) x) = flipSpin p (S^[k] x))
    (x : 𝒮) :
    ∑ p, (𝔼 j, 𝔼 k : ZMod (2 * L), ‖translatedMean μ n j (S^[k.val] (flipSpin p x)) -
      translatedMean μ n j (S^[k.val] x)‖) ^ 2 ≤ 4 / (L : ℝ) ^ 2 := by
  have he (p : 𝕍) (j k : ZMod (2 * L)) :
      ‖translatedMean μ n j (S^[k.val] (flipSpin p x)) -
        translatedMean μ n j (S^[k.val] x)‖ ≤
      2 / (n : ℝ) ^ 2 * mask n (p (μ + 1) - (k.val : ZMod L)) *
        mask n (p μ - (j.val : ZMod L)) := by
    let q := p - Pi.single (μ + 1) (k.val : ZMod L)
    have h := hs x q k.val
    unfold q at h
    rw [sub_add_cancel] at h
    rw [h]
    simpa only [q, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (transverse_ne μ), sub_zero]
      using translate_flip_le μ hn j q (S^[k.val] x)
  have hc : (Fintype.card (𝕍) : ℝ) = (L : ℝ) ^ 2 := by simp [ZMod.card]
  calc
    _ ≤ ∑ _ : 𝕍, (2 / (L : ℝ) ^ 2) ^ 2 := by
      refine sum_le_sum fun p _ ↦ pow_le_pow_left₀
        (expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ norm_nonneg _) ?_ 2
      refine (expect_le_expect (s := univ) (fun j _ ↦
        expect_le_expect (s := univ) (fun k _ ↦ he p j k))).trans_eq ?_
      simp only [← expect_mul, ← mul_expect, expect_mask]
      field_simp
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, hc]
      field_simp
      norm_num

end LGT.Ising
