/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOverlapBound

/-!
# The form of neighbouring plaquettes on a torus of side two

On the torus `(ℤ_L)^D`, `L ≥ 2`, a plaquette is a pair `(z, q)` of a vertex `z` and a pair of
directions `q = (μ, ν)`, `μ < ν`, in Lean `q : ManyBody.PairIndex (Fin D)`. Two different
plaquettes are neighbours if they have a common link (`LGT.IsNeighbour`). Let `k` be a vector of
`D` real numbers and `χ` the character of `(ℤ_L)^D` with `χ (e_μ) = exp (i k_μ)` for the unit
vectors `e_μ`.

For `v : PairIndex (Fin D) → ℂ` let `P(v)` be the sum of `|v_q - χ(-z) v_{q'}|²` over all `z`, `q`,
`q'` such that `(z, q)` and `(0, q')` are neighbours (`LGT.neighbourForm`).

Let `B(k)` be the matrix with the rows `q = (μ, ν)` and the columns the directions, with the
entries `1 + exp (i k_ν)` in the column `μ` and `1 + exp (i k_μ)` in the column `ν` and `0`
elsewhere (`ManyBody.pairFactor 1 (LGT.plusWave k)`), and let `W(v) = 8 (D - 1) ‖v‖² - ‖B(k)ᴴ v‖²`
(`LGT.waveDeficit k v`).

If each term of `P(v)` is multiplied by the number of common links of the two plaquettes, the sum
is `2 W(v)` (`LGT.sum_plaquetteOverlap_eq`). For `L ≥ 3` this number is one for all neighbours. For
`L = 2` two parallel plaquettes can have two common links, and the main result bounds the resulting
difference: for all `L ≥ 2` and `D ≥ 2`

  `(2 D - 3) W(v) ≤ (D - 1) P(v)`.

*Proof.* Only the terms with `q = q'` can have the weight two, hence `2 W(v) ≤ P(v) + S / 2`, where
`S` is the sum of the weighted terms with `q = q'`. Each direction belongs to `D - 1` pairs `q`,
and the Cauchy–Schwarz inequality for the components of `B(k)ᴴ v` gives `(D - 1) S ≤ 2 W(v)`.

## Main results

* `LGT.waveDeficit_le_neighbourForm` — the comparison for all `L ≥ 2`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] [Fact (1 < L)]

private theorem sum_pair_diagonal {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (q : PairIndex (Fin D)) :
    ∑ z, plaquetteOverlap z q q * (χ (-z)).re =
      ∑ i, ‖pairFactor 1 (plusWave k) q i‖ ^ 2 := by
  have h := congrArg Complex.re (pair_wave_entry hk q q)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_comm] using h.symm

private theorem sum_pair_parallel {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (q : PairIndex (Fin D)) (x : ℂ) :
    ∑ z, plaquetteOverlap z q q * ‖x - χ (-z) * x‖ ^ 2 =
      2 * (8 - ∑ i, ‖pairFactor 1 (plusWave k) q i‖ ^ 2) * ‖x‖ ^ 2 := by
  have hw := sum_pair_diagonal (L := L) (χ := 1) (k := 0) (by simp) q
  have h0 (i : Fin D) : ‖pairFactor 1 (plusWave 0) q i‖ ^ 2 =
      if i = q.val.1 ∨ i = q.val.2 then 4 else 0 := by
    by_cases h : i = q.val.1
    · subst i
      norm_num [pairFactor, plusWave, q.property.ne]
    by_cases h' : i = q.val.2
    · subst i
      norm_num [pairFactor, plusWave, h]
    simp [pairFactor, h, h']
  have hs : (univ.filter fun i ↦ i = q.val.1 ∨ i = q.val.2) = {q.val.1, q.val.2} := by
    ext
    simp
  simp only [_root_.one_apply, Complex.one_re, mul_one, h0] at hw
  rw [← sum_filter, hs, sum_pair q.property.ne] at hw
  have he (z) : plaquetteOverlap z q q * ‖x - χ (-z) * x‖ ^ 2 =
      2 * (plaquetteOverlap z q q - plaquetteOverlap z q q * (χ (-z)).re) * ‖x‖ ^ 2 := by
    rw [← one_sub_mul, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    simp
    ring
  simp_rw [he]
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, hw, sum_pair_diagonal hk]
  norm_num

private theorem pair_adjoint_diagonal (hD : 2 ≤ D) (k : Fin D → ℝ)
    (v : PairIndex (Fin D) → ℂ) :
    normSqSum ((pairFactor 1 (plusWave k))ᴴ *ᵥ v) ≤
      (D - 1 : ℝ) * ∑ q, (∑ i, ‖pairFactor 1 (plusWave k) q i‖ ^ 2) * ‖v q‖ ^ 2 := by
  let B := pairFactor 1 (plusWave k)
  unfold normSqSum
  simp_rw [sum_mul]
  rw [sum_comm (f := fun q i ↦ ‖B q i‖ ^ 2 * ‖v q‖ ^ 2), mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  let T := univ.filter (fun q : PairIndex (Fin D) ↦ i = q.val.1 ∨ i = q.val.2)
  have h : (Bᴴ *ᵥ v) i = ∑ q ∈ T, Bᴴ i q * v q := by
    change (∑ q, Bᴴ i q * v q) = _
    symm
    refine sum_subset (subset_univ _) fun q _ hq ↦ ?_
    have hh : ¬ (i = q.val.1 ∨ i = q.val.2) := fun h ↦ hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [B, pairFactor, (not_or.mp hh).1, (not_or.mp hh).2]
  rw [show pairFactor 1 (plusWave k) = B from rfl, h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  have hc : T.card = D - 1 := card_directions_containing i
  rw [hc, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  refine mul_le_mul_of_nonneg_left ?_ (by exact sub_nonneg.mpr (by exact_mod_cast
    (by omega : 1 ≤ D)))
  simp only [norm_mul, conjTranspose_apply, norm_star, mul_pow]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)

private theorem parallel_cost_le (hD : 2 ≤ D)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : PairIndex (Fin D) → ℂ) :
    (D - 1 : ℝ) * (∑ z, ∑ q, plaquetteOverlap z q q * ‖v q - χ (-z) * v q‖ ^ 2) ≤
      2 * waveDeficit k v := by
  rw [sum_comm]
  simp_rw [sum_pair_parallel hk, mul_assoc (2 : ℝ), sub_mul]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, waveDeficit, normSqSum]
  linarith only [pair_adjoint_diagonal hD k v]

omit [NeZero L] in
open Classical in
private theorem overlap_term_le (z : Fin D → ZMod L) (q p : PairIndex (Fin D))
    (χ : AddChar (Fin D → ZMod L) ℂ) (v : PairIndex (Fin D) → ℂ) :
    plaquetteOverlap z q p * ‖v q - χ (-z) * v p‖ ^ 2 ≤
      (if IsNeighbour z q p then ‖v q - χ (-z) * v p‖ ^ 2 else 0) +
      (if p = q then plaquetteOverlap z q q * ‖v q - χ (-z) * v q‖ ^ 2 / 2 else 0) := by
  by_cases he : (z, q) = (0, p)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp
  by_cases hd : Disjoint (hypercubicSquares L D (z, q)).2.links
      (hypercubicSquares L D (0, p)).2.links
  · rw [plaquetteOverlap_of_disjoint hd, zero_mul]
    have h : 0 ≤ plaquetteOverlap z q q := by unfold plaquetteOverlap; positivity
    split_ifs <;> positivity
  rw [ite_eq_left (show IsNeighbour z q p from ⟨he, hd⟩)]
  split
  next h =>
    subst p
    have hz : z ≠ 0 := fun h ↦ he (Prod.ext h rfl)
    linarith only [mul_le_mul_of_nonneg_right (plaquetteOverlap_parallel hz q)
      (sq_nonneg ‖v q - χ (-z) * v q‖)]
  next h =>
    rw [add_zero]
    exact mul_le_of_le_one_left (sq_nonneg _) (plaquetteOverlap_ne (Ne.symm h))

/-- For `L ≥ 2`, `D ≥ 2` and a character `χ` with `χ (e_μ) = exp (i k_μ)`, the form of the
neighbouring plaquettes satisfies `(2 D - 3) waveDeficit k v ≤ (D - 1) P(v)`. For `L ≥ 3` the
identity `P(v) = 2 waveDeficit k v` is stronger. -/
theorem waveDeficit_le_neighbourForm (hD : 2 ≤ D)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : PairIndex (Fin D) → ℂ) :
    (2 * D - 3 : ℝ) * waveDeficit k v ≤
      (D - 1 : ℝ) * neighbourForm (fun z ↦ χ (-z)) v := by
  classical
  have hf := sum_le_sum (s := univ) fun z _ ↦ sum_le_sum (s := univ) fun q _ ↦
    sum_le_sum (s := univ) fun p _ ↦ overlap_term_le z q p χ v
  rw [sum_plaquetteOverlap_eq hD hk] at hf
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div] at hf
  have hd : (0 : ℝ) ≤ D - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ D))
  unfold neighbourForm
  linarith only [mul_le_mul_of_nonneg_left hf hd, parallel_cost_le hD hk v]

end LGT

end
