/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicFibreDegree
import LGTLean.Gauge.Lattices.HypercubicParallelPlanes

/-!
# A Poincaré inequality for plaquettes with two or more labels

On the torus `(ℤ_L)^D`, `L ≥ 2`, a plaquette is a pair `(z, q)` of a vertex `z` and a pair of
directions `q = (μ, ν)`, `μ < ν`, in Lean `q : ManyBody.PairIndex (Fin D)`. Two different
plaquettes are neighbours if they have a common link (`LGT.IsNeighbour`). Let `k` be a vector of
`D` real numbers and `χ` the character of `(ℤ_L)^D` with `χ (e_μ) = exp (i k_μ)` for the unit
vectors `e_μ`.

Let `R` be a finite set of labels, and let `v` be a vector with an entry `v_{(q, i)}` for each pair
of directions `q` and each label `i : R`. Let `Q(v)` be the sum of
`|v_{(q, i)} - χ(-z) v_{(q', j)}|²` over all `z`, `q`, `q'`, `i`, `j` such that the plaquettes
`(z, q)` and `(0, q')` are equal or neighbours (`LGT.internalNeighbourForm`).

The main result `LGT.sum_le_internalNeighbourForm_nontrivial`: if `R` has at least two elements,
then for each `L ≥ 2`

  `∑_μ (1 - cos k_μ) ∑ |v_a|² + ∑_{a, b} |v_a - v_b|² ≤ max 1 (D / 4) Q(v)`,

where `a`, `b` run over the pairs `(q, i)`. For `L ≥ 3` the constant `D / 4` holds for any number
of labels (`LGT.sum_le_internalNeighbourForm_character`). The case `L = 2` needs an argument
because two parallel plaquettes can then have two common links.

*Proof.* Let `w_q = ∑_i v_{(q, i)}`, and let `b` be the sum over `q` of
`∑_{i, j} |v_{(q, i)} - v_{(q, j)}|²`. Then `Q(v) ≥ P(w) + (4 D - 5) b`, where `P` is the
corresponding form without labels, and `∑ |v_a|² ≤ ‖w‖² / 2 + b / 4` since there are at least two
labels. So only half of the term `∑_μ (1 - cos k_μ) ‖w‖²` has to be bounded by `P(w)`, which leaves
room for the loss caused for `L = 2` by pairs of plaquettes with two common links.

## Main results

* `LGT.sum_le_internalNeighbourForm_nontrivial` — the inequality for at least two labels.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] [Fact (1 < L)] {R : Type*} [Fintype R]

omit [NeZero L] [Fact (1 < L)] in
private theorem comparison_factor (d : ℝ) (hd : 2 ≤ d) :
    d + 4 * (d - 1) ^ 2 ≤ 8 * max 1 (d / 4) * (2 * d - 3) := by
  by_cases h : d ≤ 4
  · rw [max_eq_left (by linarith : d / 4 ≤ 1)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 - d) (by linarith : 0 ≤ 4 * d - 7)]
  rw [max_eq_right (by linarith : 1 ≤ d / 4)]
  linarith

private theorem half_phase (hD : 2 ≤ D)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (w : PairIndex (Fin D) → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * (normSqSum w / 2) + spreadSq w ≤
      max 1 ((D : ℝ) / 4) * neighbourForm (fun z ↦ χ (-z)) w := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hp : 0 < (D - 1 : ℝ) := by linarith
  have hf := laplace_le_waveDeficit hD k w
  have hw : 0 ≤ waveDeficit k w := le_trans
    (mul_nonneg (mul_nonneg (zero_le_one.trans (waveSlope_ge hD)) (laplaceWave_nonneg k))
      (normSqSum_nonneg _)) hf
  have he : (D : ℝ) * waveSlope D = 2 * (D - 1 : ℝ) := by
    have : 0 < (D : ℝ) := by linarith
    unfold waveSlope
    field_simp
  have hf' := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) D)
  have h2 : laplaceWave k = 2 * ∑ μ, (1 - Real.cos (k μ)) := by
    simp only [laplaceWave, mul_sum, mul_sub, mul_one]
  rw [← mul_assoc, ← mul_assoc, he, h2] at hf'
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (D - 1 : ℝ) by positivity)
  have hs := mul_le_mul_of_nonneg_left (spread_le_waveDeficit hD k w) hp.le
  have hc := mul_le_mul_of_nonneg_right (comparison_factor D hd) hw
  have ht := mul_le_mul_of_nonneg_left (waveDeficit_le_neighbourForm hD hk w)
    (show 0 ≤ max 1 ((D : ℝ) / 4) from le_max_of_le_left zero_le_one)
  linarith only [hf', hs, hc, ht]

private theorem phase_size_bound (hD : 2 ≤ D) (k : Fin D → ℝ) :
    (∑ μ, (1 - Real.cos (k μ))) / 4 + Fintype.card (PairIndex (Fin D)) ≤
      max 1 (D / 4 : ℝ) * (4 * D - 5) := by
  have hc := two_mul_card_pairIndex_real (by omega : 1 ≤ D)
  have hs : ∑ μ, (1 - Real.cos (k μ)) ≤ D * (2 : ℝ) := by
    simpa using sum_le_sum (s := univ) fun μ _ ↦
      (show 1 - Real.cos (k μ) ≤ 2 by linarith [Real.neg_one_le_cos (k μ)])
  rcases eq_or_lt_of_le hD with hd | hd
  · subst D
    norm_num at hc hs ⊢
    rw [hc, Nat.cast_one]
    linarith
  have hd' : 3 ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 _)
    (by linarith : 0 ≤ 4 * (D : ℝ) - 5))
  nlinarith

/-- **Poincaré inequality with at least two labels.** For every `L ≥ 2`, every dimension `D` and
every character `χ` of the torus with `χ (e_μ) = exp (i k_μ)`, the sum of
`∑_μ (1 - cos k_μ) ∑_a |v_a|²` and `∑_{a, b} |v_a - v_b|²` is at most `max 1 (D / 4)` times the
form of the equal and neighbouring plaquettes. -/
theorem sum_le_internalNeighbourForm_nontrivial [Nontrivial R]
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : PairIndex (Fin D) × R → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
      max 1 (D / 4 : ℝ) * internalNeighbourForm (fun z ↦ χ (-z)) v := by
  rcases isEmpty_or_nonempty (PairIndex (Fin D)) with h | ⟨⟨⟨i, j⟩, hij⟩⟩
  · simp [internalNeighbourForm]
  have hD : 2 ≤ D := by change i < j at hij; omega
  let s := ∑ μ, (1 - Real.cos (k μ))
  let w := fun p ↦ ∑ i, v (p, i)
  let b := ∑ p, spreadSq fun i ↦ v (p, i)
  have hs : 0 ≤ s := sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have hb : 0 ≤ b := sum_nonneg fun _ _ ↦ spreadSq_nonneg _
  have hn : normSqSum v ≤ normSqSum w / 2 + b / 4 := by
    have h₂ : (2 : ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.one_lt_card
    have he : (Fintype.card R : ℝ) * normSqSum v = normSqSum w + b / 2 := normSqSum_prod v
    linarith only [he, mul_le_mul_of_nonneg_right h₂ (normSqSum_nonneg v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (internalNeighbourForm_lower (χ := fun z ↦ χ (-z)) hD (fun _ ↦ AddChar.norm_apply _ _)
      (by simp) v)
      (show 0 ≤ max 1 ((D : ℝ) / 4) from le_max_of_le_left zero_le_one))
  change s * normSqSum v + spreadSq v ≤ _
  rw [spreadSq_prod]
  have h := half_phase hD hk w
  have h' := mul_le_mul_of_nonneg_right (phase_size_bound hD k) hb
  unfold s w b at *
  linarith only [h, h', mul_le_mul_of_nonneg_left hn hs]

end LGT

end
