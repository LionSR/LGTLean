/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.CubicDeterminant
import LGTLean.DualWeights.SelectedResolution
import LGTLean.DualWeights.WeightReality

/-!
# Exponential sign loss for resolved weights in every rank

Select the sign labels at the three contacts of the three cubes. Three faces
have multiplicity `N-1`. The sum over every other link label is negative, of
magnitude `binom(N,2) N^(-17)`. This extends the three-dimensional obstruction
to the inequality in arXiv:1811.02817, equation `final_form`, to every `SU(N)`
with `N ≥ 2`. We use the central blocks of `resolvedWeight`.

At each fixed positive coupling this forces exponential sign loss in volume.
The corresponding question after summing *all* labels in dimension three
remains open.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

namespace ThreeCubes

theorem admissible (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    Admissible N (selected hd L) (occupation N hd L) := by
  intro e he
  obtain ⟨i, hi, hi'⟩ := mem_image.mp he
  subst e
  rw [forward_selected hN hd hL hi]
  split <;> simp

open Classical in
/-- **A negative sum of block terms in every rank.** This only fixes the three
sign labels at the contacts. It leaves the labels on the other links free. -/
theorem sum_resolved_contacts (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    (∑ r, if signOn (selected hd L) (occupation N hd L) r then
      resolved N (occupation N hd L) r else 0) =
        -((pairDimension N : ℂ) * (N : ℂ)⁻¹ ^ 17) := by
  rw [sum_resolved_signOn hN _ _ (admissible hN hd hL), splitWeight_occupation hN hd hL]

private theorem exists_negative_re (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∃ r, signOn (selected hd L) (occupation N hd L) r ∧
      (resolved N (occupation N hd L) r).re < 0 := by
  classical
  by_contra! h
  have hsum := congrArg Complex.re (sum_resolved_contacts hN hd hL)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hp : 0 < pairDimension N * (N : ℝ)⁻¹ ^ 17 :=
    mul_pos (pairDimension_pos hN) (by positivity)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, Complex.ofReal_re, Complex.re_sum] at hsum
  apply (not_le_of_gt (neg_lt_zero.mpr hp))
  rw [← hsum]
  refine sum_nonneg fun r _ ↦ ?_
  split
  · next hr => exact h r hr
  · exact le_rfl

/-- At least one individual block at this occupation has negative real weight. -/
theorem exists_negative (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∃ r, signOn (selected hd L) (occupation N hd L) r ∧
      resolved N (occupation N hd L) r < 0 := by
  obtain ⟨r, hr, h⟩ := exists_negative_re hN hd hL
  exact ⟨r, hr, Complex.neg_iff.mpr ⟨h, resolvedWeight_real _ _ _ _⟩⟩

omit [NeZero L] in
theorem occupation_le (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) (q : Oriented d L) :
    occupation N hd L q ≤ N - 1 := by
  by_cases h : occupation N hd L q = 0
  · exact h.le.trans (Nat.zero_le _)
  obtain ⟨p, hp, rfl⟩ := mem_pieces_of_ne_zero h
  rw [occupation_face hd hL hp, multiplicity]
  split <;> omega

omit [NeZero L] in
theorem total_le (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) (p : Plaquette d L) :
    occupation N hd L (p, true) + occupation N hd L (p, false) ≤ N - 1 := by
  by_cases ht : occupation N hd L (p, true) = 0
  · rw [ht, zero_add]
    exact occupation_le hN hd hL _
  by_cases hf : occupation N hd L (p, false) = 0
  · rw [hf, add_zero]
    exact occupation_le hN hd hL _
  obtain ⟨a, ha, he⟩ := mem_pieces_of_ne_zero ht
  obtain ⟨b, hb, he'⟩ := mem_pieces_of_ne_zero hf
  have hab := plaquette_injOn hd hL (List.mem_toFinset.mpr ha)
    (List.mem_toFinset.mpr hb) (by simp [he, he'])
  have : (p, true) = (p, false) := he.symm.trans (hab ▸ he')
  contradiction

private def cubeLinks : Finset Edge :=
  (cubes.flatMap fun f ↦ (List.finRange 4).map (side3 f.1)).toFinset

private theorem card_cubeLinks : #cubeLinks = 33 := by decide +kernel

theorem card_occupied (N : ℕ) (hd : 3 ≤ d) :
    #(occupiedLinks (occupation N hd L)) ≤ 33 := by
  refine le_trans (card_le_card (t := cubeLinks.image (link3 hd L)) ?_)
    (card_image_le.trans card_cubeLinks.le)
  intro e he
  obtain ⟨q, hq, k, rfl⟩ := mem_occupiedLinks.mp he
  obtain ⟨p, hp, rfl⟩ := mem_pieces_of_ne_zero hq
  obtain ⟨b, hf⟩ := in_cubes hp
  obtain ⟨h₁, h₂⟩ := cubes_mem_box _ hf
  rw [face, side_plaquette3 hd p.1.1 h₁ h₂]
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨p.1, hf, List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩⟩))

theorem taylor_occupation (N : ℕ) (hd : 3 ≤ d) (hL : 3 ≤ L) (t : ℝ) :
    taylor t (occupation N hd L) = t ^ 15 * (t ^ (N - 1) / (N - 1).factorial) ^ 3 := by
  let u := fun b ↦ t ^ multiplicity N b / (multiplicity N b).factorial
  have hb : pieces.map Prod.snd =
      List.replicate 6 false ++ [true, true] ++ List.replicate 3 false ++ [true] ++
        List.replicate 6 false := by
    decide +kernel
  rw [taylor, prod_occupation N hd hL (fun _ k ↦ t ^ k / k.factorial) (by simp)]
  change (pieces.map (u ∘ Prod.snd)).prod = _
  rw [← List.map_map, hb]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  simp [u, multiplicity]
  ring

/-- Magnitude of the negative partial sum including the Taylor coefficient. -/
def magnitude (N : ℕ) (t : ℝ) : ℝ :=
  t ^ 15 * (t ^ (N - 1) / (N - 1).factorial) ^ 3 * (pairDimension N * (N : ℝ)⁻¹ ^ 17)

theorem magnitude_pos (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) : 0 < magnitude N t := by
  have : 0 < N := by omega
  have := pairDimension_pos hN
  unfold magnitude
  positivity

end ThreeCubes

open ThreeCubes

/-- **Negative block weights in dimension three, at every rank.** The
total multiplicity of each plaquette need be at most `N - 1`. -/
theorem exists_resolvedWeight_neg_three_all_ranks (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette d L → ℕ) (r : Labels n nbar),
      (∀ p, n p + nbar p ≤ N - 1) ∧ resolvedWeight N n nbar r < 0 := by
  obtain ⟨r, _, hr⟩ := ThreeCubes.exists_negative hN hd hL
  exact ⟨_, _, r, ThreeCubes.total_le hN hd hL, hr⟩

/-- **Exponential decay of the resolved average sign** for `SU(N)` in three or
more dimensions, at any fixed `t = β/(2N) > 0`. -/
theorem resolvedAverageSign_le_exp (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L)
    {t : ℝ} (ht : 0 < t) :
    resolvedAverageSign N d L t ≤ Real.exp
      (-(signRate N d 33 t (magnitude N t) * (L : ℝ) ^ d)) := by
  refine resolvedAverageSign_le_of_negative hN ht.le (magnitude_pos hN ht) (by decide)
    (ThreeCubes.occupation N hd L) (selected hd L) (card_occupied N hd) (admissible hN hd hL) ?_
  rw [activity, taylor_occupation N hd hL, splitWeight_occupation hN hd hL, magnitude]
  push_cast
  ring

/-- One strictly positive rate works for all periods, including odd ones. -/
theorem exists_resolvedAverageSign_rate (hN : 2 ≤ N) (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      0 < resolvedAverageSign N d L t ∧ resolvedAverageSign N d L t ≤
        Real.exp (-(c * (L : ℝ) ^ d)) :=
  ⟨_, signRate_pos (N := N) (d := d) (K := 33) (t := t) (by decide)
    (magnitude_pos hN ht), fun L _ hL ↦
      ⟨resolvedAverageSign_pos _ _ _ _, resolvedAverageSign_le_exp hN hd hL ht⟩⟩

end LGT.DualWeights
