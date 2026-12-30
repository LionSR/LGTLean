/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.DoubleDiscWeights
import LGTLean.Models.DualWeights.UnitarySign

/-!
# Exponential decay after summing all link labels

A balanced negative occupation at order 30 suffices in all ranks for both
`SU(N)` and `U(N)`. Its 53-link support and activity give the same explicit
rate for the two Wilson ensembles, at any fixed positive coupling.
-/

open Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

namespace DoubleDisc

private def links : Finset (Label × Fin 4) :=
  (faces.flatMap fun f ↦ (boundary f).map Prod.fst).toFinset

private theorem card_links : #links = 53 := by decide +kernel

theorem card_occupied (hd : 4 ≤ d) :
    #(occupiedLinks (occupation hd L faces)) ≤ 53 := by
  refine le_trans (card_le_card (t := links.image (link hd L)) ?_)
    (card_image_le.trans card_links.le)
  intro e he
  obtain ⟨q, hq, k, rfl⟩ := mem_occupiedLinks.mp he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero hq))
  obtain ⟨hi, hj⟩ := in_box f hf
  have h (a : Label × Fin 4) (ha : a ∈ (boundary f).map Prod.fst) :
      link hd L a ∈ links.image (link hd L) :=
    mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨f, hf, ha⟩))
  obtain ⟨v, ⟨⟨i, j⟩, hij⟩, b⟩ := f
  change digit v i < 2 at hi
  change digit v j < 2 at hj
  have ha := h (v, i) (by cases b <;> simp [boundary])
  have hb := h (v, j) (by cases b <;> simp [boundary])
  have hc := h (shift v i, j) (by cases b <;> simp [boundary])
  have hd' := h (shift v j, i) (by cases b <;> simp [boundary])
  simp only [link, site_shift hd v i hi, site_shift hd v j hj] at ha hb hc hd'
  fin_cases k
  · exact ha
  · exact hc
  · exact hd'
  · exact hb

omit [NeZero L] in
private theorem embed_injective (hd : 4 ≤ d) (hL : 3 ≤ L) :
    (embed hd L).Injective := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.mp (plaquette_injective hd hL h₁)
  exact Prod.ext h₃ (Prod.ext h₄ h₂)

/-- Each of the two repeated plaquettes contributes a factor `1/2!`. -/
theorem taylor_occupation (hd : 4 ≤ d) (hL : 3 ≤ L) (t : ℝ) :
    taylor t (occupation hd L faces) = t ^ 30 / 4 := by
  let F (q : Oriented d L) := t ^ occupation hd L faces q /
    ((occupation hd L faces q).factorial : ℝ)
  change ∏ q, F q = _
  have h := embed_injective hd hL
  rw [← Finset.prod_subset (f := F) (subset_univ (faces.toFinset.image (embed hd L))) ?_,
    prod_image h.injOn]
  · simp only [F, occupation, List.count_map_of_injective _ _ h, prod_div_distrib,
      prod_pow_eq_pow_sum, ← Nat.cast_prod]
    rw [show (∑ f ∈ faces.toFinset, faces.count f) = 30 by decide +kernel,
      show (∏ f ∈ faces.toFinset, (faces.count f).factorial) = 4 by decide +kernel]
    norm_num
  intro q _ hq
  have hq' : q ∉ faces.map (embed hd L) := by simpa using hq
  simp [F, occupation, List.count_eq_zero_of_not_mem hq']

end DoubleDisc

/-- Absolute value including the Taylor factor of the 30-copy configuration. -/
def discActivity (N : ℕ) (t : ℝ) : ℝ :=
  t ^ 30 * ((N : ℝ)⁻¹ ^ 26 / ((N : ℝ) ^ 2 - 1))

theorem discActivity_pos (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) : 0 < discActivity N t := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
  unfold discActivity
  positivity

private theorem disc_value (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) (t : ℝ) :
    (taylor t (DoubleDisc.occupation hd L DoubleDisc.faces) : ℂ) *
      weight N (fun p ↦ DoubleDisc.occupation hd L DoubleDisc.faces (p, true))
        (fun p ↦ DoubleDisc.occupation hd L DoubleDisc.faces (p, false)) =
          -(discActivity N t : ℂ) := by
  rw [DoubleDisc.taylor_occupation hd hL, DoubleDisc.weight_faces hN hd hL, discActivity]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Exponential decay in volume after contraction** for `SU(N)`. -/
theorem averageSign_le_exp (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) {t : ℝ} (ht : 0 < t) :
    averageSign N d L t ≤
      Real.exp (-(signRate N d 53 t (discActivity N t) * (L : ℝ) ^ d)) :=
  averageSign_le_of_negative ht.le (discActivity_pos hN ht) (by decide)
    _ (DoubleDisc.card_occupied hd) (disc_value hN hd hL t)

/-- **Exponential decay in volume after contraction** for `U(N)`. -/
theorem unitaryAverageSign_le_exp (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L)
    {t : ℝ} (ht : 0 < t) :
    unitaryAverageSign N d L t ≤
      Real.exp (-(signRate N d 53 t (discActivity N t) * (L : ℝ) ^ d)) := by
  simp only [unitaryAverageSign, unitaryAbsolutePartition, unitaryWeight_eq hN]
  exact (unitarySeries hN d L t).contracted_bound ht.le (discActivity_pos hN ht)
    (by decide) _ (DoubleDisc.card_occupied hd) (disc_value hN hd hL t)
    fun i ↦ ((DoubleDisc.balanced hd L).move i).neutral_add

/-- One positive rate, independent of the extent, works for both groups. -/
theorem exists_averageSign_rate (hN : 2 ≤ N) (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      max (averageSign N d L t) (unitaryAverageSign N d L t) ≤
        Real.exp (-(c * (L : ℝ) ^ d)) :=
  ⟨_, signRate_pos (N := N) (d := d) (K := 53) (t := t) (by decide)
    (discActivity_pos hN ht), fun L _ hL ↦
      max_le (averageSign_le_exp hN hd hL ht) (unitaryAverageSign_le_exp hN hd hL ht)⟩

end LGT.DualWeights
