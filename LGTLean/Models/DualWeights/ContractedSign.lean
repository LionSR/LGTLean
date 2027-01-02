/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.DoubleDiscWeights
import LGTLean.Models.DualWeights.UnitarySign

/-!
# Exponential decay of the average sign for `SU(N)` and `U(N)`

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links. The average sign is the Wilson partition function at `t = β/(2N)` divided by the sum
over the occupations of the absolute values of `∏_q t^{n_q} / n_q! · W(n)`; it is `averageSign`
for `SU(N)` and `unitaryAverageSign` for `U(N)`.

For `N ≥ 2`, `d ≥ 4` and every fixed `t > 0` there is `γ > 0` such that both quotients are at most
`exp(-γ L^d)` for all `L ≥ 3`. So the sum over occupations has an exponentially small average sign
at every coupling.

*Idea of the proof.* The occupation by the `30` plaquettes of
`LGTLean/Models/DualWeights/DoubleDisc.lean` has `53` links and, with its coefficient `t^30 / 4`,
the term `-t^30 N^{-26} / (N² - 1)` for both groups. Disjoint translates of it can be inserted
independently into the expansion (`LGT.DualWeights.sign_test_translates`), which gives
`γ = signRate N d 53 t a` with `a` the absolute value of this term.

## Main definitions

* `LGT.DualWeights.discActivity`

## Main results

* `LGT.DualWeights.averageSign_le_exp`, `LGT.DualWeights.unitaryAverageSign_le_exp`,
  `LGT.DualWeights.exists_averageSign_rate`
-/

open Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

namespace DoubleDisc

private def links : Finset (Label × Fin 4) :=
  (faces.flatMap fun f ↦ (boundary f).map Prod.fst).toFinset

private theorem card_links : #links = 53 := by decide +kernel

/-- The occupation by the 30 plaquettes has at most 53 links. -/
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

/-- The coefficient of the occupation by the 30 plaquettes is `t^30 / 4`: two of the plaquettes
occur twice and contribute `1/2!` each. -/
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

/-- The absolute value `t^30 N^{-26} / (N² - 1)` of the term of the 30 plaquettes in the
expansion. -/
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

/-- **Exponential decay of the average sign for `SU(N)`**, for `N ≥ 2`, `d ≥ 4`, `L ≥ 3` and
`t > 0`: it is at most `exp(-γ L^d)` with `γ = signRate N d 53 t (discActivity N t)`. -/
theorem averageSign_le_exp (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) {t : ℝ} (ht : 0 < t) :
    averageSign N d L t ≤
      Real.exp (-(signRate N d 53 t (discActivity N t) * (L : ℝ) ^ d)) :=
  averageSign_le_of_negative ht.le (discActivity_pos hN ht) (by decide)
    _ (DoubleDisc.card_occupied hd) (disc_value hN hd hL t)

/-- **Exponential decay of the average sign for `U(N)`**, with the same rate as for `SU(N)`, for
`N ≥ 2`, `d ≥ 4`, `L ≥ 3` and `t > 0`. -/
theorem unitaryAverageSign_le_exp (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L)
    {t : ℝ} (ht : 0 < t) :
    unitaryAverageSign N d L t ≤
      Real.exp (-(signRate N d 53 t (discActivity N t) * (L : ℝ) ^ d)) := by
  simp only [unitaryAverageSign, unitaryAbsolutePartition, unitaryWeight_eq hN]
  exact (unitarySeries hN d L t).contracted_bound ht.le (discActivity_pos hN ht)
    (by decide) _ (DoubleDisc.card_occupied hd) (disc_value hN hd hL t)
    fun i ↦ ((DoubleDisc.balanced hd L).move i).neutral_add

/-- For `N ≥ 2`, `d ≥ 4` and `t > 0` there is `c > 0` such that the average signs for `SU(N)` and
`U(N)` are at most `exp(-c L^d)` for all `L ≥ 3`. -/
theorem exists_averageSign_rate (hN : 2 ≤ N) (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      max (averageSign N d L t) (unitaryAverageSign N d L t) ≤
        Real.exp (-(c * (L : ℝ) ^ d)) :=
  ⟨_, signRate_pos (N := N) (d := d) (K := 53) (t := t) (by decide)
    (discActivity_pos hN ht), fun L _ hL ↦
      max_le (averageSign_le_exp hN hd hL ht) (unitaryAverageSign_le_exp hN hd hL ht)⟩

end LGT.DualWeights
