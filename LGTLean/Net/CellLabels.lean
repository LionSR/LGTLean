/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Real

/-!
# Finitely many labels of equal weight for a probability space

Let `π` be a probability measure on `Y` and `C j` a finite partition of `Y` in measurable sets. For
a large number `M` take `⌊M π(C j)⌋` labels for the set `C j`, each with the density
`1 / π(C j)` on `C j`, and as many more labels as are missing to `M + 1`, all with the density that
is then left. So all `M + 1` labels have the same weight, and the sum of their densities is
constant. At most `1 + #j` labels do not belong to one of the sets
(`LGT.exists_cellLabels`).

`LGT.exists_cells`: a compact metrizable space has partitions in sets inside of the sets of a given
open cover.
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace LGT

variable {Y : Type*} [MeasurableSpace Y]

/-- A partition that is finer than an open cover. -/
theorem exists_cells [TopologicalSpace Y] [CompactSpace Y] [OpensMeasurableSpace Y]
    {O : Y → Set Y} (hO : ∀ y, IsOpen (O y)) (hy : ∀ y, y ∈ O y) :
    ∃ (n : ℕ) (C : Fin n → Set Y), (∀ j, MeasurableSet (C j)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ j, C j = Set.univ) ∧ ∀ j, ∃ y, C j ⊆ O y := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    fun y _ ↦ Set.mem_iUnion.2 ⟨y, hy y⟩
  set e := t.equivFin
  set D : Fin #t → Set Y := fun j ↦ O (e.symm j) with hD
  refine ⟨#t, disjointed D, fun j ↦ ?_, disjoint_disjointed D, ?_, fun j ↦
    ⟨_, disjointed_subset D j⟩⟩
  · rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hO _).measurableSet.diff (Finset.measurableSet_biUnion _ fun i _ ↦ (hO _).measurableSet)
  · rw [iUnion_disjointed]
    refine Set.eq_univ_of_univ_subset (ht.trans fun y hy ↦ ?_)
    obtain ⟨z, hz, h1⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion.2 ⟨e ⟨z, hz⟩, by simpa [hD] using h1⟩

/-- The numbers of the labels and the density of the rest, for the probabilities `p`. -/
theorem exists_label_numbers {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (M : ℕ) : ∃ (k : Fin n → ℕ) (r : ℕ) (t : Fin n → ℝ), ∑ j, k j + r = M + 1 ∧ r ≤ n + 1 ∧
      (∀ j, 0 ≤ t j) ∧ (∀ j, k j * (1 / p j) + r * t j = M + 1) ∧ ∑ j, t j * p j = 1 ∧
        (∀ j, 0 < k j → 0 < p j) ∧ ∀ j, 1 ≤ M * p j → 0 < k j := by
  set k : Fin n → ℕ := fun j ↦ ⌊M * p j⌋₊ with hk
  have hk1 : ∀ j, (k j : ℝ) ≤ M * p j := fun j ↦ Nat.floor_le (by have := hp0 j; positivity)
  have hk2 : ∀ j, M * p j < k j + 1 := fun j ↦ Nat.lt_floor_add_one _
  have hksum : ∑ j, k j ≤ M := by
    have h1 : ((∑ j, k j : ℕ) : ℝ) ≤ M := by
      push_cast
      calc _ ≤ ∑ j, M * p j := sum_le_sum fun j _ ↦ hk1 j
        _ = M := by rw [← mul_sum, hp1, mul_one]
    exact_mod_cast h1
  set r := M + 1 - ∑ j, k j with hr
  have hr1 : 1 ≤ r := by omega
  have hrR : (r : ℝ) = M + 1 - ∑ j, (k j : ℝ) := by
    rw [hr, Nat.cast_sub (by omega)]; push_cast; ring
  have hr2 : r ≤ n + 1 := by
    have h1 : (r : ℝ) ≤ n + 1 := by
      have h2 : ∑ j, M * p j ≤ ∑ j, ((k j : ℝ) + 1) := sum_le_sum fun j _ ↦ (hk2 j).le
      rw [← mul_sum, hp1, sum_add_distrib] at h2
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
      rw [hrR]
      linarith
    exact_mod_cast h1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  set t : Fin n → ℝ := fun j ↦ (M + 1 - k j / p j) / r with ht
  have hkp : ∀ j, (k j : ℝ) / p j ≤ M := fun j ↦ by
    rcases (hp0 j).eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · exact (div_le_iff₀ h).2 (hk1 j)
  have hkp' : ∀ j, p j * (k j / p j) = k j := fun j ↦ by
    rcases (hp0 j).eq_or_lt with h | h
    · have h1 := hk1 j
      rw [← h, mul_zero] at h1
      rw [← h, zero_mul]
      exact (le_antisymm h1 (Nat.cast_nonneg _)).symm
    · field_simp
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ div_nonneg (by linarith [hkp j]) hr0.le
  refine ⟨k, r, t, by omega, hr2, ht0, fun j ↦ ?_, ?_, fun j hj ↦ ?_, fun j hj ↦ Nat.floor_pos.2 hj⟩
  · rw [ht]
    field_simp
    ring
  · have h2 : ∀ j, t j * p j = ((M + 1) * p j - k j) / r := fun j ↦ by
      rw [ht, ← hkp' j]; ring
    rw [sum_congr rfl fun j _ ↦ h2 j, ← sum_div, sum_sub_distrib, ← mul_sum, hp1, mul_one,
      ← hrR, div_self hr0.ne']
  · refine (hp0 j).lt_of_ne fun h ↦ ?_
    simp [hk, ← h] at hj

/-- **Labels of equal weight.** See the module docstring. The label `some j` is for the set `C j`
and `none` for the rest. -/
theorem exists_cellLabels (π : Measure Y) [IsProbabilityMeasure π] {n : ℕ} {C : Fin n → Set Y}
    (hC : ∀ j, MeasurableSet (C j)) (hd : Pairwise (Function.onFun Disjoint C))
    (hu : ⋃ j, C j = Set.univ) (M : ℕ) : ∃ (X : Type) (_ : Fintype X) (c : X → Option (Fin n))
      (ρ : X → Y → ℝ≥0∞), Fintype.card X = M + 1 ∧ (∀ x, Measurable (ρ x)) ∧
        (∀ x, ∫⁻ y, ρ x y ∂π = 1) ∧ (∀ y, ∑ x, ρ x y = Fintype.card X) ∧
          (∀ x j y, c x = some j → ρ x y ≠ 0 → y ∈ C j) ∧
            #(univ.filter fun x ↦ c x = none) ≤ n + 1 ∧
              ∀ j, 1 ≤ M * π.real (C j) → ∃ x, c x = some j := by
  classical
  set p : Fin n → ℝ := fun j ↦ π.real (C j) with hp
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ measureReal_nonneg
  have hp1 : ∑ j, p j = 1 := by
    rw [← measureReal_iUnion_fintype hd hC, hu, probReal_univ]
  obtain ⟨k, r, t, hsum, hr2, ht0, hone, ht1, hk0, hk1⟩ := exists_label_numbers hp0 hp1 M
  have hcard : Fintype.card ((Σ j, Fin (k j)) ⊕ Fin r) = M + 1 := by
    simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using hsum
  set D : (Fin n → ℝ) → Y → ℝ≥0∞ := fun s y ↦ ∑ j, (C j).indicator (fun _ ↦ ENNReal.ofReal (s j)) y
    with hD
  have hDm : ∀ s, Measurable (D s) := fun s ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hC j)
  have hDi : ∀ s : Fin n → ℝ, (∀ j, 0 ≤ s j) → ∫⁻ y, D s y ∂π = ENNReal.ofReal (∑ j, s j * p j) :=
    fun s hs ↦ by
      rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hC j),
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hs j) (hp0 j)]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_indicator_const (hC j), ENNReal.ofReal_mul (hs j), hp, ofReal_measureReal]
  have hDv : ∀ s y j, y ∈ C j → D s y = ENNReal.ofReal (s j) := fun s y j hj ↦ by
    rw [hD]
    simp only
    rw [sum_eq_single j, Set.indicator_of_mem hj]
    · intro i _ hij
      exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.1 (hd hij) h hj) _
    · exact fun h ↦ absurd (mem_univ j) h
  set ρ' : (Σ j, Fin (k j)) ⊕ Fin r → Y → ℝ≥0∞ :=
    Sum.elim (fun x ↦ D (Pi.single x.1 (1 / p x.1))) fun _ ↦ D t with hρ'
  have hs0 : ∀ i j : Fin n, 0 ≤ (Pi.single i (1 / p i) : Fin n → ℝ) j := fun i j ↦ by
    by_cases h : j = i
    · subst h; simpa using hp0 j
    · simp [h]
  refine ⟨_, inferInstance, Sum.elim (fun x ↦ some x.1) fun _ ↦ none, ρ', hcard,
    fun x ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun x j y hx hy ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · rcases x with u | u <;> exact hDm _
  · rcases x with ⟨j, i⟩ | u
    · have h1 : 0 < p j := hk0 j i.pos
      refine (hDi _ (hs0 j)).trans ?_
      rw [sum_eq_single j (fun i _ hij ↦ by simp [hij]) fun h ↦ absurd (mem_univ j) h]
      simp [h1.ne']
    · refine (hDi _ ht0).trans ?_
      rw [ht1, ENNReal.ofReal_one]
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu.ge (Set.mem_univ y))
    rw [hcard, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [hρ', Sum.elim_inl, Sum.elim_inr, hDv _ y j hj, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) fun h ↦ absurd (mem_univ j) h,
      Pi.single_eq_same, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (by have := hp0 j; positivity) (mul_nonneg (Nat.cast_nonneg r) (ht0 j))]
    congr 1
    rw [hone j]
    push_cast
    rfl
  · rcases x with ⟨i, u⟩ | u
    · obtain rfl : i = j := by simpa using hx
      by_contra h1
      refine hy (sum_eq_zero fun l _ ↦ ?_)
      by_cases h2 : l = i
      · subst h2; exact Set.indicator_of_notMem h1 _
      · simp [h2]
    · simp at hx
  · refine le_trans (card_le_card (t := univ.map Function.Embedding.inr) fun x hx ↦ ?_)
      ((card_map _).trans (by simp)).le |>.trans hr2
    rcases x with x | x
    · simp at hx
    · simp
  · exact ⟨.inl ⟨j, ⟨0, hk1 j hj⟩⟩, rfl⟩

end LGT

end
