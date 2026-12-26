/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.GroupRoots
import LGTLean.Models.TransferMatrix.HeatEstimates

/-!
# Elements that nearly commute with a noncentral element of `SU(N)`

Every element of `SU(N)` has roots of every order (`LGT.TransferMatrix.exists_root`). So a closed
subgroup of positive measure is the whole group, and the centralizer of a noncentral element has
measure zero (`LGT.TransferMatrix.measure_centralizer`). By compactness the measure of the elements
`u` with `‖x u x⁻¹ u⁻¹ - 1‖ ≤ r` tends to zero with `r`, uniformly for `x` in a compact set without
central elements (`LGT.TransferMatrix.exists_nearly_commuting_le`).

This is the entropy that favours the central elements as values of the Polyakov loop.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Roots in `SU(N)`.** -/
theorem exists_root (U : specialUnitaryGroup n ℂ) {m : ℕ} (hm : 0 < m) :
    ∃ W : specialUnitaryGroup n ℂ, W ^ m = U := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨hUU, hdet⟩ := mem_specialUnitaryGroup_iff.1 U.property
  obtain ⟨V, θ₀, hV, hV', hUV⟩ := RepFunctions.exists_eq_conj_diagonal_exp hUU
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the sum of the angles is a multiple of `2 π`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ i, θ₀ i = k * (2 * Real.pi) := by
    have h1 : Complex.exp ((∑ i, θ₀ i : ℝ) * Complex.I) = 1 := by
      have h2 := hdet
      rw [hUV, RepFunctions.det_conj_diagonal hV', ← Complex.exp_sum, ← Finset.sum_mul] at h2
      simpa only [Complex.ofReal_sum] using h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨k, ?_⟩
    have h3 : ((∑ i, θ₀ i : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]; push_cast; ring
    exact_mod_cast h3
  let θ : n → ℝ := fun i ↦ θ₀ i - if i = i₀ then k * (2 * Real.pi) else 0
  have hsum : ∑ i, θ i = 0 := by
    simp only [θ, Finset.sum_sub_distrib, hk]
    simp
  have hθ : ∀ i, Complex.exp (θ i * Complex.I) = Complex.exp (θ₀ i * Complex.I) := fun i ↦ by
    simp only [θ]
    split_ifs
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-k, ?_⟩
      push_cast
      ring
    · rw [sub_zero]
  let W : ℝ → Matrix n n ℂ := fun r ↦ V * diagonal (fun i ↦ Complex.exp ((r * θ i : ℝ) *
    Complex.I)) * Vᴴ
  have hW1 : W 1 = U := by
    simp only [W, one_mul, hθ]; exact hUV.symm
  have hmem : W (1 / m) ∈ specialUnitaryGroup n ℂ := mem_specialUnitaryGroup_iff.2
    ⟨RepFunctions.mem_unitaryGroup_conj_diagonal hV' hV _, by
      rw [RepFunctions.det_conj_diagonal hV', ← Complex.exp_sum, ← Finset.sum_mul,
        ← Complex.ofReal_sum, ← Finset.mul_sum, hsum]
      simp⟩
  have hpow : ∀ j : ℕ, W (1 / m) ^ j = W (j / m) := fun j ↦ by
    induction j with
    | zero => simp [W, hV']
    | succ j ih =>
      rw [pow_succ, ih]
      simp only [W]
      rw [Matrix.mul_assoc, Matrix.mul_assoc V _ Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc V, diagonal_mul_diagonal]
      congr 3
      funext i
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
  refine ⟨⟨W (1 / m), hmem⟩, Subtype.ext ?_⟩
  rw [SubmonoidClass.coe_pow, hpow, div_self hm0.ne', hW1]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- **The centralizer of a noncentral element has measure zero.** -/
theorem measure_centralizer {x : specialUnitaryGroup n ℂ}
    (hx : x ∉ Subgroup.center (specialUnitaryGroup n ℂ)) :
    ν (Subgroup.centralizer {x} : Subgroup (specialUnitaryGroup n ℂ)) = 0 := by
  by_contra h0
  set C := Subgroup.centralizer ({x} : Set (specialUnitaryGroup n ℂ)) with hC
  have hmem : ∀ u, u ∈ C ↔ x * u = u * x := fun u ↦ by
    rw [hC, Subgroup.mem_centralizer_iff]
    simp
  have hCc : IsClosed (C : Set (specialUnitaryGroup n ℂ)) := by
    have h1 : (C : Set (specialUnitaryGroup n ℂ)) = {u | x * u = u * x} := by
      ext u
      exact hmem u
    rw [h1]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt h0 (b := 1) ENNReal.one_ne_top
  refine hx (Subgroup.mem_center_iff.2 fun U ↦ ?_)
  obtain ⟨V, hV⟩ := exists_root U (Nat.factorial_pos K)
  have h1 : ∃ i ∈ Finset.range K, ∃ j ∈ Finset.range K, ∃ _ : i ≠ j,
      ((fun u ↦ V ^ i * u) ⁻¹' (C : Set (specialUnitaryGroup n ℂ)) ∩
        (fun u ↦ V ^ j * u) ⁻¹' (C : Set (specialUnitaryGroup n ℂ))).Nonempty := by
    refine exists_nonempty_inter_of_measure_univ_lt_sum_measure ν
      (fun i _ ↦ ((hCc.preimage
        (continuous_const.mul continuous_id)).measurableSet.nullMeasurableSet)) ?_
    rw [measure_univ, Finset.sum_congr rfl fun i _ ↦ measure_preimage_mul ν (V ^ i) _,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hK
  have h2 : ∃ d, 0 < d ∧ d ≤ K ∧ V ^ d ∈ C := by
    obtain ⟨i, hi, j, hj, hij, u, hui, huj⟩ := h1
    have hui : V ^ i * u ∈ C := hui
    have huj : V ^ j * u ∈ C := huj
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have key : ∀ {i j : ℕ}, i < j → V ^ i * u ∈ C → V ^ j * u ∈ C → V ^ (j - i) ∈ C :=
      fun {i j} h h1 h2 ↦ by
        have h3 := C.mul_mem h2 (C.inv_mem h1)
        have h4 : V ^ j * u * (V ^ i * u)⁻¹ = V ^ (j - i) := by
          rw [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← pow_sub V h.le]
        rwa [h4] at h3
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, by omega, key h hui huj⟩
    · exact ⟨i - j, by omega, by omega, key h huj hui⟩
  obtain ⟨d, hd0, hdK, hd⟩ := h2
  obtain ⟨e, he⟩ := Nat.dvd_factorial hd0 hdK
  have h3 : U ∈ C := by
    rw [← hV, he, pow_mul]
    exact C.pow_mem hd e
  exact ((hmem U).1 h3).symm

/-- **Few elements nearly commute with a noncentral element**, uniformly on compact sets. -/
theorem exists_nearly_commuting_le {B : Set (specialUnitaryGroup n ℂ)} (hB : IsCompact B)
    (hBc : ∀ x ∈ B, x ∉ Subgroup.center (specialUnitaryGroup n ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, ν.real {u | dist1 (x * u * x⁻¹ * u⁻¹) ≤ r} ≤ η := by
  have hcont : ∀ x : specialUnitaryGroup n ℂ,
      Continuous fun u ↦ dist1 (x * u * x⁻¹ * u⁻¹) := fun x ↦ continuous_dist1.comp
    (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv)
  -- one element
  have h1 : ∀ x ∈ B, ∃ r : ℝ, 0 < r ∧ ν.real {u | dist1 (x * u * x⁻¹ * u⁻¹) ≤ r} ≤ η :=
    fun x hx ↦ by
      set A : ℕ → Set (specialUnitaryGroup n ℂ) := fun k ↦
        {u | dist1 (x * u * x⁻¹ * u⁻¹) ≤ 1 / ((k : ℝ) + 1)} with hA
      have hAm : ∀ k, NullMeasurableSet (A k) ν := fun k ↦
        (isClosed_le (hcont x) continuous_const).measurableSet.nullMeasurableSet
      have hanti : Antitone A := fun k l hkl u hu ↦ by
        have hu : dist1 (x * u * x⁻¹ * u⁻¹) ≤ 1 / ((l : ℝ) + 1) := hu
        have hkl' : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
        exact hu.trans (by gcongr)
      have hinter : ⋂ k, A k = (Subgroup.centralizer {x} : Subgroup (specialUnitaryGroup n ℂ)) := by
        ext u
        rw [mem_iInter, SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        constructor
        · intro h y hy
          rw [mem_singleton_iff.1 hy]
          have h2 : dist1 (x * u * x⁻¹ * u⁻¹) ≤ 0 :=
            ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h
          have h3 : x * u * x⁻¹ * u⁻¹ = 1 := by
            have h4 : ((x * u * x⁻¹ * u⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 = 0 :=
              norm_eq_zero.1 (le_antisymm h2 (dist1_nonneg _))
            exact Subtype.ext (sub_eq_zero.1 h4)
          have h5 := mul_inv_eq_one.1 h3
          exact mul_inv_eq_iff_eq_mul.1 h5
        · intro h k
          have h2 : x * u * x⁻¹ * u⁻¹ = 1 := by
            rw [h x rfl]
            group
          change dist1 (x * u * x⁻¹ * u⁻¹) ≤ _
          rw [h2, dist1]
          have h3 : ((1 : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 = 0 := sub_self _
          rw [h3, norm_zero]
          positivity
      have hlim := tendsto_measure_iInter_atTop (μ := ν) hAm hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_centralizer ν (hBc x hx)] at hlim
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      rw [ENNReal.toReal_zero] at h2
      obtain ⟨k, hk⟩ := ((tendsto_order.1 h2).2 η hη).exists
      exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩
  choose! r hr0 hr using h1
  -- a neighbourhood
  have h2 : ∀ x ∈ B, {y : specialUnitaryGroup n ℂ | dist1 (x * y⁻¹) < r x / 4} ∈ 𝓝 x :=
    fun x hx ↦ by
      refine (isOpen_lt (continuous_dist1.comp (continuous_const.mul continuous_inv))
        continuous_const).mem_nhds ?_
      change dist1 (x * x⁻¹) < r x / 4
      have h3 : dist1 (x * x⁻¹) = 0 := by
        rw [mul_inv_cancel, dist1]
        exact norm_eq_zero.2 (sub_self _)
      rw [h3]
      exact div_pos (hr0 x hx) four_pos
  obtain ⟨t, htB, htc⟩ := hB.elim_nhds_subcover _ h2
  rcases t.eq_empty_or_nonempty with rfl | htn
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have := htc hx
    simp at this
  refine ⟨t.inf' htn fun x ↦ r x / 2, ?_, fun y hy ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]
    exact fun x hx ↦ half_pos (hr0 x (htB x hx))
  · obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.1 (htc hy)
    have hxy : dist1 (x * y⁻¹) < r x / 4 := hxy
    refine (measureReal_mono fun u hu ↦ ?_).trans (hr x (htB x hxt))
    have hu : dist1 (y * u * y⁻¹ * u⁻¹) ≤ t.inf' htn fun x ↦ r x / 2 := hu
    have hu' : dist1 (y * u * y⁻¹ * u⁻¹) ≤ r x / 2 := hu.trans (Finset.inf'_le _ hxt)
    change dist1 (x * u * x⁻¹ * u⁻¹) ≤ r x
    have e : x * u * x⁻¹ * u⁻¹ =
        x * y⁻¹ * (y * u * y⁻¹ * u⁻¹ * (u * (x * y⁻¹)⁻¹ * u⁻¹)) := by group
    rw [e]
    refine (dist1_mul_le _ _).trans ?_
    have h3 := dist1_mul_le (y * u * y⁻¹ * u⁻¹) (u * (x * y⁻¹)⁻¹ * u⁻¹)
    rw [dist1_conj, dist1_inv] at h3
    linarith

end LGT.TransferMatrix
