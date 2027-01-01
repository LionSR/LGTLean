/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.LevelLimit
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The group `ℤ_N^L` in the torus `U(1)^L`

The torus is `UnitAddTorus L`, functions of angles in units of `2 π`. The grid point of
`x : L → ZMod N` is `x / N` (`LGT.Digitization.gridPoint`), and `LGT.Digitization.cell` sends a
point of the torus to the lower corner of its cell. The integral over the torus of a function of the
cell is the mean over the grid (`LGT.Digitization.integral_cell`), and the mean over the grid of a
continuous function converges to its integral (`LGT.Digitization.eventually_abs_gridMean_sub_le`).
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

variable {L : Type*} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]

/-- The point `x / N` of the torus. -/
def gridPoint (x : L → ZMod N) : UnitAddTorus L := fun l ↦ ZMod.toAddCircle (x l)

/-- The integer lower corners of the cell of a point. -/
def cellInt (N : ℕ) (y : UnitAddTorus L) (l : L) : ℤ :=
  ⌊(N : ℝ) * (AddCircle.equivIco 1 0 (y l) : ℝ)⌋

/-- The lower corner of the cell of a point. -/
def cell (N : ℕ) (y : UnitAddTorus L) (l : L) : ZMod N := (cellInt N y l : ZMod N)

theorem measurable_cellInt (N : ℕ) : Measurable (cellInt (L := L) N) := by
  refine Measurable.of_eval fun l ↦ Int.measurable_floor.comp (measurable_const.mul ?_)
  exact measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply l))

theorem measurable_comp_cell (f : (L → ZMod N) → ℝ) : Measurable fun y ↦ f (cell N y) :=
  (measurable_of_countable fun z : L → ℤ ↦ f fun l ↦ (z l : ZMod N)).comp (measurable_cellInt N)

theorem cell_eq_floor {y : UnitAddTorus L} {l : L} {r : ℝ} (h : y l = (r : UnitAddCircle)) :
    cell N y l = (⌊(N : ℝ) * r⌋ : ℤ) := by
  have h1 : (AddCircle.equivIco 1 0 (r : UnitAddCircle) : ℝ) = Int.fract r := by
    rw [AddCircle.coe_equivIco_mk_apply]; simp
  rw [cell, cellInt, h, h1]
  have h2 : (N : ℝ) * r = N * Int.fract r + ((N * ⌊r⌋ : ℤ) : ℝ) := by
    push_cast
    linear_combination -(N : ℝ) * Int.fract_add_floor r
  rw [h2, Int.floor_add_intCast]
  push_cast
  simp

theorem cell_add_gridPoint (y : UnitAddTorus L) (x : L → ZMod N) :
    cell N (y + gridPoint x) = cell N y + x := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  funext l
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y l)
  have hr' : y l = (r : UnitAddCircle) := hr.symm
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (x l)
  have h1 : (y + gridPoint x) l = ((r + j / N : ℝ) : UnitAddCircle) := by
    rw [Pi.add_apply, gridPoint, ← hj, ZMod.toAddCircle_intCast, hr', AddCircle.coe_add]
  rw [cell_eq_floor h1, Pi.add_apply, cell_eq_floor hr', ← hj]
  have h2 : (N : ℝ) * (r + j / N) = N * r + j := by field_simp
  rw [h2, Int.floor_add_intCast]
  push_cast; ring

/-- The elements of the torus with coordinates in `[0, δ]`. -/
def smallBox (L : Type*) (δ : ℝ) : Set (UnitAddTorus L) :=
  {σ | ∀ l, ∃ r : ℝ, 0 ≤ r ∧ r ≤ δ ∧ σ l = (r : UnitAddCircle)}

/-- A shift by at most two steps moves the cell by at most two steps in every direction. -/
theorem exists_cell_add_eq (y : UnitAddTorus L) {σ : UnitAddTorus L}
    (hσ : σ ∈ smallBox L (2 / N)) :
    ∃ a : L → Fin 3, cell N (y + σ) = cell N y + fun l ↦ ((a l : ℕ) : ZMod N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  have h : ∀ l, ∃ a : Fin 3, cell N (y + σ) l = cell N y l + ((a : ℕ) : ZMod N) := by
    intro l
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y l)
    have hr' : y l = (r : UnitAddCircle) := hr.symm
    obtain ⟨s, hs0, hs1, hs⟩ := hσ l
    have h1 : (y + σ) l = ((r + s : ℝ) : UnitAddCircle) := by
      rw [Pi.add_apply, hs, hr', AddCircle.coe_add]
    have hs2 : (N : ℝ) * s ≤ 2 := by
      calc (N : ℝ) * s ≤ N * (2 / N) := by gcongr
        _ = 2 := by field_simp
    have hs3 : 0 ≤ (N : ℝ) * s := by positivity
    set d := ⌊(N : ℝ) * (r + s)⌋ - ⌊(N : ℝ) * r⌋ with hd
    have hd0 : 0 ≤ d := sub_nonneg.2 (Int.floor_le_floor (by linarith))
    have hd2 : d < 3 := by
      have e1 := Int.floor_le ((N : ℝ) * (r + s))
      have e2 := Int.lt_floor_add_one ((N : ℝ) * r)
      have : (d : ℝ) < 3 := by rw [hd]; push_cast; linarith
      exact_mod_cast this
    refine ⟨⟨d.toNat, by omega⟩, ?_⟩
    rw [cell_eq_floor h1, cell_eq_floor hr']
    have h3 : ((d.toNat : ℕ) : ZMod N) = ((d : ℤ) : ZMod N) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hd0]
    simp only
    rw [h3, hd]; push_cast; ring
  choose a ha using h
  exact ⟨a, funext ha⟩

/-- A point differs from the lower corner of its cell by an element of `[0, 1 / N]`. -/
theorem exists_eq_gridPoint_add (y : UnitAddTorus L) :
    ∃ σ ∈ smallBox L (1 / N), y = gridPoint (cell N y) + σ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  refine ⟨y - gridPoint (cell N y), fun l ↦ ?_, by abel⟩
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y l)
  have hr' : y l = (r : UnitAddCircle) := hr.symm
  refine ⟨r - ⌊(N : ℝ) * r⌋ / N, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hN, mul_comm]; exact Int.floor_le _
  · have := (Int.lt_floor_add_one ((N : ℝ) * r)).le
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]; linarith
  · rw [Pi.sub_apply, gridPoint, cell_eq_floor hr', ZMod.toAddCircle_intCast, hr',
      AddCircle.coe_sub]

/-! ### Means -/

/-- The mean over the grid. -/
def gridMean (f : (L → ZMod N) → ℝ) : ℝ := (Fintype.card (L → ZMod N) : ℝ)⁻¹ * ∑ x, f x

theorem card_pos : (0 : ℝ) < Fintype.card (L → ZMod N) := by
  exact_mod_cast Fintype.card_pos

theorem gridMean_nonneg {f : (L → ZMod N) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ gridMean f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ ↦ hf x)

theorem gridMean_mono {f g : (L → ZMod N) → ℝ} (h : ∀ x, f x ≤ g x) : gridMean f ≤ gridMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ h x) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem gridMean_add (f g : (L → ZMod N) → ℝ) :
    gridMean (fun x ↦ f x + g x) = gridMean f + gridMean g := by
  rw [gridMean, gridMean, gridMean, Finset.sum_add_distrib, mul_add]

theorem gridMean_const_mul (c : ℝ) (f : (L → ZMod N) → ℝ) :
    gridMean (fun x ↦ c * f x) = c * gridMean f := by
  rw [gridMean, gridMean, ← Finset.mul_sum]; ring

theorem gridMean_sum {ι : Type*} (s : Finset ι) (f : ι → (L → ZMod N) → ℝ) :
    gridMean (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, gridMean (f i) := by
  simp only [gridMean]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem gridMean_const (c : ℝ) : gridMean (fun _ : L → ZMod N ↦ c) = c := by
  rw [gridMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (card_pos (L := L) (N := N)).ne', one_mul]

theorem gridMean_add_right (f : (L → ZMod N) → ℝ) (a : L → ZMod N) :
    gridMean (fun x ↦ f (x + a)) = gridMean f := by
  rw [gridMean, gridMean]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl

theorem abs_gridMean_le {f : (L → ZMod N) → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    |gridMean f| ≤ c := by
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← gridMean_const (L := L) (N := N) (-c)]
    exact gridMean_mono fun x ↦ (abs_le.1 (h x)).1
  · rw [← gridMean_const (L := L) (N := N) c]
    exact gridMean_mono fun x ↦ (abs_le.1 (h x)).2

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [UnitAddCircle.measure_univ]⟩

theorem integrable_comp_cell (f : (L → ZMod N) → ℝ) :
    Integrable (fun y : UnitAddTorus L ↦ f (cell N y)) := by
  refine Integrable.of_bound (measurable_comp_cell f).aestronglyMeasurable (∑ x, ‖f x‖)
    (Eventually.of_forall fun y ↦ ?_)
  exact Finset.single_le_sum (f := fun x ↦ ‖f x‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)

/-- **The integral of a function of the cell** is the mean over the grid. -/
theorem integral_cell (f : (L → ZMod N) → ℝ) :
    ∫ y : UnitAddTorus L, f (cell N y) = gridMean f := by
  have h1 : ∀ x : L → ZMod N, ∫ y : UnitAddTorus L, f (cell N y + x) =
      ∫ y : UnitAddTorus L, f (cell N y) := fun x ↦ by
    have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus L)))
      (fun y ↦ f (cell N y)) (gridPoint x)
    simpa only [cell_add_gridPoint] using h
  have h2 : ∫ y : UnitAddTorus L, gridMean (fun x ↦ f (cell N y + x)) =
      ∫ y : UnitAddTorus L, f (cell N y) := by
    simp only [gridMean]
    rw [integral_const_mul, integral_finsetSum _ fun x _ ↦
      integrable_comp_cell fun z ↦ f (z + x)]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (card_pos (L := L) (N := N)).ne', one_mul]
  have h3 : ∀ y : UnitAddTorus L, gridMean (fun x ↦ f (cell N y + x)) = gridMean f := fun y ↦ by
    simp only [add_comm (cell N y)]
    exact gridMean_add_right f _
  rw [← h2]
  simp only [h3]
  simp

/-- Uniform continuity on the torus, in terms of small shifts. -/
theorem exists_uniform_shift {G : UnitAddTorus L → ℝ} (hG : Continuous G) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, η ≤ δ → ∀ y, ∀ σ ∈ smallBox L η, |G (y + σ) - G y| ≤ ω := by
  have hu := CompactSpace.uniformContinuous_of_continuous hG
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu ω hω
  refine ⟨δ / 2, half_pos hδ, fun η hη y σ hσ ↦ ?_⟩
  rw [← Real.dist_eq]
  refine (h ?_).le
  rw [dist_eq_norm, add_sub_cancel_left]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun l ↦ ?_)
    (half_lt_self hδ)
  obtain ⟨r, h0, h1, h2⟩ := hσ l
  rw [h2]
  rw [UnitAddCircle.norm_eq]
  refine (round_le r 0).trans ?_
  rw [Int.cast_zero, sub_zero, abs_of_nonneg h0]
  exact h1.trans hη

/-- **Riemann sums.** The means over the grid of functions close to a continuous function converge
to its integral. -/
theorem eventually_abs_gridMean_sub_le {G : UnitAddTorus L → ℝ} (hG : Continuous G) {ω : ℝ}
    (hω : 0 < ω) : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      |gridMean (fun x : L → ZMod N ↦ G (gridPoint x)) - ∫ y, G y| ≤ ω := by
  obtain ⟨δ, hδ, h⟩ := exists_uniform_shift hG hω
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)]
    with N hN _
  have hGi : Integrable G :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_cell, ← integral_sub (integrable_comp_cell fun x ↦ G (gridPoint x)) hGi,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ω) (Eventually.of_forall fun y ↦ ?_)).trans
    (by simp)
  obtain ⟨σ, hσ, hy⟩ := exists_eq_gridPoint_add (N := N) y
  have h1 := h _ hN.le (gridPoint (cell N y)) σ hσ
  rw [← hy, abs_sub_comm] at h1
  exact h1

end LGT.Digitization
