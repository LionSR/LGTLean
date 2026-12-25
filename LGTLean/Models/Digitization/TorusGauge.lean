/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.GridDisplacement
import LGTLean.Models.Digitization.ShiftAverage

/-!
# Gauge transformations of the torus and of its grid

The link `l` runs from the vertex `s l` to the vertex `t l`, and Gauss's law is imposed at the
vertices of a set `W`. A gauge transformation `g` moves the angle of `l` by `g (s l) - g (t l)`,
where `g` is replaced by zero outside `W` (`LGT.Digitization.coboundary`). The definition is the
same for `U(1)` and for `ℤ_N`; for `W = ∅` there is no constraint.

A gauge transformation of the torus moves the cell of a point by a gauge transformation of the grid
and at most one step in every direction (`LGT.Digitization.exists_cell_add_coboundary`).
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

open Orbifold

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] {N : ℕ} [NeZero N]
  (s t : L → V) (W : Set V)

open scoped Classical in
/-- The change of the links under a gauge transformation at the vertices of `W`. -/
def coboundary {A : Type*} [AddCommGroup A] : (V → A) →+ (L → A) where
  toFun g l := (if s l ∈ W then g (s l) else 0) - if t l ∈ W then g (t l) else 0
  map_zero' := by funext l; simp
  map_add' g h := by
    funext l
    simp only [Pi.add_apply]
    split_ifs <;> abel

/-- Invariance under the gauge transformations at the vertices of `W`: Gauss's law there. -/
def IsGaugeInvariant {A : Type*} [AddCommGroup A] (φ : (L → A) → ℝ) : Prop :=
  ∀ (g : V → A) (y : L → A), φ (y + coboundary s t W g) = φ y

variable {s t W}

theorem isGaugeInvariant_empty {A : Type*} [AddCommGroup A] (φ : (L → A) → ℝ) :
    IsGaugeInvariant s t ∅ φ := fun g y ↦ by
  have h : coboundary s t (∅ : Set V) g = 0 := by funext l; simp [coboundary]
  rw [h, add_zero]

theorem IsGaugeInvariant.combo {A ι : Type*} [AddCommGroup A] [Fintype ι] (c : ι → ℝ)
    {φ : ι → (L → A) → ℝ} (h : ∀ i, IsGaugeInvariant s t W (φ i)) :
    IsGaugeInvariant s t W (combo c φ) := fun g y ↦ by
  simp only [Orbifold.combo, h _ g y]

theorem gridPoint_add {K : Type*} (x x' : K → ZMod N) :
    gridPoint (x + x') = gridPoint x + gridPoint x' := funext fun _ ↦ map_add _ _ _

theorem gridPoint_coboundary (g : V → ZMod N) :
    gridPoint (coboundary s t W g) = coboundary s t W (gridPoint g) := by
  funext l
  simp only [gridPoint, coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub]
  split_ifs <;> simp

/-- Sampling preserves gauge invariance. -/
theorem IsGaugeInvariant.sample {φ : UnitAddTorus L → ℝ} (h : IsGaugeInvariant s t W φ) :
    IsGaugeInvariant s t W (sample N φ) := fun g x ↦ by
  change φ (gridPoint (x + coboundary s t W g)) = φ (gridPoint x)
  rw [gridPoint_add, gridPoint_coboundary, h]

theorem gridPoint_one (l : L) : gridPoint (1 : L → ZMod N) l = ((1 / N : ℝ) : UnitAddCircle) := by
  have := ZMod.toAddCircle_intCast (N := N) 1
  rwa [Int.cast_one, Int.cast_one] at this

/-- **The cell after a gauge transformation**, seen by invariant functions of the grid. -/
theorem exists_cell_add_coboundary (g : V → UnitAddCircle) (y : UnitAddTorus L) :
    ∃ a : L → Fin 3, ∀ f : (L → ZMod N) → ℝ, IsGaugeInvariant s t W f →
      f (cell N (y + coboundary s t W g)) =
        f (cell N y + ((fun l ↦ ((a l : ℕ) : ZMod N)) + -1)) := by
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  have h1N : (0 : ℝ) ≤ 1 / N := by positivity
  obtain ⟨τ, hτ, hg⟩ := exists_eq_gridPoint_add (N := N) g
  have hbox : coboundary s t W τ + gridPoint (1 : L → ZMod N) ∈ smallBox L (2 / N) := by
    intro l
    have hr : ∀ v, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / N ∧
        (if v ∈ W then τ v else 0) = (r : UnitAddCircle) := fun v ↦ by
      by_cases hv : v ∈ W
      · obtain ⟨r, h0, h1, h2⟩ := hτ v
        exact ⟨r, h0, h1, by rw [ite_eq_left hv, h2]⟩
      · exact ⟨0, le_rfl, h1N, by rw [ite_eq_right hv, AddCircle.coe_zero]⟩
    obtain ⟨r, h0, h1, h2⟩ := hr (s l)
    obtain ⟨r', h0', h1', h2'⟩ := hr (t l)
    refine ⟨r - r' + 1 / N, by linarith, ?_, ?_⟩
    · have : (2 : ℝ) / N = 1 / N + 1 / N := by ring
      linarith
    · rw [Pi.add_apply, gridPoint_one, AddCircle.coe_add, AddCircle.coe_sub, ← h2, ← h2']
      rfl
  obtain ⟨a, ha⟩ := exists_cell_add_eq (y + gridPoint (-1 : L → ZMod N)) hbox
  refine ⟨a, fun f hf ↦ ?_⟩
  have e0 : gridPoint (-1 : L → ZMod N) + gridPoint (1 : L → ZMod N) = 0 := by
    rw [← gridPoint_add, neg_add_cancel]; exact funext fun _ ↦ map_zero _
  have e : y + coboundary s t W g = y + gridPoint (-1 : L → ZMod N) +
      (coboundary s t W τ + gridPoint (1 : L → ZMod N)) +
        gridPoint (coboundary s t W (cell N g)) := by
    rw [gridPoint_coboundary]
    conv_lhs => rw [hg, map_add]
    calc _ = y + (coboundary s t W (gridPoint (cell N g)) + coboundary s t W τ) + 0 := by
          rw [add_zero]
      _ = _ := by rw [← e0]; abel
  rw [e, cell_add_gridPoint, hf, ha, cell_add_gridPoint]
  congr 1; abel

/-! ### The average over the gauge group -/

variable (s t W) in
theorem continuous_coboundary :
    Continuous (coboundary s t W : (V → UnitAddCircle) →+ UnitAddTorus L) := by
  classical
  refine continuous_pi fun l ↦ Continuous.sub ?_ ?_
  · by_cases h : s l ∈ W
    · simpa only [ite_eq_left h] using continuous_apply (s l)
    · simpa only [ite_eq_right h] using continuous_const
  · by_cases h : t l ∈ W
    · simpa only [ite_eq_left h] using continuous_apply (t l)
    · simpa only [ite_eq_right h] using continuous_const

variable (s t W) in
/-- The law of the change of the links under a uniform gauge transformation. -/
def gaugeLaw : Measure (UnitAddTorus L) :=
  (volume : Measure (V → UnitAddCircle)).map (coboundary s t W)

instance : IsProbabilityMeasure (gaugeLaw s t W) :=
  ⟨by rw [gaugeLaw, Measure.map_apply (continuous_coboundary s t W).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem integral_gaugeLaw {H : UnitAddTorus L → ℝ} (hH : Measurable H) (y : UnitAddTorus L) :
    ∫ σ, H (y + σ) ∂(gaugeLaw s t W) = ∫ g, H (y + coboundary s t W g) :=
  integral_map (continuous_coboundary s t W).measurable.aemeasurable
    (hH.comp (measurable_const_add y)).aestronglyMeasurable

/-- The average over the gauge group is gauge invariant. -/
theorem isGaugeInvariant_average {H : UnitAddTorus L → ℝ} (hH : Measurable H) :
    IsGaugeInvariant s t W fun y ↦ ∫ σ, H (y + σ) ∂(gaugeLaw s t W) := fun h y ↦ by
  simp only [integral_gaugeLaw hH]
  have := integral_add_left_eq_self (μ := (volume : Measure (V → UnitAddCircle)))
    (fun g ↦ H (y + coboundary s t W g)) h
  simpa only [map_add, add_assoc] using this

theorem ae_gaugeLaw {S : UnitAddTorus L → ℝ} (hSc : Continuous S) (hS : IsGaugeInvariant s t W S) :
    ∀ᵐ σ ∂(gaugeLaw s t W), ∀ y, S (y + σ) = S y := by
  have hc : IsClosed {σ : UnitAddTorus L | ∀ y, S (y + σ) = S y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y ↦
      isClosed_eq (hSc.comp (continuous_const.add continuous_id)) continuous_const
  exact (ae_map_iff (p := fun σ ↦ ∀ y, S (y + σ) = S y)
    (continuous_coboundary s t W).measurable.aemeasurable hc.measurableSet).2
      (Eventually.of_forall fun g y ↦ hS g y)

/-- An average over shifts of a `C¹` function is `C¹`. -/
theorem isC1_average (Q : Measure (UnitAddTorus L)) [IsProbabilityMeasure Q]
    {φ : UnitAddTorus L → ℝ} (hφ : IsC1 φ) :
    IsC1 (fun y ↦ ∫ σ, φ (y + σ) ∂Q) ∧
      ∀ l, pderiv l (fun y ↦ ∫ σ, φ (y + σ) ∂Q) = fun y ↦ ∫ σ, pderiv l φ (y + σ) ∂Q := by
  have hc : ∀ {G : UnitAddTorus L → ℝ}, Continuous G → Continuous fun y ↦ ∫ σ, G (y + σ) ∂Q :=
    fun {G} hG ↦ by
      obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace G).exists_bound_of_continuous hG
      exact continuous_of_dominated (F := fun y σ ↦ G (y + σ)) (bound := fun _ ↦ M)
        (fun y ↦ (hG.measurable.comp (measurable_const_add y)).aestronglyMeasurable)
        (fun y ↦ Eventually.of_forall fun σ ↦ hM _) (integrable_const _)
        (Eventually.of_forall fun σ ↦ hG.comp (continuous_id.add continuous_const))
  refine IsC1.of_hasDerivAt (hc hφ.continuous) (fun l y ↦ ?_) fun l ↦ hc (hφ.continuous_pderiv l)
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace (pderiv l φ)).exists_bound_of_continuous
    (hφ.continuous_pderiv l)
  obtain ⟨M', hM'⟩ := (HasCompactSupport.of_compactSpace φ).exists_bound_of_continuous
    hφ.continuous
  have hm : ∀ {G : UnitAddTorus L → ℝ}, Continuous G → ∀ z,
      AEStronglyMeasurable (fun σ ↦ G (z + σ)) Q := fun hG z ↦
    (hG.measurable.comp (measurable_const_add z)).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q) (𝕜 := ℝ) (x₀ := (0 : ℝ))
    (F := fun r σ ↦ φ (y + shift l r + σ)) (F' := fun r σ ↦ pderiv l φ (y + shift l r + σ))
    (bound := fun _ ↦ M) (s := univ) univ_mem
    (Eventually.of_forall fun r ↦ hm hφ.continuous _)
    (Integrable.of_bound (hm hφ.continuous _) M' (Eventually.of_forall fun σ ↦ hM' _))
    (hm (hφ.continuous_pderiv l) _)
    (Eventually.of_forall fun σ r _ ↦ hM _) (integrable_const _)
    (Eventually.of_forall fun σ r _ ↦ by
      have h1 := hφ.hasDerivAt' l (y + σ) r
      simpa only [add_right_comm y σ] using h1)).2
  simpa only [shift_zero, add_zero] using h

end LGT.Digitization
