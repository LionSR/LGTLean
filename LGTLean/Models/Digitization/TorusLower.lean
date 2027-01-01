/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusInterpolation
import LGTLean.Models.Digitization.TorusGauge

/-!
# Interpolation of functions on the grid without a gain of energy

A gauge-invariant function `f` on the grid `(ℤ_N)^L` is interpolated by a gauge-invariant `C¹`
function `J f` on the torus, linearly in `f`. The energy of `J f` is at most that of `f` up to the
oscillation of the potential on the scale `2 / N`, and `J f` differs from the step function of `f`
by at most `O(1 / N)` times the square root of the electric energy
(`LGT.Digitization.exists_gaugeInterpolation`).

`J f` is the average of the step function of `f` over small shifts (`exists_interpolation`) and
over the gauge group. Both are averages over laws of shifts, so Jensen's inequality and the
invariance of the volume bound each part of the energy.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

open Orbifold

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] {N : ℕ} [NeZero N]
  {s t : L → V} {W : Set V}

/-- The sum over `a` of the squares of `f (x + b a) - f x`. -/
def spread (b : (L → Fin 3) → L → ZMod N) (f : (L → ZMod N) → ℝ) (x : L → ZMod N) : ℝ :=
  ∑ a, (f (x + b a) - f x) ^ 2

theorem sq_le_spread (b : (L → Fin 3) → L → ZMod N) (f : (L → ZMod N) → ℝ) (x : L → ZMod N)
    (a : L → Fin 3) : (f (x + b a) - f x) ^ 2 ≤ spread b f x :=
  Finset.single_le_sum (f := fun a ↦ (f (x + b a) - f x) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ a)

theorem gridMean_spread_le (b : (L → Fin 3) → L → ZMod N) (f : (L → ZMod N) → ℝ) {c : ℝ}
    (h : ∀ a, displacement f (b a) ≤ c) :
    gridMean (spread b f) ≤ Fintype.card (L → Fin 3) * c := by
  have h1 : gridMean (spread b f) = ∑ a, displacement f (b a) :=
    gridMean_sum Finset.univ fun a x ↦ (f (x + b a) - f x) ^ 2
  rw [h1, ← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ h a

/-- The constant of the interpolation error. -/
def interpolationConst (L : Type*) [Fintype L] [DecidableEq L] : ℝ :=
  10 * Fintype.card (L → Fin 3) * displacementConst L

theorem interpolationConst_nonneg : 0 ≤ interpolationConst L := by
  have := (displacementConst_pos (L := L)).le
  unfold interpolationConst; positivity

/-- A function whose square is at most a function of the cell. -/
theorem integral_sq_le_of_cell {E : UnitAddTorus L → ℝ} (hE : Measurable E)
    {D : (L → ZMod N) → ℝ} (h : ∀ y, E y ^ 2 ≤ D (cell N y)) :
    ∫ y, E y ^ 2 ≤ gridMean D := by
  rw [← integral_cell]
  have hi := integrable_comp_cell (N := N) D
  refine integral_mono (hi.mono' (hE.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)) hi h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h y

/-- The square of an average is bounded by a bound on the squares. -/
theorem sq_average_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {g : Ω → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ᵐ x ∂Q, g x ^ 2 ≤ d) :
    (∫ x, g x ∂Q) ^ 2 ≤ d := by
  have h1 : ‖∫ x, g x ∂Q‖ ≤ √d := by
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := g) (C := √d) (by
      filter_upwards [h] with x hx
      exact Real.abs_le_sqrt hx)
    simpa using this
  rw [← sq_abs]
  calc _ ≤ √d ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = d := Real.sq_sqrt hd

/-- **Interpolation error.** The average over small shifts and over the gauge group differs from
the step function by at most `O(1 / N)` times the square root of the electric energy. -/
theorem integral_sq_interpolation_sub_le {P : Measure (UnitAddTorus L)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ σ ∂P, σ ∈ smallBox L (2 / N)) {f : (L → ZMod N) → ℝ}
    (hf : IsGaugeInvariant s t W f) {φ : UnitAddTorus L → ℝ} (hφc : Measurable φ)
    (hφ : ∀ y, φ y = ∫ σ, f (cell N (y + σ)) ∂P) :
    ∫ y, ((∫ τ, φ (y + τ) ∂(gaugeLaw s t W)) - f (cell N y)) ^ 2 ≤
      interpolationConst L * (((N : ℝ) ^ 2)⁻¹ * hopEnergy f) := by
  set Q := gaugeLaw s t W with hQ
  let F : UnitAddTorus L → ℝ := fun y ↦ f (cell N y)
  let C : ℝ := ∑ x, ‖f x‖
  have hF : Measurable F := measurable_comp_cell f
  have hFC : ∀ y, |F y| ≤ C := abs_comp_cell_le f
  have hφC : ∀ y, |φ y| ≤ C := fun y ↦ by
    rw [hφ]
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun σ ↦ f (cell N (y + σ)))
      (Eventually.of_forall fun σ ↦ hFC (y + σ))
    simpa using this
  let b₁ : (L → Fin 3) → L → ZMod N := fun a l ↦ ((a l : ℕ) : ZMod N)
  let b₂ : (L → Fin 3) → L → ZMod N := fun a ↦ (fun l ↦ ((a l : ℕ) : ZMod N)) + -1
  let E : UnitAddTorus L → ℝ := fun y ↦ φ y - F y
  have hE : Measurable E := hφc.sub hF
  have hEC : ∀ y, |E y| ≤ 2 * C := fun y ↦ by
    have := (abs_sub (φ y) (F y)).trans (add_le_add (hφC y) (hFC y)); linarith
  have hD0 : ∀ b : (L → Fin 3) → L → ZMod N, ∀ x, 0 ≤ spread b f x := fun b x ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hint : ∀ (Q' : Measure (UnitAddTorus L)) [IsProbabilityMeasure Q']
      {H : UnitAddTorus L → ℝ}, Measurable H → ∀ C', (∀ y, |H y| ≤ C') → ∀ y,
        Integrable (fun σ ↦ H (y + σ)) Q' := fun Q' _ H hH C' hC' y ↦
    Integrable.of_bound (hH.comp (measurable_const_add y)).aestronglyMeasurable C'
      (Eventually.of_forall fun σ ↦ hC' _)
  -- the average over small shifts
  have h1 : ∀ y, E y ^ 2 ≤ spread b₁ f (cell N y) := fun y ↦ by
    have e : E y = ∫ σ, (F (y + σ) - F y) ∂P := by
      rw [integral_sub (hint P hF C hFC y) (integrable_const _), integral_const, probReal_univ,
        one_smul]
      exact congrArg (· - F y) (hφ y)
    rw [e]
    refine sq_average_le P (hD0 _ _) ?_
    filter_upwards [hP] with σ hσ
    obtain ⟨a, ha⟩ := exists_cell_add_eq y hσ
    change (f (cell N (y + σ)) - f (cell N y)) ^ 2 ≤ _
    rw [ha]
    exact sq_le_spread b₁ f _ a
  -- the average over the gauge group
  have h2 : ∀ y, (∫ τ, (F (y + τ) - F y) ∂Q) ^ 2 ≤ spread b₂ f (cell N y) := fun y ↦ by
    have e : ∫ τ, (F (y + τ) - F y) ∂Q = ∫ g, (F (y + coboundary s t W g) - F y) := by
      have := integral_gaugeLaw (s := s) (t := t) (W := W)
        (H := fun z ↦ F z - F y) (hF.sub_const _) y
      exact this
    rw [e]
    refine sq_average_le volume (hD0 _ _)
      (Eventually.of_forall fun g ↦ ?_)
    obtain ⟨a, ha⟩ := exists_cell_add_coboundary (N := N) (s := s) (t := t) (W := W) g y
    change (f (cell N (y + coboundary s t W g)) - f (cell N y)) ^ 2 ≤ _
    rw [ha f hf]
    exact sq_le_spread b₂ f _ a
  have h3 : ∀ y, ((∫ τ, φ (y + τ) ∂Q) - F y) ^ 2 ≤
      2 * (∫ τ, E (y + τ) ∂Q) ^ 2 + 2 * spread b₂ f (cell N y) := fun y ↦ by
    have e : (∫ τ, φ (y + τ) ∂Q) - F y = (∫ τ, E (y + τ) ∂Q) + ∫ τ, (F (y + τ) - F y) ∂Q := by
      have e1 : ∫ τ, E (y + τ) ∂Q = (∫ τ, φ (y + τ) ∂Q) - ∫ τ, F (y + τ) ∂Q :=
        integral_sub (hint Q hφc C hφC y) (hint Q hF C hFC y)
      rw [e1, integral_sub (hint Q hF C hFC y) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      ring
    rw [e]
    nlinarith [h2 y, sq_nonneg ((∫ τ, E (y + τ) ∂Q) - ∫ τ, (F (y + τ) - F y) ∂Q)]
  have hAm : ∀ {H : UnitAddTorus L → ℝ}, Measurable H →
      Measurable fun y ↦ ∫ τ, H (y + τ) ∂Q := fun hH ↦
    ((hH.comp measurable_add).stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have hAb : ∀ {H : UnitAddTorus L → ℝ} {C' : ℝ}, (∀ y, |H y| ≤ C') →
      ∀ y, |∫ τ, H (y + τ) ∂Q| ≤ C' := fun {H C'} hC y ↦ by
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun σ ↦ H (y + σ))
      (Eventually.of_forall fun σ ↦ hC _)
    simpa using this
  have hsq : ∀ {H : UnitAddTorus L → ℝ} {C' : ℝ}, Measurable H → (∀ y, |H y| ≤ C') →
      Integrable fun y ↦ H y ^ 2 := fun {H C'} hH hC ↦
    Integrable.of_bound (hH.pow_const 2).aestronglyMeasurable (C' ^ 2)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2)
  have hi1 : Integrable fun y ↦ (∫ τ, E (y + τ) ∂Q) ^ 2 := hsq (hAm hE) (hAb hEC)
  have hi2 : Integrable fun y ↦ spread b₂ f (cell N y) := integrable_comp_cell _
  have h4 : ∫ y, (∫ τ, E (y + τ) ∂Q) ^ 2 ≤ gridMean (spread b₁ f) :=
    (integral_sq_average_le Q hE hEC).trans (integral_sq_le_of_cell hE h1)
  have h5 := gridMean_spread_le b₁ f (displacement_le f)
  have h6 := gridMean_spread_le b₂ f (displacement_sub_one_le f)
  calc _ ≤ ∫ y, (2 * (∫ τ, E (y + τ) ∂Q) ^ 2 + 2 * spread b₂ f (cell N y)) := by
        refine integral_mono (hsq ((hAm hφc).sub hF) (C' := 2 * C) fun y ↦ ?_)
          ((hi1.const_mul 2).add (hi2.const_mul 2)) h3
        have := (abs_sub (∫ τ, φ (y + τ) ∂Q) (F y)).trans (add_le_add (hAb hφC y) (hFC y))
        linarith
    _ = 2 * (∫ y, (∫ τ, E (y + τ) ∂Q) ^ 2) + 2 * gridMean (spread b₂ f) := by
        rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
          integral_const_mul, integral_cell]
    _ ≤ _ := by
        rw [interpolationConst]
        linarith

/-- The average of the step function of `f` over the law `P` of shifts. -/
def smallAverage (P : Measure (UnitAddTorus L)) (f : (L → ZMod N) → ℝ) (y : UnitAddTorus L) : ℝ :=
  ∫ σ, f (cell N (y + σ)) ∂P

theorem integrable_cell_add (P : Measure (UnitAddTorus L)) [IsProbabilityMeasure P]
    (f : (L → ZMod N) → ℝ) (y : UnitAddTorus L) : Integrable (fun σ ↦ f (cell N (y + σ))) P :=
  Integrable.of_bound ((measurable_comp_cell f).comp
    (measurable_const_add y)).aestronglyMeasurable _
      (Eventually.of_forall fun _ ↦ abs_comp_cell_le f _)

/-- **The interpolation** as a linear map: the average of the step function over the law `P` of
small shifts and over the gauge group. -/
def interpolate (s t : L → V) (W : Set V) (P : Measure (UnitAddTorus L)) [IsProbabilityMeasure P]
    (hP : ∀ f : (L → ZMod N) → ℝ, Continuous (smallAverage P f)) :
    ((L → ZMod N) → ℝ) →ₗ[ℝ] (UnitAddTorus L → ℝ) where
  toFun f y := ∫ τ, smallAverage P f (y + τ) ∂(gaugeLaw s t W)
  map_add' f g := by
    funext y
    have hi : ∀ f : (L → ZMod N) → ℝ,
        Integrable (fun τ ↦ smallAverage P f (y + τ)) (gaugeLaw s t W) := fun f ↦
      ((hP f).comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h : ∀ z, smallAverage P (f + g) z = smallAverage P f z + smallAverage P g z := fun z ↦
      integral_add (integrable_cell_add P f z) (integrable_cell_add P g z)
    simp only [h]
    exact integral_add (hi f) (hi g)
  map_smul' c f := by
    funext y
    have h : ∀ z, smallAverage P (c • f) z = c * smallAverage P f z := fun z ↦
      integral_const_mul c _
    simp only [h]
    exact integral_const_mul c _

variable {a : ℝ} {S : UnitAddTorus L → ℝ}

/-- An average of a step function over shifts does not raise the square integral. -/
theorem integral_smallAverage_sq_le (P : Measure (UnitAddTorus L)) [IsProbabilityMeasure P]
    (f : (L → ZMod N) → ℝ) :
    ∫ y, smallAverage P f y ^ 2 ≤ gridMean fun x ↦ f x ^ 2 := by
  have h := integral_sq_average_le (μ := (volume : Measure (UnitAddTorus L))) P
    (H := fun y ↦ f (cell N y)) (C := ∑ x, ‖f x‖) (measurable_comp_cell f) (abs_comp_cell_le f)
  rw [← integral_cell]
  exact h

/-- The potential energy of an average over small shifts. -/
theorem integral_potential_smallAverage_le {P : Measure (UnitAddTorus L)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ σ ∂P, σ ∈ smallBox L (2 / N)) (hS : ∀ y, 0 ≤ S y) (hSc : Continuous S)
    {ω₀ : ℝ} (hω0 : 0 ≤ ω₀) (hω₀ : ∀ y, ∀ σ ∈ smallBox L (2 / N), |S (y + σ) - S y| ≤ ω₀)
    (f : (L → ZMod N) → ℝ) :
    ∫ y, S y * smallAverage P f y ^ 2 ≤
      gridMean fun x ↦ (S (gridPoint x) + 2 * ω₀) * f x ^ 2 := by
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace S).exists_bound_of_continuous hSc
  have hMω : ∀ y, |S y + ω₀| ≤ M + ω₀ := fun y ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hω0]
    exact add_le_add (hM y) le_rfl
  have hSω : Measurable fun y ↦ S y + ω₀ := hSc.measurable.add_const _
  have hae : ∀ᵐ σ ∂P, ∀ y, S y ≤ S (y + σ) + ω₀ := by
    filter_upwards [hP] with σ hσ y
    linarith [(abs_le.1 (hω₀ y σ hσ)).1]
  have e2 := integral_mul_sq_average_le (μ := (volume : Measure (UnitAddTorus L))) P
    (H := fun y ↦ f (cell N y)) (C := ∑ x, ‖f x‖) (measurable_comp_cell f) (abs_comp_cell_le f)
    (w := S) (w' := fun y ↦ S y + ω₀) (W := M + ω₀) hSc.measurable hSω hS
    (fun y ↦ ((le_abs_self _).trans (hM y)).trans (by linarith)) hMω hae
  refine le_trans (b := ∫ y, (S y + ω₀) * f (cell N y) ^ 2) e2 ?_
  have hi : Integrable fun y : UnitAddTorus L ↦ f (cell N y) ^ 2 :=
    integrable_comp_cell fun x ↦ f x ^ 2
  have hi' : Integrable fun y : UnitAddTorus L ↦ (S y + ω₀) * f (cell N y) ^ 2 :=
    hi.bdd_mul (c := M + ω₀) hSω.aestronglyMeasurable (Eventually.of_forall hMω)
  rw [← integral_cell]
  refine integral_mono hi'
    (integrable_comp_cell fun x ↦ (S (gridPoint x) + 2 * ω₀) * f x ^ 2) fun y ↦ ?_
  obtain ⟨σ, hσ, hy⟩ := exists_eq_gridPoint_add (N := N) y
  have hσ' : σ ∈ smallBox L (2 / N) := fun l ↦ by
    obtain ⟨r, h0, h1, h2⟩ := hσ l
    exact ⟨r, h0, h1.trans (by gcongr; norm_num), h2⟩
  have h3 := (abs_le.1 (hω₀ (gridPoint (cell N y)) σ hσ')).2
  rw [← hy] at h3
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The average over the gauge group of a `C¹` function has at most its energy. -/
theorem circleForm_gaugeAverage_le (ha : 0 ≤ a) (hS : ∀ y, 0 ≤ S y) (hSc : Continuous S)
    (hSi : IsGaugeInvariant s t W S) {φ : UnitAddTorus L → ℝ} (hφ : IsC1 φ) :
    circleForm a S (fun y ↦ ∫ τ, φ (y + τ) ∂(gaugeLaw s t W)) ≤
      a / 2 * ∑ l, (∫ y, pderiv l φ y ^ 2) + ∫ y, S y * φ y ^ 2 := by
  have hJ := isC1_average (gaugeLaw s t W) hφ
  have hb : ∀ {G : UnitAddTorus L → ℝ}, Continuous G → ∃ C, ∀ y, |G y| ≤ C := fun hG ↦
    (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hG
  have h1 : ∀ l, ∫ y, (∫ τ, pderiv l φ (y + τ) ∂(gaugeLaw s t W)) ^ 2 ≤
      ∫ y, pderiv l φ y ^ 2 := fun l ↦ by
    obtain ⟨C, hC⟩ := hb (hφ.continuous_pderiv l)
    exact integral_sq_average_le (gaugeLaw s t W) (hφ.continuous_pderiv l).measurable hC
  have h2 : ∫ y, S y * (∫ τ, φ (y + τ) ∂(gaugeLaw s t W)) ^ 2 ≤ ∫ y, S y * φ y ^ 2 := by
    obtain ⟨C, hC⟩ := hb hφ.continuous
    obtain ⟨M, hM⟩ := hb hSc
    exact integral_mul_sq_average_le (gaugeLaw s t W) hφ.continuous.measurable hC hSc.measurable
      hSc.measurable (W := M) hS (fun y ↦ (le_abs_self _).trans (hM y)) hM (by
        filter_upwards [ae_gaugeLaw hSc hSi] with σ hσ y
        exact (hσ y).ge)
  have hi1 : ∀ l, Integrable fun y ↦ (∫ τ, pderiv l φ (y + τ) ∂(gaugeLaw s t W)) ^ 2 := fun l ↦ by
    have := hJ.1.continuous_pderiv l
    rw [hJ.2 l] at this
    exact integrable_of_continuous (this.pow 2)
  have hi2 : Integrable fun y ↦ S y * (∫ τ, φ (y + τ) ∂(gaugeLaw s t W)) ^ 2 :=
    integrable_of_continuous (hSc.mul (hJ.1.continuous.pow 2))
  rw [circleForm]
  simp only [hJ.2]
  rw [integral_add ((integrable_finsetSum _ fun l _ ↦ hi1 l).const_mul _) hi2,
    integral_const_mul, integral_finsetSum _ fun l _ ↦ hi1 l]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ h1 l)
    (by positivity)) h2

/-- **Interpolation without a gain of energy.** If the potential oscillates by at most `ω₀` on the
scale `2 / N`, there is a linear map `J` from functions on the grid to functions on the torus such
that for every gauge-invariant `f` the function `J f` is `C¹` and gauge invariant, its energy is at
most the energy of `f` plus `2 ω₀` times its squared norm, and `J f` differs from the step function
of `f` by at most `O(1 / N)` times the square root of the electric energy. -/
theorem exists_gaugeInterpolation (ha : 0 ≤ a) (hS : ∀ y, 0 ≤ S y) (hSc : Continuous S)
    (hSi : IsGaugeInvariant s t W S) {ω₀ : ℝ}
    (hω₀ : ∀ y, ∀ σ ∈ smallBox L (2 / N), |S (y + σ) - S y| ≤ ω₀) :
    ∃ J : ((L → ZMod N) → ℝ) →ₗ[ℝ] (UnitAddTorus L → ℝ),
      ∀ f, IsGaugeInvariant s t W f → IsC1 (J f) ∧ IsGaugeInvariant s t W (J f) ∧
        circleForm a S (J f) ≤ gridForm a S f + 2 * ω₀ * gridNorm f ∧
        ∫ y, (J f y - f (cell N y)) ^ 2 ≤
          interpolationConst L * (((N : ℝ) ^ 2)⁻¹ * hopEnergy f) := by
  obtain ⟨P, P', hP1, hP1', hP, hP', hPf⟩ := exists_interpolation L N
  have hPc : ∀ f : (L → ZMod N) → ℝ, IsC1 (smallAverage P f) := fun f ↦ (hPf f).1
  have hPd : ∀ (f : (L → ZMod N) → ℝ) l, pderiv l (smallAverage P f) =
      smallAverage (P' l) (hop l f) := fun f l ↦ funext fun y ↦ (hPf f).2 l y
  refine ⟨interpolate s t W P fun f ↦ (hPc f).continuous, fun f hf ↦ ?_⟩
  set Q := gaugeLaw s t W with hQ
  have hJ := isC1_average Q (hPc f)
  have hJ0 : interpolate s t W P (fun f ↦ (hPc f).continuous) f =
      fun y ↦ ∫ τ, smallAverage P f (y + τ) ∂Q := rfl
  rw [hJ0]
  refine ⟨hJ.1, isGaugeInvariant_average (hPc f).continuous.measurable, ?_,
    integral_sq_interpolation_sub_le hP hf (hPc f).continuous.measurable fun y ↦ rfl⟩
  have hω0 : 0 ≤ ω₀ := by
    refine (abs_nonneg _).trans (hω₀ 0 0 fun l ↦ ⟨0, le_rfl, by positivity, ?_⟩)
    rw [Pi.zero_apply, AddCircle.coe_zero]
  refine (circleForm_gaugeAverage_le ha hS hSc hSi (hPc f)).trans ?_
  have h1 : ∀ l, ∫ y, pderiv l (smallAverage P f) y ^ 2 ≤ gridMean fun x ↦ hop l f x ^ 2 :=
    fun l ↦ by
      rw [hPd f l]
      have := hP1' l
      exact integral_smallAverage_sq_le (P' l) (hop l f)
  have h2 := integral_potential_smallAverage_le hP hS hSc hω0 hω₀ f
  have e2 : gridForm a S f + 2 * ω₀ * gridNorm f = a / 2 * ∑ l, (gridMean fun x ↦ hop l f x ^ 2) +
      gridMean fun x ↦ (S (gridPoint x) + 2 * ω₀) * f x ^ 2 := by
    simp only [add_mul]
    rw [gridForm, gridNorm, gridMean_add, gridMean_const_mul, gridMean_sum, gridMean_add,
      gridMean_const_mul, add_assoc]
  rw [e2]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ h1 l)
    (by positivity)) h2

end LGT.Digitization
