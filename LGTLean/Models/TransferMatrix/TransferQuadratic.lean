/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.TransferForm

/-!
# The energy form of the transfer matrix and its limit on a fixed function

Setting: real functions `f` on `SU(N)^L`, for a finite set `L` of links, with the normalized Haar
measure, a continuous potential `S ≥ 0` and a temporal weight `w τ`, a probability density on
`SU(N)` concentrated at the identity on the scale `√τ` (`IsTemporalWeight`). The transfer matrix
`T` with the time step `τ` has the kernel `e^{-τ S(U')/2} ∏_l w τ (U'_l U_l⁻¹) e^{-τ S(U)/2}`. The
quadratic form of `(1 - T) / τ` is

`transferEnergy(f) = ∫ ((1 - e^{-τ S}) / τ) f² + Q_τ(e^{-τ S/2} f)`,

with the kinetic form `Q_τ` of `LGTLean/Models/TransferMatrix/LinkWeights.lean`. The
Kogut–Susskind form of a `C¹` function `φ` is `ksForm(φ) = ∫ (½ |grad φ|² + S φ²)`, with the
gradient along the group (`groupGrad`).

The file proves that both are quadratic forms, with explicit bilinear forms, on the
gauge-invariant square-integrable functions and on the `C¹` functions respectively, and that
`transferEnergy(φ) → ksForm(φ)` as `τ → 0⁺` for every fixed `C¹` function `φ`.

*Idea of the proof.* By the expansion of `φ` to first order and the moments of `w τ` the kinetic
form converges to `½ ∫ |grad φ|²`. For a bounded potential the factor `e^{-τ S/2}` changes `f` by
`O(τ)` in `L²`, and `Q_τ ≤ 2 ‖·‖² / τ`, so its effect on the kinetic form vanishes in the limit.

## Main definitions

* `LGT.TransferMatrix.IsL2`, `LGT.TransferMatrix.transferBilin`, `LGT.TransferMatrix.ksBilin`

## Main results

* `LGT.TransferMatrix.isQuadratic_transferEnergy`, `LGT.TransferMatrix.isQuadratic_ksForm`,
  `LGT.TransferMatrix.tendsto_transferEnergy`
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold Digitization

/-- `a² ≤ (1 + θ) b² + (1 + 1/θ) (a - b)²` for `θ > 0`. -/
theorem sq_le_add_mul_sq (a b : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    a ^ 2 ≤ (1 + θ) * b ^ 2 + (1 + 1 / θ) * (a - b) ^ 2 := by
  have e : (1 + θ) * b ^ 2 + (1 + 1 / θ) * (a - b) ^ 2 - a ^ 2 = (θ * b - (a - b)) ^ 2 / θ := by
    field_simp; ring
  have : 0 ≤ (θ * b - (a - b)) ^ 2 / θ := by positivity
  linarith

theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ℝ}
    (hab : Integrable (fun x ↦ a x * b x) P) (ha : Integrable (fun x ↦ a x ^ 2) P)
    (hb : Integrable (fun x ↦ b x ^ 2) P) :
    |∫ x, a x * b x ∂P| ≤ (∫ x, a x ^ 2 ∂P) + ∫ x, b x ^ 2 ∂P := by
  rw [← integral_add ha hb]
  refine abs_integral_le_integral_abs.trans (integral_mono hab.abs (ha.add hb) fun x ↦ ?_)
  change |a x * b x| ≤ a x ^ 2 + b x ^ 2
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (a x + b x)], by nlinarith [sq_nonneg (a x - b x)]⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {w : ℝ → specialUnitaryGroup n ℂ → ℝ} {S : (L → Matrix n n ℂ) → ℝ}

/-- Measurable square-integrable functions of the links. -/
structure IsL2 (f : (L → specialUnitaryGroup n ℂ) → ℝ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- Its square is integrable. -/
  integrable : Integrable (fun U ↦ f U ^ 2) (haarLinks ν L)

variable {ν} {f g : (L → specialUnitaryGroup n ℂ) → ℝ} {τ : ℝ}

theorem IsL2.integrable_mul (hf : IsL2 ν f) (hg : IsL2 ν g) :
    Integrable (fun U ↦ f U * g U) (haarLinks ν L) := by
  refine (hf.integrable.add hg.integrable).mono'
    (hf.measurable.mul hg.measurable).aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs]
  change |f U * g U| ≤ f U ^ 2 + g U ^ 2
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (f U + g U)], by nlinarith [sq_nonneg (f U - g U)]⟩

theorem IsL2.sub (hf : IsL2 ν f) (hg : IsL2 ν g) : IsL2 ν fun U ↦ f U - g U := by
  refine ⟨hf.measurable.sub hg.measurable, ?_⟩
  have h : Integrable (fun U ↦ f U ^ 2 - 2 * (f U * g U) + g U ^ 2) (haarLinks ν L) :=
    (hf.integrable.sub ((hf.integrable_mul hg).const_mul 2)).add hg.integrable
  exact h.congr (Eventually.of_forall fun U ↦ by simp only; ring)

theorem IsL2.of_continuous (hf : Continuous f) : IsL2 ν f :=
  ⟨hf.measurable, integrable_links ν (hf.pow 2)⟩

theorem IsL2.halfStep (hf : IsL2 ν f) (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (hτ : 0 < τ) :
    IsL2 ν (halfStep S τ f) :=
  ⟨measurable_halfStep hSc hf.measurable,
    integrable_halfStep_sq ν hS hSc hτ hf.measurable hf.integrable⟩

theorem linkNorm_nonneg (f : (L → specialUnitaryGroup n ℂ) → ℝ) : 0 ≤ linkNorm ν f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `‖f‖² ≤ (1 + θ) ‖g‖² + (1 + 1/θ) ‖f - g‖²` in `L²(SU(N)^L)`, for `θ > 0`. -/
theorem linkNorm_le_add (hf : IsL2 ν f) (hg : IsL2 ν g) {θ : ℝ} (hθ : 0 < θ) :
    linkNorm ν f ≤ (1 + θ) * linkNorm ν g + (1 + 1 / θ) * linkNorm ν fun U ↦ f U - g U := by
  have h := (hf.sub hg).integrable
  rw [linkNorm, linkNorm, linkNorm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.integrable.const_mul _) (h.const_mul _)]
  exact integral_mono hf.integrable ((hg.integrable.const_mul _).add (h.const_mul _))
    fun U ↦ sq_le_add_mul_sq _ _ hθ

/-! ### Elementary properties of the kinetic form -/

theorem shiftSq_le_linkNorm (hf : IsL2 ν f) (V : L → specialUnitaryGroup n ℂ) :
    shiftSq (haarLinks ν L) f V ≤ 4 * linkNorm ν f := shiftSq_le hf.measurable hf.integrable V

theorem integrable_weights_mul (hw : IsTemporalWeight ν w) (hτ : 0 < τ)
    {s : (L → specialUnitaryGroup n ℂ) → ℝ} (hs : Measurable s) {C : ℝ} (hC : ∀ V, |s V| ≤ C) :
    Integrable (fun V ↦ linkWeights w τ V * s V) (haarLinks ν L) :=
  (integrable_links ν (hw.continuous_links hτ)).mul_bdd (c := C) hs.aestronglyMeasurable
    (Eventually.of_forall hC)

theorem integrable_weights_shiftSq (hw : IsTemporalWeight ν w) (hτ : 0 < τ) (hf : IsL2 ν f) :
    Integrable (fun V ↦ linkWeights w τ V * shiftSq (haarLinks ν L) f V) (haarLinks ν L) :=
  integrable_weights_mul hw hτ (measurable_shiftSq hf.measurable) fun V ↦ by
    rw [abs_of_nonneg (shiftSq_nonneg V)]; exact shiftSq_le_linkNorm hf V

/-- The kinetic form is bounded by the norm, `Q_τ(f) ≤ (2/τ) ‖f‖²`. -/
theorem kineticForm_le (hw : IsTemporalWeight ν w) (hτ : 0 < τ) (hf : IsL2 ν f) :
    kineticForm ν w τ f ≤ 2 / τ * linkNorm ν f := by
  have h : ∫ V, linkWeights w τ V * shiftSq (haarLinks ν L) f V ∂(haarLinks ν L) ≤
      ∫ V, linkWeights w τ V * (4 * linkNorm ν f) ∂(haarLinks ν L) :=
    integral_mono (integrable_weights_shiftSq hw hτ hf)
      ((integrable_links ν (hw.continuous_links hτ)).mul_const _) fun V ↦
        mul_le_mul_of_nonneg_left (shiftSq_le_linkNorm hf V) (hw.links_nonneg hτ V)
  rw [integral_mul_const, hw.integral_links hτ, one_mul] at h
  calc _ ≤ (2 * τ)⁻¹ * (4 * linkNorm ν f) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

theorem shiftSq_le_add (hf : IsL2 ν f) (hg : IsL2 ν g) {θ : ℝ} (hθ : 0 < θ)
    (V : L → specialUnitaryGroup n ℂ) : shiftSq (haarLinks ν L) f V ≤
      (1 + θ) * shiftSq (haarLinks ν L) g V +
        (1 + 1 / θ) * shiftSq (haarLinks ν L) (fun U ↦ f U - g U) V := by
  have hd := hf.sub hg
  have h1 := integrable_sub_sq hf.measurable hf.integrable V 1
  have h2 := integrable_sub_sq hg.measurable hg.integrable V 1
  have h3 := integrable_sub_sq hd.measurable hd.integrable V 1
  simp only [one_mul] at h1 h2 h3
  rw [shiftSq, shiftSq, shiftSq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h2.const_mul _) (h3.const_mul _)]
  refine integral_mono h1 ((h2.const_mul _).add (h3.const_mul _)) fun U ↦ ?_
  have h := sq_le_add_mul_sq (f (V * U) - f U) (g (V * U) - g U) hθ
  have e : f (V * U) - f U - (g (V * U) - g U) = f (V * U) - g (V * U) - (f U - g U) := by ring
  rwa [e] at h

/-- `Q_τ(f) ≤ (1 + θ) Q_τ(g) + (1 + 1/θ) Q_τ(f - g)` for `θ > 0`. -/
theorem kineticForm_le_add (hw : IsTemporalWeight ν w) (hτ : 0 < τ) (hf : IsL2 ν f)
    (hg : IsL2 ν g) {θ : ℝ} (hθ : 0 < θ) : kineticForm ν w τ f ≤
      (1 + θ) * kineticForm ν w τ g + (1 + 1 / θ) * kineticForm ν w τ fun U ↦ f U - g U := by
  have h1 := integrable_weights_shiftSq hw hτ hf
  have h2 := integrable_weights_shiftSq hw hτ hg
  have h3 := integrable_weights_shiftSq hw hτ (hf.sub hg)
  have h : ∫ V, linkWeights w τ V * shiftSq (haarLinks ν L) f V ∂(haarLinks ν L) ≤
      ∫ V, ((1 + θ) * (linkWeights w τ V * shiftSq (haarLinks ν L) g V) + (1 + 1 / θ) *
        (linkWeights w τ V * shiftSq (haarLinks ν L) (fun U ↦ f U - g U) V)) ∂(haarLinks ν L) :=
    integral_mono h1 ((h2.const_mul _).add (h3.const_mul _)) fun V ↦ by
      have := mul_le_mul_of_nonneg_left (shiftSq_le_add hf hg hθ V) (hw.links_nonneg hτ V)
      exact this.trans_eq (by ring)
  rw [integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul] at h
  calc _ ≤ (2 * τ)⁻¹ * _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [kineticForm, kineticForm]; ring

/-- A continuous potential is bounded above on the compact group `SU(N)^L`. -/
theorem exists_potential_bound (hSc : Continuous S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : L → specialUnitaryGroup n ℂ, S (coeLinks U) ≤ B := by
  obtain ⟨B, hB⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous
    (hSc.comp (continuous_coeLinks (n := n) (L := L)))
  exact ⟨B, (norm_nonneg _).trans (hB 1), fun U ↦ (le_abs_self _).trans (hB U)⟩

/-- If `0 ≤ S ≤ B` on the group, then `‖e^{-τ S/2} f - f‖² ≤ (τ B / 2)² ‖f‖²`. -/
theorem linkNorm_halfStep_sub_le (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {B : ℝ}
    (hB : ∀ U : L → specialUnitaryGroup n ℂ, S (coeLinks U) ≤ B) (hτ : 0 < τ) (hf : IsL2 ν f) :
    linkNorm ν (fun U ↦ halfStep S τ f U - f U) ≤ (τ / 2 * B) ^ 2 * linkNorm ν f := by
  rw [linkNorm, linkNorm, ← integral_const_mul]
  refine integral_mono ((hf.halfStep hS hSc hτ).sub hf).integrable
    (hf.integrable.const_mul _) fun U ↦ ?_
  change (halfStep S τ f U - f U) ^ 2 ≤ (τ / 2 * B) ^ 2 * f U ^ 2
  have hx : 0 ≤ τ / 2 * S (coeLinks U) := mul_nonneg (half_pos hτ).le (hS _)
  have h1 := Real.add_one_le_exp (-(τ / 2 * S (coeLinks U)))
  have h2 : Real.exp (-(τ / 2 * S (coeLinks U))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : τ / 2 * S (coeLinks U) ≤ τ / 2 * B := mul_le_mul_of_nonneg_left (hB U) (half_pos hτ).le
  have e : halfStep S τ f U - f U = -((1 - Real.exp (-(τ / 2 * S (coeLinks U)))) * f U) := by
    rw [halfStep]; ring
  rw [e, neg_sq, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)

/-! ### The forms are quadratic -/

variable (ν) {V : Type*} [Fintype V] (Γ : Lattice V L)

theorem isL2_of_mem (hf : f ∈ gaugeL2 ν Γ) : IsL2 ν f := ⟨hf.1, hf.2.1⟩

/-- The squared norm is a quadratic form on the gauge-invariant functions in `L²`. -/
theorem isQuadratic_linkNorm : IsQuadratic (gaugeL2 ν Γ) (linkNorm ν)
    fun f g ↦ ∫ U, f U * g U ∂(haarLinks ν L) where
  nonneg f := linkNorm_nonneg f
  const_mul c f := by
    rw [linkNorm, linkNorm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by simp only; ring)
  combo c f hf := integral_combo_sq _ c (fun U ↦ combo_sq c f U) fun i j ↦
    (isL2_of_mem ν Γ (hf i)).integrable_mul (isL2_of_mem ν Γ (hf j))

/-- The potential part `∫ ((1 - e^{-τ S}) / τ) f²` of the energy form is a quadratic form on the
gauge-invariant functions in `L²`. -/
theorem isQuadratic_stepPotentialForm (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (hτ : 0 < τ) :
    IsQuadratic (gaugeL2 ν Γ) (stepPotentialForm ν S τ)
      fun f g ↦ ∫ U, stepPotential S τ U * (f U * g U) ∂(haarLinks ν L) where
  nonneg f := integral_nonneg fun U ↦ mul_nonneg (stepPotential_nonneg hS hτ U) (sq_nonneg _)
  const_mul c f := by
    rw [stepPotentialForm, stepPotentialForm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by simp only; ring)
  combo c f hf := by
    obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous
      (continuous_stepPotential (n := n) hSc τ)
    refine integral_combo_sq _ c (fun U ↦ ?_) fun i j ↦
      ((isL2_of_mem ν Γ (hf i)).integrable_mul (isL2_of_mem ν Γ (hf j))).bdd_mul (c := M)
        (continuous_stepPotential hSc τ).aestronglyMeasurable (Eventually.of_forall hM)
    rw [combo_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The bilinear form `∫ (f(V U) - f(U)) (g(V U) - g(U)) dU`, for which the quadratic form is the
squared modulus of continuity `shiftSq`. -/
def shiftBilin (f g : (L → specialUnitaryGroup n ℂ) → ℝ) (V : L → specialUnitaryGroup n ℂ) : ℝ :=
  ∫ U, (f (V * U) - f U) * (g (V * U) - g U) ∂(haarLinks ν L)

variable {ν} in
theorem integrable_shift_mul (hf : IsL2 ν f) (hg : IsL2 ν g) (V : L → specialUnitaryGroup n ℂ) :
    Integrable (fun U ↦ (f (V * U) - f U) * (g (V * U) - g U)) (haarLinks ν L) := by
  have h : ∀ {f : (L → specialUnitaryGroup n ℂ) → ℝ}, IsL2 ν f →
      IsL2 ν fun U ↦ f (V * U) - f U := fun {f} hf ↦ by
    have h1 := integrable_sub_sq hf.measurable hf.integrable V 1
    simp only [one_mul] at h1
    exact ⟨(hf.measurable.comp (measurable_const_mul V)).sub hf.measurable, h1⟩
  exact (h hf).integrable_mul (h hg)

variable {ν} in
theorem abs_shiftBilin_le (hf : IsL2 ν f) (hg : IsL2 ν g) (V : L → specialUnitaryGroup n ℂ) :
    |shiftBilin ν f g V| ≤ 4 * linkNorm ν f + 4 * linkNorm ν g := by
  have h1 := integrable_sub_sq hf.measurable hf.integrable V 1
  have h2 := integrable_sub_sq hg.measurable hg.integrable V 1
  simp only [one_mul] at h1 h2
  exact (abs_integral_mul_le (integrable_shift_mul hf hg V) h1 h2).trans
    (add_le_add (shiftSq_le_linkNorm hf V) (shiftSq_le_linkNorm hg V))

theorem measurable_shiftBilin (hf : Measurable f) (hg : Measurable g) :
    Measurable (shiftBilin ν f g) := by
  have h : Measurable fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      (f (p.1 * p.2) - f p.2) * (g (p.1 * p.2) - g p.2) :=
    ((hf.comp measurable_mul).sub (hf.comp measurable_snd)).mul
      ((hg.comp measurable_mul).sub (hg.comp measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := haarLinks ν L)).measurable

/-- The kinetic part `Q_τ(e^{-τ S/2} f)` of the energy form is a quadratic form on the
gauge-invariant functions in `L²`. -/
theorem isQuadratic_kinetic (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (hτ : 0 < τ) : IsQuadratic (gaugeL2 ν Γ) (fun f ↦ kineticForm ν w τ (halfStep S τ f))
      fun f g ↦ (2 * τ)⁻¹ * ∫ V, linkWeights w τ V *
        shiftBilin ν (halfStep S τ f) (halfStep S τ g) V ∂(haarLinks ν L) where
  nonneg f := hw.kineticForm_nonneg hτ _
  const_mul c f := by
    have e : ∀ V, shiftSq (haarLinks ν L) (halfStep S τ fun U ↦ c * f U) V =
        c ^ 2 * shiftSq (haarLinks ν L) (halfStep S τ f) V := fun V ↦ by
      rw [shiftSq, shiftSq, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun U ↦ by simp only [halfStep]; ring)
    simp only [kineticForm, e, mul_left_comm _ (c ^ 2), integral_const_mul]
  combo c f hf := by
    have hh : ∀ i, IsL2 ν (halfStep S τ (f i)) := fun i ↦
      (isL2_of_mem ν Γ (hf i)).halfStep hS hSc hτ
    have e1 : ∀ V, shiftSq (haarLinks ν L) (halfStep S τ (combo c f)) V = ∑ i, ∑ j, c i * c j *
        shiftBilin ν (halfStep S τ (f i)) (halfStep S τ (f j)) V := fun V ↦ by
      rw [shiftSq, halfStep_combo]
      refine integral_combo_sq _ c (fun U ↦ ?_) fun i j ↦ integrable_shift_mul (hh i) (hh j) V
      have e2 : combo c (fun i ↦ halfStep S τ (f i)) (V * U) - combo c (fun i ↦ halfStep S τ (f i))
          U = combo c (fun i U ↦ halfStep S τ (f i) (V * U) - halfStep S τ (f i) U) U := by
        simp only [combo, mul_sub, Finset.sum_sub_distrib]
      rw [e2, combo_sq]
    rw [kineticForm, integral_combo_sq (haarLinks ν L) c
      (b := fun i j V ↦ linkWeights w τ V *
        shiftBilin ν (halfStep S τ (f i)) (halfStep S τ (f j)) V)
      (fun V ↦ ?_) fun i j ↦ integrable_weights_mul hw hτ
        (measurable_shiftBilin ν (hh i).measurable (hh j).measurable)
          (abs_shiftBilin_le (hh i) (hh j)), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [e1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The bilinear form of the energy form of the transfer matrix. -/
def transferBilin (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ)
    (f g : (L → specialUnitaryGroup n ℂ) → ℝ) : ℝ :=
  (∫ U, stepPotential S τ U * (f U * g U) ∂(haarLinks ν L)) + (2 * τ)⁻¹ *
    ∫ V, linkWeights w τ V * shiftBilin ν (halfStep S τ f) (halfStep S τ g) V ∂(haarLinks ν L)

theorem transferBilin_comm (f g : (L → specialUnitaryGroup n ℂ) → ℝ) :
    transferBilin ν w S τ f g = transferBilin ν w S τ g f := by
  simp only [transferBilin, shiftBilin, mul_comm (f _), mul_comm (halfStep S τ f _ - _)]

/-- The energy form of the transfer matrix is quadratic. -/
theorem isQuadratic_transferEnergy (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) (hτ : 0 < τ) :
    IsQuadratic (gaugeL2 ν Γ) (transferEnergy ν w S τ) (transferBilin ν w S τ) :=
  isQuadratic_add (isQuadratic_stepPotentialForm ν Γ hS hSc hτ)
    (isQuadratic_kinetic ν Γ hw hS hSc hτ)

/-- The bilinear form of the Kogut–Susskind form. -/
def ksBilin (S φ ψ : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  ∫ u : L → specialUnitaryGroup n ℂ,
    (1 / 2 * innF (groupGrad φ (coeLinks u)) (groupGrad ψ (coeLinks u)) +
      S (coeLinks u) * (φ (coeLinks u) * ψ (coeLinks u))) ∂(haarLinks ν L)

theorem lieProj_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) :
    lieProj (∑ i ∈ s, A i) = ∑ i ∈ s, lieProj (A i) := by
  classical
  have h0 : lieProj (0 : Matrix n n ℂ) = 0 := by simp [lieProj]
  have hadd : ∀ A B : Matrix n n ℂ, lieProj (A + B) = lieProj A + lieProj B := fun A B ↦ by
    rw [lieProj, lieProj, lieProj, conjTranspose_add, trace_add, Complex.add_im, add_div]
    push_cast
    module
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem groupGrad_combo {ι : Type*} [Fintype ι] (c : ι → ℝ) {φ : ι → (L → Matrix n n ℂ) → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (Y : L → Matrix n n ℂ) :
    groupGrad (combo c φ) Y = ∑ i, c i • groupGrad (φ i) Y := by
  funext l
  rw [groupGrad, grad_combo c hφ, Finset.sum_apply, Finset.sum_mul, lieProj_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, Matrix.smul_mul, lieProj_smul]; rfl

/-- The Kogut–Susskind form is quadratic. -/
theorem isQuadratic_ksForm (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) :
    IsQuadratic {φ : (L → Matrix n n ℂ) → ℝ | ContDiff ℝ 1 φ} (ksForm ν S) (ksBilin ν S) where
  nonneg φ := ksForm_nonneg ν hS φ
  const_mul c φ := ksForm_const_mul ν S c φ
  combo c φ hφ := by
    have hφ' : ∀ i, ContDiff ℝ 1 (φ i) := hφ
    refine integral_combo_sq _ c (fun u ↦ ?_) fun i j ↦ ?_
    · rw [groupGrad_combo c hφ', sqF_sum, combo_sq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · have h1 : Continuous fun Y : L → Matrix n n ℂ ↦
          innF (groupGrad (φ i) Y) (groupGrad (φ j) Y) :=
        continuous_innF_comp (continuous_groupGrad (hφ' i)) (continuous_groupGrad (hφ' j))
      exact integrable_links ν (((continuous_const.mul h1).add (hSc.mul
        ((hφ' i).continuous.mul (hφ' j).continuous))).comp continuous_coeLinks)

theorem ksBilin_comm (φ ψ : (L → Matrix n n ℂ) → ℝ) : ksBilin ν S φ ψ = ksBilin ν S ψ φ := by
  simp only [ksBilin, innF_comm (groupGrad φ _), mul_comm (φ _)]

/-! ### The limit on fixed functions -/

variable {ν}

/-- The kinetic form of a fixed `C¹` function `φ` converges to its electric energy `½ ∫ |grad φ|²`
as `τ → 0⁺`. -/
theorem tendsto_kineticForm [Nonempty n] (hw : IsTemporalWeight ν w)
    {φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Tendsto (fun τ ↦ kineticForm ν w τ fun U ↦ φ (coeLinks U)) (𝓝[>] 0)
      (𝓝 (∫ U : L → specialUnitaryGroup n ℂ, 1 / 2 * sqF (groupGrad φ (coeLinks U))
        ∂(haarLinks ν L))) := by
  choose! C hC0 hC using fun (η : ℝ) (hη : 0 < η) ↦
    exists_abs_sub_groupGrad_le (n := n) (L := L) hφ hη
  have hGc : Continuous fun U : L → specialUnitaryGroup n ℂ ↦ groupGrad φ (coeLinks U) :=
    (continuous_groupGrad hφ).comp continuous_coeLinks
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous
    (continuous_sqF.comp hGc)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hA : ∀ U : L → specialUnitaryGroup n ℂ, sqF (groupGrad φ (coeLinks U)) ≤ (M + 1) ^ 2 :=
    fun U ↦ ((le_abs_self _).trans (hM U)).trans (by nlinarith)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [self_mem_nhdsWithin, hw.abs_kineticForm_sub_le (L := L) hC0
    (show 0 < ε / (2 * (M + 1) ^ 2) by positivity)] with τ _ h
  have h1 := h (M + 1) (fun U ↦ φ (coeLinks U)) (fun U ↦ groupGrad φ (coeLinks U))
    (hφ.continuous.comp continuous_coeLinks) hGc
    (fun U l ↦ ⟨conjTranspose_lieProj _, trace_lieProj _⟩) hA fun η hη V U ↦ by
      refine (hC η hη V U).trans (le_mul_of_one_le_left ?_ (by linarith))
      have := totalDist_nonneg V; have := hC0 η hη
      positivity
  rw [Real.dist_eq]
  refine h1.trans_lt ?_
  have : ε / (2 * (M + 1) ^ 2) * (M + 1) ^ 2 = ε / 2 := by field_simp
  rw [this]; linarith

theorem tendsto_mul_self_nhdsGT (C : ℝ) : Tendsto (fun τ : ℝ ↦ C * τ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun τ : ℝ ↦ C * τ := by fun_prop
  have h := hc.tendsto 0
  simp only [mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- If `0 ≤ S ≤ B` on the group, then `Q_τ(e^{-τ S/2} f - f) ≤ (B²/2) ‖f‖² τ`. -/
theorem kineticForm_halfStep_sub_le (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) {B : ℝ} (hB : ∀ U : L → specialUnitaryGroup n ℂ, S (coeLinks U) ≤ B)
    (hτ : 0 < τ) (hf : IsL2 ν f) :
    kineticForm ν w τ (fun U ↦ halfStep S τ f U - f U) ≤ B ^ 2 / 2 * linkNorm ν f * τ := by
  refine (kineticForm_le hw hτ ((hf.halfStep hS hSc hτ).sub hf)).trans ?_
  calc _ ≤ 2 / τ * ((τ / 2 * B) ^ 2 * linkNorm ν f) :=
        mul_le_mul_of_nonneg_left (linkNorm_halfStep_sub_le hS hSc hB hτ hf) (by positivity)
    _ = _ := by field_simp

theorem kineticForm_sub_comm (f g : (L → specialUnitaryGroup n ℂ) → ℝ) :
    kineticForm ν w τ (fun U ↦ f U - g U) = kineticForm ν w τ fun U ↦ g U - f U := by
  have h : ∀ V, shiftSq (haarLinks ν L) (fun U ↦ f U - g U) V =
      shiftSq (haarLinks ν L) (fun U ↦ g U - f U) V := fun V ↦
    integral_congr_ae (Eventually.of_forall fun U ↦ by simp only; ring)
  simp only [kineticForm, h]

/-- The kinetic form of `e^{-τ S/2} φ`, for a fixed `C¹` function `φ`, converges to
`½ ∫ |grad φ|²` as `τ → 0⁺`. -/
theorem tendsto_kineticForm_halfStep [Nonempty n] (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) {φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Tendsto (fun τ ↦ kineticForm ν w τ (halfStep S τ fun U ↦ φ (coeLinks U))) (𝓝[>] 0)
      (𝓝 (∫ U : L → specialUnitaryGroup n ℂ, 1 / 2 * sqF (groupGrad φ (coeLinks U))
        ∂(haarLinks ν L))) := by
  obtain ⟨B, hB0, hB⟩ := exists_potential_bound (n := n) hSc
  have hf : IsL2 ν fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U) :=
    IsL2.of_continuous (hφ.continuous.comp continuous_coeLinks)
  set E := ∫ U : L → specialUnitaryGroup n ℂ, 1 / 2 * sqF (groupGrad φ (coeLinks U))
    ∂(haarLinks ν L) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun U ↦ mul_nonneg (by norm_num) (sqF_nonneg _)
  set c := B ^ 2 / 2 * linkNorm ν fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U) with hc
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set θ := min 1 (ε / (8 * (E + 1))) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθE : θ * (E + 1) ≤ ε / 8 := by
    calc _ ≤ ε / (8 * (E + 1)) * (E + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = _ := by field_simp
  have hlim := (tendsto_mul_self_nhdsGT ((1 + 1 / θ) * c)).eventually
    (gt_mem_nhds (show 0 < ε / 8 by positivity))
  filter_upwards [self_mem_nhdsWithin, hlim, Metric.tendsto_nhds.1 (tendsto_kineticForm hw hφ)
    (min 1 (ε / 8)) (by positivity)] with τ (hτ : 0 < τ) h1 h2
  have hh := hf.halfStep hS hSc hτ
  have h3 := kineticForm_halfStep_sub_le hw hS hSc hB hτ hf
  have h4 := kineticForm_le_add hw hτ hh hf hθ0
  have h5 := kineticForm_le_add hw hτ hf hh hθ0
  rw [kineticForm_sub_comm] at h5
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + 1 / θ by positivity)
  rw [Real.dist_eq, abs_lt] at h2
  have h7 := lt_of_lt_of_le h2.2 (min_le_left _ _)
  have h8 := lt_of_lt_of_le h2.2 (min_le_right _ _)
  have h9 : -(ε / 8) < _ := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) h2.1
  set D := kineticForm ν w τ fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U)
  set D' := kineticForm ν w τ (halfStep S τ fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U))
  have hD0 : 0 ≤ D := hw.kineticForm_nonneg hτ _
  have h10 : θ * D ≤ ε / 8 := (mul_le_mul_of_nonneg_left (by linarith) hθ0.le).trans hθE
  have h11 : D' ≤ D + ε / 4 := by
    have : (1 + 1 / θ) * (B ^ 2 / 2 * (linkNorm ν fun U : L → specialUnitaryGroup n ℂ ↦
        φ (coeLinks U)) * τ) = (1 + 1 / θ) * c * τ := by rw [hc]; ring
    linarith
  have h12 : θ * D' ≤ 3 * ε / 8 := by
    have := mul_le_mul_of_nonneg_left h11 hθ0.le
    nlinarith
  have h13 : D ≤ D' + ε / 2 := by
    have : (1 + 1 / θ) * (B ^ 2 / 2 * (linkNorm ν fun U : L → specialUnitaryGroup n ℂ ↦
        φ (coeLinks U)) * τ) = (1 + 1 / θ) * c * τ := by rw [hc]; ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If `0 ≤ S ≤ B` on the group, then the potential part of the energy form lies between
`∫ S f² - (B²/2) ‖f‖² τ` and `∫ S f²`. -/
theorem abs_stepPotentialForm_sub_le (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {B : ℝ}
    (hB : ∀ U : L → specialUnitaryGroup n ℂ, S (coeLinks U) ≤ B) (hτ : 0 < τ) (hf : IsL2 ν f) :
    stepPotentialForm ν S τ f ≤ ∫ U, S (coeLinks U) * f U ^ 2 ∂(haarLinks ν L) ∧
      ∫ U, S (coeLinks U) * f U ^ 2 ∂(haarLinks ν L) ≤
        stepPotentialForm ν S τ f + B ^ 2 / 2 * linkNorm ν f * τ := by
  have hSg : Continuous fun U : L → specialUnitaryGroup n ℂ ↦ S (coeLinks U) :=
    hSc.comp continuous_coeLinks
  have hbd : ∀ {p : (L → specialUnitaryGroup n ℂ) → ℝ}, Continuous p →
      Integrable (fun U ↦ p U * f U ^ 2) (haarLinks ν L) := fun {p} hp ↦ by
    obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hp
    exact hf.integrable.bdd_mul (c := M) hp.aestronglyMeasurable (Eventually.of_forall hM)
  have i1 := hbd (continuous_stepPotential (n := n) hSc τ)
  have i2 := hbd hSg
  refine ⟨integral_mono i1 i2 fun U ↦
    mul_le_mul_of_nonneg_right (stepPotential_le hτ U) (sq_nonneg _), ?_⟩
  rw [stepPotentialForm, linkNorm, mul_right_comm, ← integral_const_mul,
    ← integral_add i1 (hf.integrable.const_mul _)]
  refine integral_mono i2 (i1.add (hf.integrable.const_mul _)) fun U ↦ ?_
  change S (coeLinks U) * f U ^ 2 ≤ stepPotential S τ U * f U ^ 2 + B ^ 2 / 2 * τ * f U ^ 2
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  -- `1 - e^{-x} ≥ x - x² / 2`
  set s := S (coeLinks U)
  have hs0 : 0 ≤ s := hS _
  have hx : 0 ≤ τ * s := mul_nonneg hτ.le hs0
  have h1 : Real.exp (-(τ * s)) ≤ 1 - τ * s + (τ * s) ^ 2 / 2 := by
    have h2 := Real.quadratic_le_exp_of_nonneg hx
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (τ * s - 1)])]
    refine le_trans ?_ h2
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (τ * s - 1)])]
    nlinarith [sq_nonneg (τ * s), mul_nonneg hx (sq_nonneg (τ * s)), sq_nonneg ((τ * s) ^ 2)]
  have h3 : s - τ * s ^ 2 / 2 ≤ stepPotential S τ U := by
    rw [stepPotential, le_div_iff₀ hτ]
    linarith
  have h4 : s ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs0 (hB U) 2
  have h5 := mul_le_mul_of_nonneg_left h4 hτ.le
  linarith

/-- **The energy form of the transfer matrix converges to the Kogut–Susskind form** on every fixed
`C¹` function `φ`: `transferEnergy(φ) → ∫ (½ |grad φ|² + S φ²)` as `τ → 0⁺`, for a continuous
potential `S ≥ 0`. -/
theorem tendsto_transferEnergy [Nonempty n] (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) {φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Tendsto (fun τ ↦ transferEnergy ν w S τ fun U ↦ φ (coeLinks U)) (𝓝[>] 0)
      (𝓝 (ksForm ν S φ)) := by
  obtain ⟨B, hB0, hB⟩ := exists_potential_bound (n := n) hSc
  have hφc := hφ.continuous.comp (continuous_coeLinks (n := n) (L := L))
  have hf : IsL2 ν fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U) := IsL2.of_continuous hφc
  have h1 : Tendsto (fun τ ↦ stepPotentialForm ν S τ fun U : L → specialUnitaryGroup n ℂ ↦
      φ (coeLinks U)) (𝓝[>] 0) (𝓝 (∫ U : L → specialUnitaryGroup n ℂ,
        S (coeLinks U) * φ (coeLinks U) ^ 2 ∂(haarLinks ν L))) := by
    have hl : Tendsto (fun τ ↦ (∫ U : L → specialUnitaryGroup n ℂ,
        S (coeLinks U) * φ (coeLinks U) ^ 2 ∂(haarLinks ν L)) - B ^ 2 / 2 *
          (linkNorm ν fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U)) * τ) (𝓝[>] 0)
            (𝓝 (∫ U : L → specialUnitaryGroup n ℂ,
              S (coeLinks U) * φ (coeLinks U) ^ 2 ∂(haarLinks ν L))) := by
      simpa using (tendsto_const_nhds (x := ∫ U : L → specialUnitaryGroup n ℂ,
        S (coeLinks U) * φ (coeLinks U) ^ 2 ∂(haarLinks ν L))).sub (tendsto_mul_self_nhdsGT
          (B ^ 2 / 2 * linkNorm ν fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      linarith [(abs_stepPotentialForm_sub_le hS hSc hB hτ hf).2]
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      exact (abs_stepPotentialForm_sub_le hS hSc hB hτ hf).1
  have h2 := h1.add (tendsto_kineticForm_halfStep hw hS hSc hφ)
  have i1 : Integrable (fun U : L → specialUnitaryGroup n ℂ ↦
      1 / 2 * sqF (groupGrad φ (coeLinks U))) (haarLinks ν L) :=
    integrable_links ν ((continuous_const.mul (continuous_sqF.comp
      (continuous_groupGrad hφ))).comp continuous_coeLinks)
  have i2 : Integrable (fun U : L → specialUnitaryGroup n ℂ ↦
      S (coeLinks U) * φ (coeLinks U) ^ 2) (haarLinks ν L) :=
    integrable_links ν ((hSc.mul (hφ.continuous.pow 2)).comp continuous_coeLinks)
  have e : ksForm ν S φ = (∫ U : L → specialUnitaryGroup n ℂ,
      S (coeLinks U) * φ (coeLinks U) ^ 2 ∂(haarLinks ν L)) +
        ∫ U : L → specialUnitaryGroup n ℂ, 1 / 2 * sqF (groupGrad φ (coeLinks U))
          ∂(haarLinks ν L) := by
    rw [ksForm, integral_add i1 i2, add_comm]
  rw [e]
  exact h2

end LGT.TransferMatrix
