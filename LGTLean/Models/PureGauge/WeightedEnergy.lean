/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.CompactGapBound
import LGTLean.Net.WeightL2

/-!
# The energy in two fields with a weight on the plaquettes

Let `G` be a compact group, `B ⊆ G` and `w : G → [0, 1]` measurable
(`LGT.FluxTail.IsWeight`). In place of the condition that the holonomy `g_p` of a plaquette is in a
set consider the magnetic energy `1 - w(g_p)`:

`a Σ_e (1 - P_e) + c Σ_p (1 - w(g_p)) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on `L²(G^E)`, `LGT.CompactGroup.weightedOp`, with the quadratic form
`LGT.CompactGroup.weightedForm`. Here `w` can be a continuous function, for example a power of
`(1 + Re tr g / N) / 2` for `SU(N)`. For the indicator of `B` this is the energy of
`LGTLean/Models/PureGauge/CompactTwoField.lean` (`LGT.CompactGroup.weightedOp_indicator`,
`LGT.CompactGroup.weightedForm_indicator`).

`LGT.CompactGroup.norm_weightedOp_sub_sq_le`: **a vector with nearly the lowest energy is nearly an
eigenvector.**
-/

open Finset Function MeasureTheory ManyBody
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.CompactGroup

open FluxTail GroupElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x, Λ.Path x x)
  (w : G → ℝ) (B : Set G)

/-- The multiplication by the weight of the holonomy of the plaquette `p`. -/
def holonomyWeight (p : P) :
    Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) :=
  weightL2 _ fun U ↦ w ((plaq p).2.holonomy U)

/-- The magnetic energy of the plaquette `p`, `∫ (1 - w(g_p)) |f|²`. -/
def holonomyEnergy (p : P) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : ℝ :=
  weightEnergy _ (fun U ↦ w ((plaq p).2.holonomy U)) f

/-- **The energy in two fields with a weight on the plaquettes.** -/
def weightedOp (a c J h : ℝ) :
    Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) :=
  (a : ℂ) • excitedOp (fluxFree μ) + (c : ℂ) • ∑ p, (1 - holonomyWeight μ Λ plaq w p) +
    ((J : ℂ) • excitedOp (chargeFree μ Λ) + (h : ℂ) • excitedOp (nearlyAligned μ B))

/-- The quadratic form of the energy. -/
def weightedForm (a c J h : ℝ) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : ℝ :=
  a * excitedForm (fluxFree μ) f + c * ∑ p, holonomyEnergy μ Λ plaq w p f +
    (J * excitedForm (chargeFree μ Λ) f + h * excitedForm (nearlyAligned μ B) f)

/-- **The lowest energy** of all functions. It need not be an eigenvalue. -/
def weightedLowest (a c J h : ℝ) : ℝ :=
  lowestValue (⊤ : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)))
    (weightedForm μ Λ plaq w B a c J h)

variable {μ Λ plaq w B} {a c J h : ℝ}

omit [SecondCountableTopology G] in
theorem re_inner_weightedOp (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    (⟪f, weightedOp μ Λ plaq w B a c J h f⟫_ℂ).re = weightedForm μ Λ plaq w B a c J h f := by
  have h1 : (⟪f, (∑ p, (1 - holonomyWeight μ Λ plaq w p)) f⟫_ℂ).re =
      ∑ p, holonomyEnergy μ Λ plaq w p f := by
    rw [_root_.sum_apply, inner_sum, Complex.re_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    change (⟪f, f - holonomyWeight μ Λ plaq w p f⟫_ℂ).re = _
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    exact congrArg (· - _) (by norm_cast)
  simp only [weightedOp, _root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul, re_inner_excitedOp, h1, weightedForm]

omit [SecondCountableTopology G] in
theorem weightedForm_nonneg (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : 0 ≤ weightedForm μ Λ plaq w B a c J h f :=
  add_nonneg (add_nonneg (mul_nonneg ha (excitedForm_nonneg _))
    (mul_nonneg hc (sum_nonneg fun _ _ ↦ weightEnergy_nonneg _ f)))
      (add_nonneg (mul_nonneg hJ (excitedForm_nonneg _)) (mul_nonneg hh (excitedForm_nonneg _)))

omit [SecondCountableTopology G] in
theorem isSymmetric_weightedOp : (weightedOp μ Λ plaq w B a c J h).toLinearMap.IsSymmetric := by
  have h1 : ∀ x : ℝ, (starRingEnd ℂ) (x : ℂ) = x := Complex.conj_ofReal
  have h2 : (∑ p, (1 - holonomyWeight μ Λ plaq w p)).toLinearMap.IsSymmetric := fun f g ↦ by
    change ⟪(∑ p, (1 - holonomyWeight μ Λ plaq w p)) f, g⟫_ℂ =
      ⟪f, (∑ p, (1 - holonomyWeight μ Λ plaq w p)) g⟫_ℂ
    rw [_root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    change ⟪f - holonomyWeight μ Λ plaq w p f, g⟫_ℂ = ⟪f, g - holonomyWeight μ Λ plaq w p g⟫_ℂ
    rw [inner_sub_left, inner_sub_right]
    exact congrArg (_ - ·) (isSymmetric_weightL2 _ f g)
  exact ((isSymmetric_excitedOp.smul (h1 a)).add (h2.smul (h1 c))).add
    ((isSymmetric_excitedOp.smul (h1 J)).add (isSymmetric_excitedOp.smul (h1 h)))

omit [SecondCountableTopology G] in
/-- **A vector with nearly the lowest energy is nearly an eigenvector.** -/
theorem norm_weightedOp_sub_sq_le {C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hC0 : 0 < C) (hC : a * Fintype.card E + c * Fintype.card P +
      (J * Fintype.card V + h * Fintype.card E) ≤ C) {η : ℝ}
    {f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} (hf : ‖f‖ = 1)
    (hη : weightedForm μ Λ plaq w B a c J h f ≤ weightedLowest μ Λ plaq w B a c J h + η) :
    ‖weightedOp μ Λ plaq w B a c J h f - (weightedLowest μ Λ plaq w B a c J h : ℂ) • f‖ ^ 2 ≤
      C * η := by
  have h0 := weightedForm_nonneg (μ := μ) (Λ := Λ) (plaq := plaq) (w := w) (B := B) ha hc hJ hh
  have h1 := norm_sub_smul_sq_le (isSymmetric_weightedOp (μ := μ) (Λ := Λ) (plaq := plaq) (w := w)
    (B := B) (a := a) (c := c) (J := J) (h := h)) (lowestValue_nonneg h0) hC0 (fun x ↦ by
      rw [re_inner_weightedOp]
      exact lowestValue_mul_le (W := ⊤) h0 trivial) (fun x ↦ by
      rw [re_inner_weightedOp, weightedForm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (sq_nonneg ‖x‖))
      have e1 := mul_excitedForm_le (fluxFree (E := E) μ) ha x
      have e2 : ∑ p, holonomyEnergy μ Λ plaq w p x ≤ Fintype.card P * ‖x‖ ^ 2 := by
        refine (sum_le_sum fun p _ ↦ weightEnergy_le _ x).trans_eq ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
      have e3 := mul_excitedForm_le (chargeFree μ Λ) hJ x
      have e4 := mul_excitedForm_le (nearlyAligned (E := E) μ B) hh x
      have e5 := mul_le_mul_of_nonneg_left e2 hc
      linarith) f
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  rw [re_inner_weightedOp, hf, one_pow, mul_one]
  exact sub_le_iff_le_add'.2 hη

/-! ### The indicator of a set -/

section Indicator

variable {B' : Set G} (hB : MeasurableSet B')
include hB

omit [CompactSpace G] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
  [DecidableEq E] [Fintype P] in
theorem holonomyWeight_indicator (p : P) : holonomyWeight μ Λ plaq (B'.indicator fun _ ↦ 1) p =
    (nearlyFlat μ Λ plaq B' p).starProjection :=
  weightL2_indicator (S := {U : E → G | (plaq p).2.holonomy U ∈ B'}) (measurable_holonomy _ hB)

omit [CompactSpace G] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V]
  [DecidableEq E] [Fintype P] in
theorem holonomyEnergy_indicator (p : P) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    holonomyEnergy μ Λ plaq (B'.indicator fun _ ↦ 1) p f =
      ‖f - (nearlyFlat μ Λ plaq B' p).starProjection f‖ ^ 2 :=
  weightEnergy_indicator (S := {U : E → G | (plaq p).2.holonomy U ∈ B'})
    (measurable_holonomy _ hB) f

theorem weightedOp_indicator : weightedOp μ Λ plaq (B'.indicator fun _ ↦ 1) B' a c J h =
    twoFieldOp μ Λ plaq B' a c J h := by
  simp only [weightedOp, twoFieldOp, holonomyWeight_indicator hB, excitedOp]

theorem weightedForm_indicator : weightedForm μ Λ plaq (B'.indicator fun _ ↦ 1) B' a c J h =
    twoFieldForm μ Λ plaq B' a c J h := by
  funext f
  simp only [weightedForm, twoFieldForm, holonomyEnergy_indicator hB, excitedForm]

theorem weightedLowest_indicator : weightedLowest μ Λ plaq (B'.indicator fun _ ↦ 1) B' a c J h =
    lowestEnergy μ Λ plaq B' ⊤ a c J h := by
  rw [weightedLowest, weightedForm_indicator hB, lowestEnergy]

end Indicator

end LGT.CompactGroup

end
