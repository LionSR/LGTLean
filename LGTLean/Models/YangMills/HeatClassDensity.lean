/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HeatDensity
import LGTLean.Models.PureGauge.ClassDensity

/-!
# The heat kernel as a class density

For a compact group of matrices and `s > 0` the heat density `p_s`, the kernel of `e^{-s E²}` at the
identity, is a bounded probability density that is invariant under conjugation and inversion
(`LGT.YangMills.isClassDensity_heatDensity`). Its upper bound is `p_s(1)`
(`LGT.YangMills.ofReal_heatDensity_le`). So `1 - p_s*`, `p_s*` the average of the multiplications
with the weight `p_s`, is an electric energy in the sense of
`LGTLean/Models/PureGauge/ClassDensity.lean`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LGT.YangMills

open Matrix MeasureTheory ManyBody LGT.RepFunctions
open LGT.CompactGroup

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hT : IsColourBasis T)
  (hfin : ∀ r, {k | ev k ≤ r}.Finite)
  (hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k))) {s : ℝ}

include hb hev hT hsum

/-- **The heat density is a class density.** -/
theorem isClassDensity_heatDensity [μ.IsOpenPosMeasure] (hTh : ∀ i, (T i).val.IsHermitian)
    (hinj : Function.Injective D) (hev0 : ∀ k, 0 ≤ ev k) (hs : 0 < s) :
    IsClassDensity μ fun u ↦ ENNReal.ofReal (heatDensity b hfin s u) := by
  have hc := continuous_heatDensity hb hev hT hfin hsum hs
  refine ⟨hc.measurable.ennreal_ofReal, ?_, fun k g ↦ ?_, fun g ↦ ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall fun u ↦ heatDensity_nonneg hb hev hT hfin hev0 hsum hTh hinj hs u),
      integral_heatDensity hb hev hT hfin hev0 hsum hTh hinj hs, ENNReal.ofReal_one]
  · rw [heatDensity_conj hb hev hT hfin hsum hs]
  · rw [heatDensity_inv hb hev hT hfin hsum hs]

/-- The upper bound. -/
theorem ofReal_heatDensity_le (hs : 0 < s) (u : G) :
    ENNReal.ofReal (heatDensity b hfin s u) ≤ ENNReal.ofReal (heatDensity b hfin s 1) :=
  ENNReal.ofReal_le_ofReal (heatDensity_le_one hb hev hT hfin hsum hs u)

end LGT.YangMills

end
