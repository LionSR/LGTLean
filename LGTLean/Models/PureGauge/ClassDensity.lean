/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DensityCoupling
import LGTLean.Models.PureGauge.CompactMatter

/-!
# The electric energy of a class density

Let `G` be a compact group with the normalized Haar measure `μ`, and let `ν ≥ 0` be a function with
the integral one that is invariant under conjugation and under `g ↦ g⁻¹`
(`LGT.CompactGroup.IsClassDensity`), for instance the heat kernel `e^{-s C}` at the identity, `C`
the Casimir operator. The electric energy `1 - ν*` of a link has in a function `f` of the links the
mean `‖f‖² - ∫ dW ∫ dk ν(k) f(W) f(W with W_e → k W_e)`
(`LGT.CompactGroup.linkDensityGain`). For `ν = 1` it is the projection on the functions that do
depend on the link.

* `LGT.CompactGroup.IsClassDensity.isDensity`: `w(g, h) = ν(h g⁻¹)` is a symmetric density in the
  sense of `LGT.IsDensity`.
* `LGT.CompactGroup.densityGain_link`: **the gain of a function of the links and of matter
  variables, in the unitary gauge.** The invariance under conjugation is used here.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **A probability density that is a class function** and invariant under inversion. -/
structure IsClassDensity (μ : Measure G) (ν : G → ℝ≥0∞) : Prop where
  measurable : Measurable ν
  lintegral : ∫⁻ g, ν g ∂μ = 1
  conj : ∀ k g, ν (k * g * k⁻¹) = ν g
  inv : ∀ g, ν g⁻¹ = ν g

/-- The density of the value `h` of a link, given the value `g`. -/
def moveDensity (ν : G → ℝ≥0∞) (g h : G) : ℝ≥0∞ := ν (h * g⁻¹)

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ν : G → ℝ≥0∞}

theorem IsClassDensity.isDensity (h : IsClassDensity μ ν) : IsDensity μ (moveDensity ν) where
  measurable := h.measurable.comp (measurable_snd.mul measurable_fst.inv)
  symm x y := by
    rw [moveDensity, moveDensity, ← h.inv]
    simp
  lintegral x := by
    refine Eq.trans ?_ h.lintegral
    exact (measurePreserving_mul_right μ x⁻¹).lintegral_comp h.measurable

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- **The gain of a function of the links** for the electric energy `1 - ν*` of a link. -/
def linkDensityGain (ν : G → ℝ≥0∞) (e : E) (f : (E → G) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ W, ∫⁻ k, f W * f (Pi.mulSingle e k * W) * ν k ∂μ ∂Measure.pi fun _ : E ↦ μ

variable {Λ : Lattice V E} {F : (E ⊕ V → G) → ℝ≥0∞}

/-- **The gain for a link, in the unitary gauge.** -/
theorem densityGain_link (h : IsClassDensity μ ν) (hF : Measurable F) (e : E) :
    densityGain μ (moveDensity ν) (.inl e) F =
      ∫⁻ p : (V → G) × (E → G), ∫⁻ k, F (dress Λ p.1 p.2) *
        F (dress Λ p.1 (Pi.mulSingle e k * p.2)) * ν k ∂μ
          ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ) := by
  have hm : Measurable fun p : (E ⊕ V → G) × G ↦ moveDensity ν (p.1 (.inl e)) p.2 :=
    h.measurable.comp (measurable_snd.mul ((measurable_pi_apply _).comp measurable_fst).inv)
  have hup : Measurable fun p : (E ⊕ V → G) × G ↦ F p.1 * F (update p.1 (.inl e) p.2) *
      moveDensity ν (p.1 (.inl e)) p.2 :=
    ((hF.comp measurable_fst).mul (hF.comp measurable_update')).mul hm
  rw [densityGain, ← (measurePreserving_dress μ Λ).lintegral_comp hup.lintegral_prod_right']
  refine lintegral_congr fun p ↦ ?_
  have h1 := (measurePreserving_mul_right μ (p.2 e * (p.1 (Λ.dst e))⁻¹)).comp
    (measurePreserving_mul_left μ (p.1 (Λ.src e)))
  refine ((h1.lintegral_comp (hup.comp
    (measurable_prodMk_left (x := dress Λ p.1 p.2)))).symm).trans (lintegral_congr fun k ↦ ?_)
  have h2 : moveDensity ν (dress Λ p.1 p.2 (.inl e))
      (p.1 (Λ.src e) * k * (p.2 e * (p.1 (Λ.dst e))⁻¹)) = ν k := by
    rw [moveDensity, ← h.conj (p.1 (Λ.src e)) k]
    congr 1
    simp only [dress, Sum.elim_inl, GroupElement.gaugeAct]
    group
  simp only [comp_apply]
  rw [h2, dress_mulSingle]

end LGT.CompactGroup

end
