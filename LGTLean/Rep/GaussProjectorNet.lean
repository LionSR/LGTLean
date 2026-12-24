/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VertexNet
import LGTLean.Rep.GaugeTwirl
import Mathlib.Basic.Complex.Basic

/-!
# The Gauss-law projectors of a finite group as localized Gauss laws

For a finite gauge group `G`, abelian or not, the projection `P_v` onto the states that are
invariant at `v` (`LGT.GaugeSystem.gaussProjector`) commutes with the projections at the other
vertices. The violation `1 - P_v` is an idempotent with the values `0` and `1`, and it is a Gauss
law localized at `v` in the sense of `LGT.GaugeSystem.IsGaussLaw`. So the sum
`N = Σ_v (1 - P_v)` counts the vertices at which the Gauss law is violated, for every finite group.
The generators of a nonabelian group at `v` do not commute with one another and cannot be used.

Source of the projectors: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete,
arXiv:1407.1025v2, lines 105–109.

## Main results

* `LGT.GaugeSystem.isGaussLaw_one_sub_gaussProjector`.
* `LGT.GaugeSystem.isSelfAdjoint_gaussProjector` — `P_v` is self-adjoint if the gauge
  transformations are unitary.
-/

namespace LGT

namespace GaugeSystem

section Algebra

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜}
  {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v}

/-- An operator fixed by the gauge transformations at `v` commutes with `P_v`. -/
theorem commute_gaussProjector_of_forall {v : V} {x : 𝒜}
    (h : ∀ g, conjAlgEquiv 𝕜 (S.gauge (Pi.mulSingle v g)) x = x) :
    Commute x (S.gaussProjector v) :=
  (Commute.sum_right _ _ _ fun g _ ↦
    (commute_of_conjAlgEquiv_apply_eq (h g)).symm).smul_right _

/-- **The violations `1 - P_v` of the Gauss law of a finite group are Gauss laws localized at the
vertices**, if the string elements are gauge invariant. -/
theorem isGaussLaw_one_sub_gaussProjector (hτ : ∀ v, τ v ∈ (S.matter v).invariants) :
    S.IsGaussLaw τ fun v ↦ 1 - S.gaussProjector v where
  commute u v := ((Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right (S.commute_gaussProjector u v)))
  commute_link v e hs hd a := (Commute.one_right _).sub_right <|
    S.commute_gaussProjector_of_forall fun g ↦ by
      rw [conj_gauge_linkEmb, linkAct_apply, Pi.mulSingle_eq_of_ne hs, Pi.mulSingle_eq_of_ne hd,
        ← Prod.one_eq_mk, map_one, conjAlgEquiv_one]
      rfl
  commute_matter v w h a := (Commute.one_right _).sub_right <|
    S.commute_gaussProjector_of_forall fun g ↦ by
      rw [conj_gauge_matterEmb, matterAct_apply, Pi.mulSingle_eq_of_ne h, map_one,
        conjAlgEquiv_one]
      rfl
  commute_string v := (Commute.one_right _).sub_right <|
    S.commute_gaussProjector_of_forall fun g ↦
      S.conj_gauge_matterEmb_of_mem_invariants _ v (hτ v)

end Algebra

section Star

variable {G : Type*} [Group G] [Fintype G] [Invertible (Fintype.card G : ℂ)] {n : Type*}
  [Fintype n] [DecidableEq n] {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜)

/-- **`P_v` is self-adjoint** if the gauge transformations at `v` are unitary. -/
theorem isSelfAdjoint_gaussProjector {v : V}
    (hU : ∀ g : G, star (S.gauge (Pi.mulSingle v g) : 𝒜) = S.gauge (Pi.mulSingle v g⁻¹)) :
    IsSelfAdjoint (S.gaussProjector v) := by
  have h1 : star (⅟(Fintype.card G : ℂ)) = ⅟(Fintype.card G : ℂ) := by
    rw [invOf_eq_inv, star_inv₀, star_natCast]
  rw [IsSelfAdjoint, gaussProjector, star_smul, star_sum, h1]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ hU g

end Star

end GaugeSystem

end LGT
