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
* `LGT.GaugeSystem.commute_gauge_gaussProjector` — `P_v` is gauge invariant.
* `LGT.GaugeSystem.commute_gauge_of_mem_vertexNet` — the operators of a region commute with the
  gauge transformations that are trivial on it.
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

/-- **`P_v` commutes with every gauge transformation**, also for a nonabelian group: a
transformation permutes the transformations at `v` by conjugation. -/
theorem commute_gauge_gaussProjector (g : V → G) (v : V) :
    Commute (S.gauge g : 𝒜) (S.gaussProjector v) := by
  rw [gaussProjector]
  refine Commute.smul_right ?_ _
  rw [commute_iff_eq, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv ((Equiv.mulLeft (g v)).trans (Equiv.mulRight (g v)⁻¹)) _ _ fun h ↦ ?_
  rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
  congr 2
  funext u
  by_cases hu : u = v
  · subst hu
    simp
  · simp [Pi.mulSingle_eq_of_ne hu]

/-- An operator that commutes with the gauge transformations at `v` commutes with `P_v`. -/
theorem commute_gaussProjector_of_forall_commute {v : V} {x : 𝒜}
    (h : ∀ g, Commute (S.gauge (Pi.mulSingle v g) : 𝒜) x) : Commute x (S.gaussProjector v) :=
  (Commute.sum_right _ _ _ fun g _ ↦ (h g).symm).smul_right _

omit [Fintype G] [Invertible (Fintype.card G : 𝕜)] in
/-- **The gauge transformations that are trivial on a region commute with its operators**, in the
net over the vertices, if they commute with the Gauss laws `Q_v` that generate it. -/
theorem commute_gauge_of_mem_vertexNet {V : Type*} [Fintype V] [LinearOrder V] {Λ : Lattice V E}
    {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] {S : GaugeSystem Λ D AL AM 𝒜}
    {τ : ∀ v, AM v} (hτ : ∀ v, τ v * τ v = 1) (hτi : ∀ v, τ v ∈ (S.matter v).invariants)
    {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) {g : V → G}
    (hgQ : ∀ v, Commute (S.gauge g : 𝒜) (Q v)) {Z : Finset V} (hg : ∀ u ∈ Z, g u = 1) {X : 𝒜}
    (hX : X ∈ (S.vertexNet hτ hQ).region Z) : Commute (S.gauge g : 𝒜) X := by
  have hm : ∀ v, g v = 1 → ∀ a : AM v, Commute (S.gauge g : 𝒜) (S.matterEmb v a) := fun v hv a ↦
    commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) (by
      rw [conj_gauge_matterEmb, matterAct_apply, hv, map_one, conjAlgEquiv_one]
      rfl)
  have hd : ∀ v, g v = 1 → ∀ a : AM v, Commute (S.gauge g : 𝒜) (S.dressed τ v a) := fun v hv a ↦
    (commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) (S.conj_gauge_jwString hτi g v)).mul_right
      (hm v hv a)
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hX ?_
  rintro _ ⟨v | ⟨e, b⟩ | ⟨v, b⟩ | ⟨p, q⟩, hi, rfl⟩
  · exact hgQ v
  · refine commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
    change conjAlgEquiv 𝕜 (S.gauge g) (S.linkEmb e b) = _
    rw [conj_gauge_linkEmb, linkAct_apply, hg _ (hi (by simp [localSupport, Lattice.linkEnds])),
      hg _ (hi (by simp [localSupport, Lattice.linkEnds])), ← Prod.one_eq_mk, map_one,
      conjAlgEquiv_one]
    rfl
  · exact hm v (hg v (hi (by simp [localSupport]))) _
  · exact (hd _ (hg _ (hi (by simp [localSupport]))) _).mul_right
      (hd _ (hg _ (hi (by simp [localSupport]))) _)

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
