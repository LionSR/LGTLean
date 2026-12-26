/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.UnitaryGauge
import LGTLean.Gauge.VertexNet
import LGTLean.Net.HaarMean
import LGTLean.Rep.GaussProjector

/-!
# The Gauss-law projectors of a compact group

For a compact gauge group whose gauge transformations are continuous in the norm of a C⋆-algebra of
observables, such as every theory with a truncation of the links to finitely many representations,
the projection onto the states that are invariant at the vertex `v` is
```
P_v = ∫ Θ_{g at v} dg
```
with the Haar measure of total mass one (`LGT.GaugeSystem.haarGaussProjector`). The projections of
different vertices commute, `P_v x = x` if and only if every gauge transformation at `v` fixes `x`,
and the violations `1 - P_v` are Gauss laws localized at the vertices in the sense of
`LGT.GaugeSystem.IsGaussLaw`, with the values `0` and `1`. So everything that is proved for such a
family, the protection by a penalty in particular, holds for every compact group. The generators of
a nonabelian group at `v` do not commute with one another and cannot be used.

For a finite group `P_v` is `LGT.GaugeSystem.gaussProjector`, the mean over the group, which is
defined over any ring (`LGT.GaugeSystem.haarGaussProjector_eq_gaussProjector`).

Source: arXiv:1407.1025v2, lines 105–109, `P_v = ∫ dg_v U_v(g_v) ⊗ R_e(g_v) ⊗ L_{e'}(g_v)` for a
finite or compact group. There the links carry `ℂ[G]` or `L²(G)`; on `L²(G)` of an infinite group
the translations are not continuous in the norm, and the integral has to be taken in the strong
sense. This is not done here.

## Main definitions

* `LGT.GaugeSystem.IsContinuousAction` — the translations of the links and the transformations of
  the matter are continuous.
* `LGT.GaugeSystem.haarGaussProjector` — `P_v`.

## Main results

* `LGT.GaugeSystem.IsContinuousAction.continuous_gauge`.
* `LGT.GaugeSystem.isIdempotentElem_haarGaussProjector`,
  `LGT.GaugeSystem.isSelfAdjoint_haarGaussProjector`.
* `LGT.GaugeSystem.haarGaussProjector_mul_eq_iff`.
* `LGT.GaugeSystem.isGaussLaw_one_sub_haarGaussProjector`.
-/

open MeasureTheory ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜]

/-- **The gauge group acts continuously**: the translations of every link and the transformations
of the matter at every vertex are continuous functions of the group element, in the norm of the
algebra of observables. -/
structure IsContinuousAction (S : GaugeSystem Λ D AL AM 𝒜) : Prop where
  /-- The left translations of the links are continuous. -/
  left : ∀ e, Continuous fun g ↦ S.linkEmb e ((S.link e).left g)
  /-- The right translations of the links are continuous. -/
  right : ∀ e, Continuous fun g ↦ S.linkEmb e ((S.link e).right g)
  /-- The transformations of the matter are continuous. -/
  charge : ∀ v, Continuous fun g ↦ S.matterEmb v ((S.matter v).charge g)

private theorem continuous_noncommProd {ι X : Type*} [TopologicalSpace X] {f : X → ι → 𝒜}
    (hf : ∀ i, Continuous fun x ↦ f x i) (hc : ∀ x i j, i ≠ j → Commute (f x i) (f x j))
    (s : Finset ι) : Continuous fun x ↦ s.noncommProd (f x) fun i _ j _ h ↦ hc x i j h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (continuous_const (y := (1 : 𝒜))).congr fun _ ↦ (Finset.noncommProd_empty _ _).symm
  | insert i s hi ih =>
    exact ((hf i).mul ih).congr fun x ↦ (Finset.noncommProd_insert_of_notMem _ _ _ _ hi).symm

variable [Fintype V] [Fintype E]

/-- **A gauge transformation is a continuous function of the group elements.** -/
theorem IsContinuousAction.continuous_gauge {S : GaugeSystem Λ D AL AM 𝒜}
    (hS : S.IsContinuousAction) : Continuous fun g : V → G ↦ (S.gauge g : 𝒜) := by
  simp only [coe_gauge]
  refine Continuous.mul ?_ ?_
  · refine continuous_noncommProd (f := fun (g : V → G) e ↦ S.linkUnitHom e (S.linkAct e g))
      (fun e ↦ ?_) (fun g e e' h ↦ S.linkUnitHom_pairwise h _ _) Finset.univ
    change Continuous fun g : V → G ↦
      S.linkEmb e ((S.link e).leftRight (g (Λ.src e), g (Λ.dst e)) : AL e)
    simp only [GaugeLink.leftRight_apply, Units.val_mul, map_mul]
    exact ((hS.left e).comp (continuous_apply _)).mul ((hS.right e).comp (continuous_apply _))
  · exact continuous_noncommProd (f := fun (g : V → G) v ↦ S.matterUnitHom v (S.matterAct v g))
      (fun v ↦ (hS.charge v).comp (continuous_apply v))
      (fun g v w h ↦ S.matterUnitHom_pairwise h _ _) Finset.univ

variable [DecidableEq V] (S : GaugeSystem Λ D AL AM 𝒜)

/-- The gauge transformations at the vertex `v`, as a representation in the observables. -/
def gaugeAt (v : V) : G →* 𝒜 :=
  (Units.coeHom 𝒜).comp (S.gauge.comp (MonoidHom.mulSingle (fun _ : V ↦ G) v))

omit [TopologicalSpace G] in
theorem gaugeAt_apply (v : V) (g : G) : S.gaugeAt v g = S.gauge (Pi.mulSingle v g) := rfl

theorem IsContinuousAction.continuous_gaugeAt {S : GaugeSystem Λ D AL AM 𝒜}
    (hS : S.IsContinuousAction) (v : V) : Continuous (S.gaugeAt v) :=
  hS.continuous_gauge.comp (continuous_mulSingle (A := fun _ : V ↦ G) v)

variable [MeasurableSpace G] (μ : Measure G)

omit [TopologicalSpace G] in
/-- **The projection onto the states that are invariant at the vertex `v`**,
`P_v = ∫ Θ_{g at v} dμ(g)`, for the Haar measure of a compact group.
Source: arXiv:1407.1025v2, lines 105–107. -/
def haarGaussProjector (v : V) : 𝒜 := haarMean μ (S.gaugeAt v)

variable [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ] {S}
  (hS : S.IsContinuousAction)
include hS

/-- An operator fixed by the gauge transformations at `v` commutes with `P_v`. -/
theorem commute_haarGaussProjector_of_forall {v : V} {x : 𝒜}
    (h : ∀ g, conjAlgEquiv ℂ (S.gauge (Pi.mulSingle v g)) x = x) :
    Commute x (S.haarGaussProjector μ v) :=
  commute_haarMean μ (hS.continuous_gaugeAt v) fun g ↦
    (commute_of_conjAlgEquiv_apply_eq (h g)).symm

/-- **The projections commute.** Source: arXiv:1407.1025v2, line 109. -/
theorem commute_haarGaussProjector (v w : V) :
    Commute (S.haarGaussProjector μ v) (S.haarGaussProjector μ w) := by
  rcases eq_or_ne v w with rfl | h
  · exact Commute.refl _
  · exact commute_haarMean μ (hS.continuous_gaugeAt w) fun g ↦
      (commute_haarMean μ (hS.continuous_gaugeAt v) fun g' ↦
        ((Pi.mulSingle_commute h.symm g g').map S.gauge).units_val).symm

/-- **The violations `1 - P_v` of the Gauss law of a compact group are Gauss laws localized at the
vertices**, if the string elements are gauge invariant. -/
theorem isGaussLaw_one_sub_haarGaussProjector {τ : ∀ v, AM v}
    (hτ : ∀ v, τ v ∈ (S.matter v).invariants) :
    S.IsGaussLaw τ fun v ↦ 1 - S.haarGaussProjector μ v where
  commute u v := ((Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right (commute_haarGaussProjector μ hS u v)))
  commute_link v e hs hd a := (Commute.one_right _).sub_right <|
    commute_haarGaussProjector_of_forall μ hS fun g ↦ by
      rw [conj_gauge_linkEmb, linkAct_apply, Pi.mulSingle_eq_of_ne hs, Pi.mulSingle_eq_of_ne hd,
        ← Prod.one_eq_mk, map_one, conjAlgEquiv_one]
      rfl
  commute_matter v w h a := (Commute.one_right _).sub_right <|
    commute_haarGaussProjector_of_forall μ hS fun g ↦ by
      rw [conj_gauge_matterEmb, matterAct_apply, Pi.mulSingle_eq_of_ne h, map_one,
        conjAlgEquiv_one]
      rfl
  commute_string v := (Commute.one_right _).sub_right <|
    commute_haarGaussProjector_of_forall μ hS fun g ↦
      S.conj_gauge_matterEmb_of_mem_invariants _ v (hτ v)

variable [ContinuousMul G] [μ.IsMulLeftInvariant]

/-- **`P_v` is idempotent.** Source: arXiv:1407.1025v2, lines 105–107. -/
theorem isIdempotentElem_haarGaussProjector (v : V) :
    IsIdempotentElem (S.haarGaussProjector μ v) :=
  isIdempotentElem_haarMean μ (hS.continuous_gaugeAt v)

/-- **`P_v` projects onto the elements that are invariant at `v`.** -/
theorem haarGaussProjector_mul_eq_iff {v : V} {x : 𝒜} :
    S.haarGaussProjector μ v * x = x ↔ ∀ g, (S.gauge (Pi.mulSingle v g) : 𝒜) * x = x :=
  haarMean_mul_eq_iff μ (hS.continuous_gaugeAt v)

/-- **`P_v` is self-adjoint** if the gauge transformations are unitary. -/
theorem isSelfAdjoint_haarGaussProjector (hU : S.IsUnitaryAction) (v : V) :
    IsSelfAdjoint (S.haarGaussProjector μ v) :=
  isSelfAdjoint_haarMean μ (hS.continuous_gaugeAt v) fun _ ↦ hU.gauge_mem_unitary _

omit hS in
/-- **For a finite group the projection is the mean over the group.** -/
theorem haarGaussProjector_eq_gaussProjector [Fintype G] [DiscreteTopology G]
    [Invertible (Fintype.card G : ℂ)] (v : V) :
    S.haarGaussProjector μ v = S.gaussProjector v := by
  have hc : Continuous (S.gaugeAt v) := continuous_of_discreteTopology
  have h1 : S.gaussProjector v * S.haarGaussProjector μ v = S.haarGaussProjector μ v :=
    S.gaussProjector_mul_of_forall (mul_haarMean μ hc)
  have h2 : Commute (S.gaussProjector v) (S.haarGaussProjector μ v) :=
    commute_haarMean μ hc fun g ↦ by
      rw [Commute, SemiconjBy, gaugeAt_apply, S.gaussProjector_mul_gauge_mulSingle,
        S.gauge_mulSingle_mul_gaussProjector]
  rw [← h1, h2.eq]
  exact haarMean_mul_of_forall μ hc (S.gauge_mulSingle_mul_gaussProjector v)

end GaugeSystem

end LGT
