/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.System
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Star.Unitary

/-!
# Unitary gauge transformations

If the observables of a gauge system form a star algebra in which the left and right translations
of every link and the gauge transformations of the matter of every vertex are unitary, then every
gauge transformation is unitary, `Θ_g† = Θ_{g⁻¹}`. This holds in every realization on a Hilbert
space with a unitary representation of the matter; it is a property of the embeddings of the link
and matter algebras, which carry no star of their own.

Source: Zohar and Burrello, arXiv:1409.3085v2, `LGT.tex`, lines 77–84: "We restrict ourselves to
unitary representations", and the operators `Θ_g` of a group element are unitary.

## Main definitions

* `LGT.GaugeSystem.IsUnitaryAction` — the translations and the matter transformations are unitary.
* `LGT.GaugeSystem.IsUnitaryAction.gaugeUnitary` — the homomorphism to the unitary group.

## Main results

* `LGT.GaugeSystem.IsUnitaryAction.star_gauge` — `Θ_g† = Θ_{g⁻¹}`.
-/

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜] [StarRing 𝒜]

/-- **The gauge group acts unitarily**: the translations of every link and the transformations of
the matter at every vertex are unitary observables. -/
structure IsUnitaryAction (S : GaugeSystem Λ D AL AM 𝒜) : Prop where
  /-- The left translations of the links are unitary. -/
  left : ∀ e g, S.linkEmb e ((S.link e).left g) ∈ unitary 𝒜
  /-- The right translations of the links are unitary. -/
  right : ∀ e g, S.linkEmb e ((S.link e).right g) ∈ unitary 𝒜
  /-- The transformations of the matter are unitary. -/
  charge : ∀ v g, S.matterEmb v ((S.matter v).charge g) ∈ unitary 𝒜

variable {S : GaugeSystem Λ D AL AM 𝒜} (hU : S.IsUnitaryAction) [Fintype V] [Fintype E]
include hU

theorem IsUnitaryAction.gauge_mem_unitary (g : V → G) : (S.gauge g : 𝒜) ∈ unitary 𝒜 := by
  rw [coe_gauge]
  refine mul_mem ?_ ?_
  · refine Submonoid.noncommProd_mem (unitary 𝒜) Finset.univ
      (fun e ↦ S.linkUnitHom e (S.linkAct e g)) (fun _ _ _ _ h ↦ S.linkUnitHom_pairwise h _ _)
      fun e _ ↦ ?_
    change S.linkEmb e ((S.link e).leftRight (g (Λ.src e), g (Λ.dst e)) : AL e) ∈ unitary 𝒜
    rw [GaugeLink.leftRight_apply, Units.val_mul, map_mul]
    exact mul_mem (hU.left e _) (hU.right e _)
  · exact Submonoid.noncommProd_mem (unitary 𝒜) Finset.univ
      (fun v ↦ S.matterUnitHom v (S.matterAct v g))
      (fun _ _ _ _ h ↦ S.matterUnitHom_pairwise h _ _) fun v _ ↦ hU.charge v (g v)

/-- **The adjoint of a gauge transformation is its inverse.** -/
theorem IsUnitaryAction.star_gauge (g : V → G) : star (S.gauge g : 𝒜) = S.gauge g⁻¹ := by
  have h1 : star (S.gauge g : 𝒜) * S.gauge g = 1 := Unitary.star_mul_self_of_mem
    (hU.gauge_mem_unitary g)
  rw [map_inv]
  exact eq_comm.mp (Units.inv_eq_of_mul_eq_one_left h1)

/-- The representation of the gauge group by unitary observables. -/
def IsUnitaryAction.gaugeUnitary : (V → G) →* unitary 𝒜 where
  toFun g := ⟨S.gauge g, hU.gauge_mem_unitary g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

@[simp] theorem IsUnitaryAction.coe_gaugeUnitary (g : V → G) :
    (hU.gaugeUnitary g : 𝒜) = S.gauge g := rfl

end GaugeSystem

end LGT
