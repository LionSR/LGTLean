/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Geometry
import LGTLean.Examples.AbelianPottsDuality
import LGTLean.Models.PureGauge.ConfigurationMatrices
import LGTLean.Net.SpectralFlow.Terms

/-!
# The local projections of the abelian gauge model on the torus

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Four families of orthogonal projections act on it:

* `electricMean G e`: the average over the group element on the link `e`;
* `flatTest G v`: the projection onto the configurations with trivial flux through the plaquette at
  `v`;
* `starMean G v`: the average over the gauge transformations at the vertex `v`;
* `unitTest G e`: the projection onto the configurations with `g e = 1`.

The distance of two links is the sum of the two cyclic distances of their base points
(`linkGeometry L`). Each projection is supported in the ball of radius one about the link `e`, or
about the horizontal link based at `v`. This is the locality condition needed for the spectral flow.

## Main definitions

* `LGT.AbelianFields.LinkMatrix`, `LGT.AbelianFields.linkNet`: matrices on the link configurations,
  and the net of the algebras of operators supported on sets of links.
* `LGT.AbelianFields.electricMean`, `LGT.AbelianFields.flatTest`, `LGT.AbelianFields.starMean`,
  `LGT.AbelianFields.unitTest`: the four projections.

## Main results

* `LGT.AbelianFields.electricMean_projection` and its analogues for the other three: they are
  orthogonal projections.
* `LGT.AbelianFields.electricMean_mem` and its analogues: their supports.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {L : ℕ} [NeZero L] {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Complex matrices indexed by the configurations of all links of the `L × L` torus. -/
abbrev LinkMatrix (G : Type*) (L : ℕ) := Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ

/-- The net that assigns to a set of links the algebra of the operators supported on it. -/
abbrev linkNet (G : Type*) [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :=
  matrixNet (fun _ : TorusLink L L ↦ G)

/-- The average over multiplication of the group element on the link `e` by all elements of `G`. -/
def electricMean (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (e : TorusLink L L) :
    LinkMatrix G L :=
  meanTranslation (fun x : G ↦ Pi.mulSingle e x)

/-- The diagonal projection onto the configurations whose flux through the plaquette at `v` is the
identity. -/
def flatTest (G : Type*) [CommGroup G] [DecidableEq G] (v : ZMod L × ZMod L) :
    LinkMatrix G L :=
  diagonal fun g ↦ if flux (torusPlaquettes L L) g v = 1 then 1 else 0

/-- The gauge transformation by `x` at the vertex `v`, applied to the configuration with all links
equal to the identity. -/
def starShift (v : ZMod L × ZMod L) (x : G) : TorusLink L L → G :=
  gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) 1

/-- The average over the gauge transformations at the vertex `v`. -/
def starMean (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (v : ZMod L × ZMod L) :
    LinkMatrix G L :=
  meanTranslation (starShift v : G → _)

/-- The diagonal projection onto the configurations with `g e = 1`. -/
def unitTest (G : Type*) [CommGroup G] [DecidableEq G] (e : TorusLink L L) :
    LinkMatrix G L :=
  diagonal fun g ↦ if g e = 1 then 1 else 0

omit [Fintype G] [DecidableEq G] in
/-- The configurations `starShift v x` depend multiplicatively on `x`. -/
theorem starShift_mul (v : ZMod L × ZMod L) (x y : G) :
    starShift v (x * y) = starShift v x * starShift v y := by
  unfold starShift
  rw [Pi.mulSingle_mul, ← gaugeAct_gaugeAct, AbelianPotts.gaugeAct_eq_mul]

omit [Fintype G] [DecidableEq G] in
theorem starShift_inv (v : ZMod L × ZMod L) (x : G) :
    starShift v x⁻¹ = (starShift v x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← starShift_mul, inv_mul_cancel]
  simp [starShift, gaugeAct_one]

/-- The average over a link is an orthogonal projection. -/
theorem electricMean_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) : IsStarProjection (electricMean G e) :=
  meanTranslation_projection (fun _ ↦ Pi.mulSingle_inv _ _) (fun _ _ ↦ Pi.mulSingle_mul _ _ _)

/-- The average over the gauge transformations at a vertex is an orthogonal projection. -/
theorem starMean_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (v : ZMod L × ZMod L) : IsStarProjection (starMean G v) :=
  meanTranslation_projection (starShift_inv _) (starShift_mul _)

/-- The flatness test is an orthogonal projection. -/
theorem flatTest_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (v : ZMod L × ZMod L) : IsStarProjection (flatTest G v) :=
  labelTest_projection (fun g : TorusLink L L → G ↦ flux (torusPlaquettes L L) g v) 1

/-- The test for the identity on a link is an orthogonal projection. -/
theorem unitTest_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) : IsStarProjection (unitTest G e) :=
  labelTest_projection (fun g : TorusLink L L → G ↦ g e) 1

/-- The average over the link `e` is supported in the ball of radius one about `e`. -/
theorem electricMean_mem (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) :
    electricMean G e ∈ (linkNet G L).region ((linkGeometry L).ball e 1) := by
  refine meanTranslation_mem_supportedOperators fun x e' he' ↦
    Pi.mulSingle_eq_of_ne (M := fun _ : TorusLink L L ↦ G) ?_ x
  rintro rfl
  exact he' ((linkGeometry L).mem_ball.2 (by rw [Geometry.refl]; omega))

/-- The test for the identity on `e` is supported in the ball of radius one about `e`. -/
theorem unitTest_mem (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) :
    unitTest G e ∈ (linkNet G L).region ((linkGeometry L).ball e 1) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ ?_
  rw [h e ((linkGeometry L).mem_ball.2 (by rw [Geometry.refl]; omega))]

/-- The average over the gauge transformations at `v` is supported in the ball of radius one about
the horizontal link based at `v`. -/
theorem starMean_mem (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (v : ZMod L × ZMod L) :
    starMean G v ∈ (linkNet G L).region ((linkGeometry L).ball (v, false) 1) := by
  refine meanTranslation_mem_supportedOperators fun x e he ↦ ?_
  rw [Geometry.mem_ball] at he
  change ¬torusDist v e.1 ≤ 1 at he
  have h1 : (rectangularTorus L L).src e ≠ v := by
    change e.1 ≠ v
    intro h
    simp [h, torusDist, cycleDist_self] at he
  have h2 : (rectangularTorus L L).dst e ≠ v := by
    rintro rfl
    apply he
    obtain ⟨⟨x, y⟩, _ | _⟩ := e <;>
      simp [torusDist, cycleDist_self, cycleDist_add_one_le]
  simp [starShift, gaugeAct, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]

/-- The flatness test at `v` is supported in the ball of radius one about the horizontal link based
at `v`. -/
theorem flatTest_mem (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (v : ZMod L × ZMod L) :
    flatTest G v ∈ (linkNet G L).region ((linkGeometry L).ball (v, false) 1) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ ?_
  have h1 (b : Bool) : g (v, b) = k (v, b) :=
    h _ ((linkGeometry L).mem_ball.2 (by simp [linkGeometry, torusDist, cycleDist_self]))
  have h2 : g ((v.1 + 1, v.2), true) = k ((v.1 + 1, v.2), true) :=
    h _ ((linkGeometry L).mem_ball.2 (by
      simp [linkGeometry, torusDist, cycleDist_self, cycleDist_comm v.1, cycleDist_add_one_le]))
  have h3 : g ((v.1, v.2 + 1), false) = k ((v.1, v.2 + 1), false) :=
    h _ ((linkGeometry L).mem_ball.2 (by
      simp [linkGeometry, torusDist, cycleDist_self, cycleDist_comm v.2, cycleDist_add_one_le]))
  rw [flux_torus, flux_torus, h1, h1, h2, h3]

end LGT.AbelianFields

end
