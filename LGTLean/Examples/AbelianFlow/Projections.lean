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
# The four local projections on the abelian torus

Put the electric mean, flatness test, star mean and link test in the matrix net on links.
Their complements are orthogonal projections of range at most one in the base point metric.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {L : ℕ} [NeZero L] {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Matrices in the configuration basis on all links. -/
abbrev LinkMatrix (G : Type*) (L : ℕ) := Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ

/-- The local net on the links. -/
abbrev linkNet (G : Type*) [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :=
  matrixNet (fun _ : TorusLink L L ↦ G)

/-- The mean over the value on a link. -/
def electricMean (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (e : TorusLink L L) :
    LinkMatrix G L :=
  meanTranslation (fun x : G ↦ Pi.mulSingle e x)

/-- The projection testing flatness at a plaquette. -/
def flatTest (G : Type*) [CommGroup G] [DecidableEq G] (v : ZMod L × ZMod L) :
    LinkMatrix G L :=
  diagonal fun g ↦ if flux (torusPlaquettes L L) g v = 1 then 1 else 0

/-- A gauge transformation at one vertex, applied to the trivial configuration. -/
def starShift (v : ZMod L × ZMod L) (x : G) : TorusLink L L → G :=
  gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) 1

/-- The mean over gauge transformations at a vertex. -/
def starMean (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (v : ZMod L × ZMod L) :
    LinkMatrix G L :=
  meanTranslation (starShift v : G → _)

/-- The projection testing whether the value on a link is the identity. -/
def unitTest (G : Type*) [CommGroup G] [DecidableEq G] (e : TorusLink L L) :
    LinkMatrix G L :=
  diagonal fun g ↦ if g e = 1 then 1 else 0

omit [Fintype G] [DecidableEq G] in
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

theorem electricMean_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) : IsStarProjection (electricMean G e) :=
  meanTranslation_projection (fun _ ↦ Pi.mulSingle_inv _ _) (fun _ _ ↦ Pi.mulSingle_mul _ _ _)

theorem starMean_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (v : ZMod L × ZMod L) : IsStarProjection (starMean G v) :=
  meanTranslation_projection (starShift_inv _) (starShift_mul _)

theorem flatTest_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (v : ZMod L × ZMod L) : IsStarProjection (flatTest G v) :=
  labelTest_projection (fun g : TorusLink L L → G ↦ flux (torusPlaquettes L L) g v) 1

theorem unitTest_projection (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) : IsStarProjection (unitTest G e) :=
  labelTest_projection (fun g : TorusLink L L → G ↦ g e) 1

theorem electricMean_mem (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) :
    electricMean G e ∈ (linkNet G L).region ((linkGeometry L).ball e 1) := by
  refine meanTranslation_mem_supportedOperators fun x e' he' ↦
    Pi.mulSingle_eq_of_ne (M := fun _ : TorusLink L L ↦ G) ?_ x
  rintro rfl
  exact he' ((linkGeometry L).mem_ball.2 (by rw [Geometry.refl]; omega))

theorem unitTest_mem (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (e : TorusLink L L) :
    unitTest G e ∈ (linkNet G L).region ((linkGeometry L).ball e 1) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ ?_
  rw [h e ((linkGeometry L).mem_ball.2 (by rw [Geometry.refl]; omega))]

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
