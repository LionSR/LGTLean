/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.System
import LGTLean.Net.Adiabatic.DiagonalOperator
import LGTLean.Net.CoordinateOperator

/-!
# A gauge system on the square-summable functions of the configuration

Let the link `e` of a lattice have the orthonormal basis `X_e` and the vertex `v` the orthonormal
basis `Y_v`, finite or infinite, such as the integer electric fluxes of a link of a `U(1)` theory.
The gauge system acts on the Hilbert space `ℓ²(Π_e X_e × Π_v Y_v)` of the square-summable functions
of the configuration (`LGT.squareSummableSystem`): the bounded operators of `ℓ²(X_e)` are the
operators of the link `e`, and the operators of the matter act on `ℓ²(Y_v)` through a representation
by bounded operators. The electric energy, a function of the configuration that may be unbounded, is
not an element of the algebra; it is given by its unitary group of phases
(`ManyBody.diagonalFlow`).

For finite bases this is the gauge system on the matrices of the configurations.

## Main definitions

* `LGT.squareSummableSystem` — the gauge system.
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) {X : E → Type*} {Y : V → Type*}
  {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]

/-- The state of the link `e` in a configuration. -/
abbrev linkCoordinate (X : E → Type*) (Y : V → Type*) (e : E) :
    Coordinate ((∀ e, X e) × (∀ v, Y v)) (X e) :=
  (Coordinate.pi X e).fst _

/-- The state of the matter at the vertex `v` in a configuration. -/
abbrev matterCoordinate (X : E → Type*) (Y : V → Type*) (v : V) :
    Coordinate ((∀ e, X e) × (∀ v, Y v)) (Y v) :=
  (Coordinate.pi Y v).snd _

/-- **The gauge system on the square-summable functions of the configuration**, for links on
`ℓ²(X_e)` and matter that acts on `ℓ²(Y_v)` by bounded operators. -/
def squareSummableSystem (link : ∀ e, GaugeLink D (ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)))
    (matter : ∀ v, Matter D (AM v)) (rep : ∀ v, AM v →ₐ[ℂ] (ℓ²(Y v, ℂ) →L[ℂ] ℓ²(Y v, ℂ))) :
    GaugeSystem Λ D (fun e ↦ ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)) AM
      (ℓ²((∀ e, X e) × (∀ v, Y v), ℂ) →L[ℂ] ℓ²((∀ e, X e) × (∀ v, Y v), ℂ)) where
  linkEmb e := (linkCoordinate X Y e).op.toAlgHom
  matterEmb v := (matterCoordinate X Y v).op.toAlgHom.comp (rep v)
  link := link
  matter := matter
  link_commute _ _ h a b := Coordinate.commute_op _ ((Coordinate.independent_pi X h).fst _) a b
  matter_commute _ _ h _ _ := Coordinate.commute_op _ ((Coordinate.independent_pi Y h).snd _) _ _
  link_matter_commute _ _ a _ := Coordinate.commute_op _ (Coordinate.independent_fst_snd _ _) a _

variable {Λ} {link : ∀ e, GaugeLink D (ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ))}
  {matter : ∀ v, Matter D (AM v)} {rep : ∀ v, AM v →ₐ[ℂ] (ℓ²(Y v, ℂ) →L[ℂ] ℓ²(Y v, ℂ))}

theorem squareSummableSystem_linkEmb (e : E) (K : ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)) :
    (squareSummableSystem Λ link matter rep).linkEmb e K = (linkCoordinate X Y e).op K := rfl

theorem squareSummableSystem_matterEmb (v : V) (a : AM v) :
    (squareSummableSystem Λ link matter rep).matterEmb v a =
      (matterCoordinate X Y v).op (rep v a) := rfl

end LGT
