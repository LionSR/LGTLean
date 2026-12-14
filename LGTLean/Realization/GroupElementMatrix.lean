/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SystemMap
import LGTLean.Realization.GroupElementWilson
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The gauge system of a finite group on configuration matrices

For a finite group `G`, finitely many links in the group-element basis and finite-dimensional
matter spaces with bases indexed by `XM v`, the state space
`(⨂ v, 𝕜^{XM v}) ⊗ (⨂ e, 𝕜^G)` of `LGT.GroupElement.system` has the product basis of the
configurations `(g, m)`: a group element `g e` on every link and a basis state `m v` at every
vertex. Its operators are therefore the matrices indexed by these configurations, and the gauge
system transported along `LinearMap.toMatrixAlgEquiv` (`LGT.GaugeSystem.map`) is a gauge system of
matrices, in which the matrix exponential and the operator norm are available. It is the same
gauge system written in a basis; it has the same link and matter structures.

In this basis the operators of a link that are diagonal in the group-element basis are diagonal
matrices: `diagEnd f` on the link `e` is the diagonal matrix of `(g, m) ↦ f (g e)`. In particular
the projection `|g⟩⟨g|` of the link `e` is the diagonal matrix of the configurations with `g`
on `e`, the group-element basis of arXiv:1607.08121, `Ujmndef`, lines 227–231.

## Main definitions

* `LGT.GroupElement.configBasis` — the product basis, indexed by the configurations of the links
  and of the matter.
* `LGT.GroupElement.matrixSystem` — the gauge system on the matrices of the configurations.

## Main results

* `LGT.GroupElement.matrixSystem_linkEmb_diagEnd` — an operator diagonal in the group-element
  basis of a link is a diagonal matrix.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {XM : V → Type*} [∀ v, Fintype (XM v)]
  [∀ v, DecidableEq (XM v)]

variable (𝕜 G E XM) in
/-- **The product basis of the configurations**: the product basis state of the configuration
`(g, m)`, with `g e` the group element on the link `e` and `m v` the state at the vertex `v`. -/
def configBasis :
    Module.Basis ((E → G) × (∀ v, XM v)) 𝕜 ((⨂[𝕜] v, (XM v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :=
  (tensorBasisBasis 𝕜 XM fun _ : E ↦ G).reindex (Equiv.prodComm _ _)

omit [Group G] [Fintype G] [DecidableEq G] [DecidableEq V] [DecidableEq E] [∀ v, Fintype (XM v)]
  [∀ v, DecidableEq (XM v)] in
theorem configBasis_apply (q : (E → G) × (∀ v, XM v)) :
    configBasis 𝕜 G E XM q = tensorBasis 𝕜 q.2 q.1 := by
  simp [configBasis, Module.Basis.reindex_apply]

variable (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- **The gauge system on the matrices of the configurations**: the gauge system
`LGT.GroupElement.system` with links in the group-element basis and the given matter, written as
matrices in the product basis of the configurations. -/
def matrixSystem :
    GaugeSystem Λ D (fun _ : E ↦ Module.End 𝕜 (G →₀ 𝕜)) (fun v ↦ Module.End 𝕜 (XM v →₀ 𝕜))
      (Matrix ((E → G) × (∀ v, XM v)) ((E → G) × (∀ v, XM v)) 𝕜) :=
  (system Λ matter).map (LinearMap.toMatrixAlgEquiv (configBasis 𝕜 G E XM)).toAlgHom

/-- **An operator diagonal in the group-element basis of a link is a diagonal matrix**: the
operator `diagEnd f` of the link `e` is the diagonal matrix of `(g, m) ↦ f (g e)`. -/
theorem matrixSystem_linkEmb_diagEnd (e : E) (f : G → 𝕜) :
    (matrixSystem Λ matter).linkEmb e (diagEnd f) = Matrix.diagonal fun q ↦ f (q.1 e) := by
  ext q q'
  have h : (system Λ matter).linkEmb e (diagEnd f) (configBasis 𝕜 G E XM q') =
      f (q'.1 e) • configBasis 𝕜 G E XM q' := by
    rw [configBasis_apply, diagLink_tensorBasis]
  change LinearMap.toMatrixAlgEquiv (configBasis 𝕜 G E XM)
    ((system Λ matter).linkEmb e (diagEnd f)) q q' = _
  rw [LinearMap.toMatrixAlgEquiv_apply, h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hq : q = q'
  · subst hq
    simp
  · simp [hq, Ne.symm hq]

end GroupElement

end LGT
