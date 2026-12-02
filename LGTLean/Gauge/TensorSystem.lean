/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.System
import LGTLean.Net.TensorSites
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The gauge system on a tensor product of matter and link spaces

Given a space of matter states for every vertex and a space of link states for every link, the
state space of the lattice is the tensor product of all the matter spaces with all the link
spaces. Operators of one vertex or of one link act on their factor. If the algebras of
operators of the link spaces carry gauge-link structures and those of the matter spaces carry
matter structures, the operators on the state space form a gauge system.

This is how a gauge system is realized on wave functions: every choice of link and matter
realizations gives one, with no condition on dimensions. With link spaces of finitely supported
functions of an integer flux it is the Hilbert-space-free form of a `U(1)` lattice gauge theory;
with link spaces of functions on a finite group it is the finite-dimensional theory.

## Main definitions

* `LGT.GaugeSystem.tensor` — the gauge system of operators on the tensor product of the matter
  and link spaces.
-/

open scoped TensorProduct
open ManyBody

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n 𝕜}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]

/-- **The gauge system on a tensor product of matter and link spaces.** The observables are the
operators on `(⨂ v, MM v) ⊗ (⨂ e, ML e)`; the operators of a vertex or of a link act on their
factor. -/
def GaugeSystem.tensor (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
    (matter : ∀ v, Matter D (Module.End 𝕜 (MM v))) :
    GaugeSystem Λ D (fun e ↦ Module.End 𝕜 (ML e)) (fun v ↦ Module.End 𝕜 (MM v))
      (Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e))) where
  linkEmb e := (Module.End.lTensorAlgHom 𝕜 (⨂[𝕜] e, ML e) (⨂[𝕜] v, MM v)).comp (siteEnd e)
  matterEmb v := (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e)).comp (siteEnd v)
  link := link
  matter := matter
  link_commute _ _ h a b :=
    (commute_siteEnd h a b).map (Module.End.lTensorAlgHom 𝕜 (⨂[𝕜] e, ML e) (⨂[𝕜] v, MM v))
  matter_commute _ _ h a b :=
    (commute_siteEnd h a b).map (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e))
  link_matter_commute e v a b := by
    change LinearMap.lTensor _ (siteEnd e a) ∘ₗ LinearMap.rTensor _ (siteEnd v b) =
      LinearMap.rTensor _ (siteEnd v b) ∘ₗ LinearMap.lTensor _ (siteEnd e a)
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

end LGT
