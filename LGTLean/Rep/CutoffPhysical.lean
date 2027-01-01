/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Net.CutoffHeight
import LGTLean.Rep.Basic

/-!
# Cutoffs of the links and the gauge-invariant states

A cutoff of the state spaces of the links by the eigenvalues of gauge-invariant operators of the
links, for instance of the electric energies, commutes with the gauge transformations. So it maps
the gauge-invariant states to gauge-invariant states, for any matter and any static charges.

## Main statements

* `LGT.GaugeSystem.linkEmb_mem_physical`: a gauge-invariant operator of a link preserves the
  gauge-invariant states.
* `LGT.GaugeSystem.cutoffEnd_mem_physical`: so does the projection onto the states in which the
  label of every link satisfies a condition on the eigenvalue of such an operator.
-/

open ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n ℂ} {ML : E → Type*} {MM : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- A gauge-invariant operator of a link preserves the gauge-invariant states. -/
theorem linkEmb_mem_physical [Fintype V] [Fintype E] {e : E} {A : Module.End ℂ (ML e)}
    (hA : A ∈ (link e).invariants) :
    ∀ x ∈ (GaugeSystem.tensor Λ link matter).physical,
      (GaugeSystem.tensor Λ link matter).linkEmb e A x ∈
        (GaugeSystem.tensor Λ link matter).physical := by
  intro x hx
  rw [GaugeSystem.mem_physical_iff] at hx ⊢
  intro g
  have h1 := (GaugeSystem.tensor Λ link matter).conj_gauge_linkEmb_of_mem_invariants g e hA
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
  have h2 := LinearMap.congr_fun h1 x
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hx] at h2

/-- **A cutoff of the links by gauge-invariant labels preserves the gauge-invariant states.** -/
theorem cutoffEnd_mem_physical [Fintype V] [Fintype E] {κL : E → Type*} {κM : V → Type*}
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))
    {A : ∀ e, Module.End ℂ (ML e)} (hA : ∀ e, A e ∈ (link e).invariants) {ev : ∀ e, κL e → ℝ}
    (hev : ∀ e k, A e (bL e k) = (ev e k : ℂ) • bL e k) (q : ∀ _ : E, ℝ → Prop)
    [DecidablePred fun k : (∀ v, κM v) × (∀ e, κL e) ↦ ∀ e, q e (ev e (k.2 e))] :
    ∀ x ∈ (GaugeSystem.tensor Λ link matter).physical,
      cutoffEnd (productBasis bM bL) (fun k ↦ ∀ e, q e (ev e (k.2 e))) x ∈
        (GaugeSystem.tensor Λ link matter).physical := by
  refine cutoffEnd_forall_mem_of_diagonal (b := productBasis bM bL)
    (D := fun e ↦ (GaugeSystem.tensor Λ link matter).linkEmb e (A e))
    (ω := fun e k ↦ ev e (k.2 e)) (fun e k ↦ ?_)
    (fun e ↦ linkEmb_mem_physical Λ link matter (hA e)) q
  rw [productBasis_apply]
  exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ _ _ e _ _ _ (hev e (k.2 e))

end GaugeSystem

end LGT

end
