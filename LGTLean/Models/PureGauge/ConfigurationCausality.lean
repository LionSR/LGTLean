/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.ConfigurationSupport
import LGTLean.Net.SpectralFlow.Causality

/-!
# The light cone from forward propagation of link generators

A test on translations and a separating diagonal suffices to bound the inverse
propagation of every many-link observable, without assumptions on a circuit decomposition.
-/

open Matrix ManyBody ManyBody.SpectralFlow Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

variable {G V : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
  {U : Matrix (V → G) (V → G) ℂ} {m r : ℕ} {D : ℝ} {g : Geometry V D m}

/-- **Forward tests imply the full backwards support bound.** -/
theorem hasCausalRadius_of_generators (hU : U ∈ unitary _) {f : G → ℂ}
    (hf : Function.Injective f)
    (hd : ∀ v, U * (diagonal fun x ↦ f (x v)) * star U ∈
      supportedOperators (fun _ : V ↦ G) (g.ball v r))
    (ht : ∀ v, ∀ a : G, U * regularRep ℂ (V → G) (Pi.mulSingle v a) * star U ∈
      supportedOperators (fun _ : V ↦ G) (g.ball v r)) :
    HasCausalRadius (fun _ : V ↦ G) g r U := by
  intro S A hA
  have hl (v : V) (hv : v ∉ S.biUnion fun w ↦ g.ball w r) (B : Matrix (V → G) (V → G) ℂ)
      (hB : U * B * star U ∈ supportedOperators (fun _ : V ↦ G) (g.ball v r)) :
      Commute (star U * A * U) B := by
    have he : Disjoint (g.ball v r) S := by
      refine disjoint_left.2 fun w hw hw' ↦ hv (mem_biUnion.2 ⟨w, hw', ?_⟩)
      rw [g.mem_ball, g.symm]
      exact g.mem_ball.1 hw
    have hc := commute_of_mem_supportedOperators_of_disjoint hB hA he
    have h1 : ‖⁅B, star U * A * U⁆‖ = 0 := by
      rw [← norm_lie_conjugate hU, Ring.lie_def, hc.eq, sub_self, norm_zero]
    rw [norm_eq_zero, Ring.lie_def, sub_eq_zero] at h1
    exact h1.symm
  exact mem_supportedOperators_of_commuting hf (fun v hv ↦ hl v hv _ (hd v))
    (fun v hv a ↦ hl v hv _ (ht v a))

end LGT.GroupElement

end
