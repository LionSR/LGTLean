/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.ConfigurationSupport
import LGTLean.Net.SpectralFlow.Causality

/-!
# A bound on propagation from the evolution of single-link observables

Setting: a finite group `G`, a finite set `V` of links with a distance in `ℕ` whose balls of radius
`s` have at most `D (1 + s)^m` points (`Geometry V D m`), and a unitary matrix `U` on the functions
of the configurations `V → G`. It has *causal radius* `r` (`HasCausalRadius`) if for every region
`S` and every `A` supported in `S` the operator `U* A U` is supported in the points at distance at
most `r` from `S`.

The file proves that it suffices to know the opposite evolution `A ↦ U A U*` of a few observables
of single links: the multiplication by `f(g_v)`, for one injective function `f : G → ℂ`, and the
translations of `g_v` by the elements of `G`. If for every link `v` they are mapped into the ball
of radius `r` about `v`, then `U` has causal radius `r`.

*Idea of the proof.* Let `A` be supported in `S` and let `v` have distance more than `r` from `S`.
Then `A` commutes with the images under `U · U*` of the observables of `v`, so `U* A U` commutes
with these observables, and the criterion `LGT.GroupElement.mem_supportedOperators_of_commuting`
applies.

## Main results

* `LGT.GroupElement.hasCausalRadius_of_generators`
-/

open Matrix ManyBody ManyBody.SpectralFlow Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

variable {G V : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
  {U : Matrix (V → G) (V → G) ℂ} {m r : ℕ} {D : ℝ} {g : Geometry V D m}

/-- **Causal radius from single-link observables.** Let `U` be unitary and `f : G → ℂ` injective.
If for every link `v` the operators `U f(g_v) U*` and `U λ_v(a) U*`, with `λ_v(a)` the translation
of the coordinate `v` by `a ∈ G`, are supported in the ball of radius `r` about `v`, then `U* A U`
is supported within distance `r` of `S` for every region `S` and every `A` supported in `S`. -/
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
