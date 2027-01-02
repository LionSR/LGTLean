/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.Clustering
import LGTLean.Net.LimitGap

/-!
# Two pure ground states with a gap at the transition

The theory in two fields of a finite group on the links of `ℤ^d`, `d ≥ 2`
(`LGT.GroupLattice.latticeDynamics`), and a transition at the field `c` with the gap `g` on both
sides (`LGT.Hypercubic.IsTransition`).

* `LGT.Hypercubic.IsGappedLimit.hasGap_and_pure`: a limit of ground states of tori with the gap
  `g > 0` has the gap `g` for the dynamics of `ℤ^d`, and it is a pure state.
* `LGT.Hypercubic.exists_clusters`: it has exponentially decaying correlations, with constants that
  depend on `d`, `g`, `b` and `J` only.
* `LGT.Hypercubic.IsTransition.exists_pure_phases`: **at the field `c` the dynamics of `ℤ^d` has
  two different translation invariant ground states, both pure, with the gap `g` and with
  exponentially decaying correlations.** In the first one every link has a value other than one
  with a probability near one, in the second near zero. For every other field `h ≥ 0` there is a
  pure state with the same gap and the same rate of decay.

The tori at the field `c` itself are not used. There the two lowest levels are exponentially close
in `L^d` (`LGTLean/Examples/CubeSplitting.lean`), and the lowest state contains both phases. The two
states are limits for fields `h_n → c` from below and from above, where the tori have the gap `g`.

**What is not proved.** That these are the only ground states at `c`, or the only translation
invariant ones, and that there is only one for every other field.
-/

open Finset Filter Topology Function ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement GroupLattice
open Z2 (torusShift)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **The gap of the limit state**, and its purity. -/
theorem IsGappedLimit.hasGap_and_pure {a b J h₀ g : ℝ}
    {ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ}
    (H : IsGappedLimit d a b J h₀ g ω) (hg : 0 < g) (hω : IsState ω) :
    ManyBody.HasGap (latticeDynamics d G a b J h₀) ω g ∧
      ω ∈ Set.extremePoints ℝ
        {ρ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ | IsState ρ} := by
  obtain ⟨hd, h, L, _, E₀, f, hh, hL, hn, hf, hgap, hlim⟩ := H
  obtain ⟨M, hM⟩ := hh.abs.bddAbove_range
  have hM' : ∀ n, |h n| ≤ M := fun n ↦ hM ⟨n, rfl⟩
  set w := fun n ↦ (torusPlacement G hd (L n)).link with hw
  have hconv := convergesTermwise (G := G) hd a b J hh hM' hL
  have hp : ∀ n, ∀ p, ((shiftSystem d (torusShift (L n))).plaq p).2.links.Nonempty := fun n p ↦ by
    rw [links_plaq]
    exact insert_nonempty _ _
  have hv : ∀ n, ∀ v, ((shiftSystem d (torusShift (L n))).linksAt v).Nonempty := fun n v ↦
    ⟨(v, ⟨0, hd⟩), mem_shiftStar.2 (.inl rfl)⟩
  have htot := fun n F ↦ (torusPlacement G hd (L n)).totalOn_potential (hv n) (hp n) a b J (h n) F
  have h1 := fun n ↦ (norm_placed (w := w n) (f n)).trans (hn n)
  have h2 : ∀ n, Potential.totalOn (univ.map (w n))
      ((shiftSystem d (torusShift (L n))).potential G a b J (h n)) (placed (w n) fun g ↦ f n g) =
        (E₀ n : ℂ) • placed (w n) fun g ↦ f n g := fun n ↦ by
    rw [htot, ← placed_smul]
    refine congrArg _ (funext fun g ↦ ?_)
    exact congrArg (fun F : EuclideanSpace ℂ _ ↦ F g) (hf n).energy
  have h3 : ∀ n, ∀ x ∈ placedSpace G (w n), Potential.totalOn (univ.map (w n))
      ((shiftSystem d (torusShift (L n))).potential G a b J (h n)) x ∈ placedSpace G (w n) :=
    fun n x hx ↦ by
      obtain ⟨F, rfl⟩ := exists_of_mem_placedSpace hx
      rw [htot]
      exact placed_mem _
  have h4 : ∀ n, ∀ x ∈ placedSpace G (w n), ⟪placed (w n) fun g ↦ f n g, x⟫_ℂ = 0 →
      (E₀ n + g) * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (univ.map (w n))
        ((shiftSystem d (torusShift (L n))).potential G a b J (h n)) x⟫_ℂ).re := fun n x hx h5 ↦ by
    obtain ⟨F, rfl⟩ := exists_of_mem_placedSpace hx
    rw [inner_placed] at h5
    rw [htot, norm_placed, inner_placed]
    exact (hgap n).le_of_isLowest hg (hf n) h5
  have h5 : ∀ S₀, ∀ᶠ n in atTop, ∀ X ∈ (configNet _ G).region S₀,
      X (placed (w n) fun g ↦ f n g) ∈ placedSpace G (w n) := fun S₀ ↦ by
    filter_upwards [hconv.ball_subset (S₀.sup fun e ↦ size e.1)] with n hn X hX
    exact apply_placed_mem (fun e he ↦ hn e (Finset.le_sup (f := fun e ↦ size e.1) he)) hX _
  exact ⟨hconv.hasGap h1 h2 h3 h4 h5 hlim, hconv.mem_extremePoints hg h1 h2 h3 h4 h5 hlim hω⟩

/-- **Limits of ground states of tori with the gap `g`** have exponentially decaying
correlations. -/
theorem exists_clusters (hd : 0 < d) (b J : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {a h₀ : ℝ}
      {ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ}, IsGappedLimit d a b J h₀ g ω →
        Clusters C κ ω := by
  obtain ⟨C, κ, hC, hκ, hcl⟩ := exists_clustering_limit (d := d) hd hg
    (by positivity : 0 < |b| + |J| + 1)
  refine ⟨C, κ, hC, hκ, fun {a h₀ ω} ⟨_, h, L, _, E₀, f, _, hL, hn, hf, hgap, hω⟩ ↦ ?_⟩
  exact hcl (by linarith [abs_nonneg J]) (by linarith [abs_nonneg b]) hL hn hf
    (.of_forall hgap) hω

/-- **A pure translation invariant ground state with the gap `g`** and with exponentially decaying
correlations. -/
structure IsPurePhase (d : ℕ) (a b J h g C κ : ℝ)
    (ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ) : Prop where
  /-- It is a ground state. -/
  isGroundState : ManyBody.IsGroundState (latticeDynamics d G a b J h) ω
  /-- It is invariant under the translations. -/
  translate : ∀ z X, ω (translate G z X) = ω X
  /-- It is pure. -/
  pure : ω ∈ Set.extremePoints ℝ
    {ρ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ | IsState ρ}
  /-- It has the gap `g`. -/
  hasGap : ManyBody.HasGap (latticeDynamics d G a b J h) ω g
  /-- The correlations decay exponentially. -/
  clusters : Clusters C κ ω

/-- **Pure phases at every field.** At the field `c` of the transition there are two different ones,
and there is one at every other field, all with the same gap and the same constants. -/
theorem IsTransition.exists_pure_phases (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      (∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
        IsPurePhase d a b J c g C κ ω₁ ∧ IsPurePhase d a b J c g C κ ω₂ ∧
        (∀ l, 1 - d * ε ≤ (ω₁ (nonunit G l)).re ∧ (ω₂ (nonunit G l)).re ≤ d * ε) ∧
        (∀ p, 1 - Fintype.card (Plane d) * ε ≤ (ω₁ (GroupLattice.excited G p)).re ∧
          (ω₂ (GroupLattice.excited G p)).re ≤ Fintype.card (Plane d) * ε) ∧
        (2 * (d * ε) < 1 → ω₁ ≠ ω₂)) ∧
      ∀ h, 0 ≤ h → h ≠ c → ∃ ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
        IsPurePhase d a b J h g C κ ω := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, κ, hC, hκ, hcl⟩ := exists_clusters (G := G) hd0 b J hg
  refine ⟨C, κ, hC, hκ, ?_, fun h hh hne ↦ ?_⟩
  · obtain ⟨ω₁, ω₂, h1, h2, ht, hl, hp, hne, hg1, hg2⟩ := H.exists_two_limits hd ha hb hJ
    obtain ⟨g1, p1⟩ := hg1.hasGap_and_pure hg h1.toIsState
    obtain ⟨g2, p2⟩ := hg2.hasGap_and_pure hg h2.toIsState
    exact ⟨ω₁, ω₂, ⟨h1, fun z X ↦ (ht z X).1, p1, g1, hcl hg1⟩,
      ⟨h2, fun z X ↦ (ht z X).2, p2, g2, hcl hg2⟩, hl, hp, hne⟩
  · obtain ⟨L₀, hL₀⟩ := H.hasGap h hh hne
    obtain ⟨L, _, E₀, f, hL, he, hn, hf, -⟩ := exists_even_tori (G := G) (d := d) ha hb hJ
      (h := fun _ ↦ h) (fun _ ↦ hh) (fun _ ↦ L₀) (P := fun _ _ _ _ ↦ True)
      fun n ↦ .of_forall fun _ _ _ _ _ ↦ trivial
    obtain ⟨σ, ω, hσ, hω, hgs, ht⟩ := exists_limitState hd0 ha hb hJ (h := fun _ ↦ h) (fun _ ↦ hh)
      tendsto_const_nhds hL hn hf
    have hgl : IsGappedLimit d a b J h g ω := ⟨hd0, fun _ ↦ h, fun n ↦ L (σ n),
      fun _ ↦ inferInstance, _, fun n ↦ f (σ n), tendsto_const_nhds, hL.comp hσ.tendsto_atTop,
      fun n ↦ hn _, fun n ↦ hf _, fun n ↦ hasGap_of_even hL₀ (he _), hω⟩
    obtain ⟨g1, p1⟩ := hgl.hasGap_and_pure hg hgs.toIsState
    exact ⟨ω, hgs, ht, p1, g1, hcl hgl⟩

end LGT.Hypercubic

end
