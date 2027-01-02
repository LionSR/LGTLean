/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.Clustering
import LGTLean.Net.ExtremalStates
import LGTLean.Net.StatesProjection

/-!
# The two phases at the transition are extremal translation invariant states

The theory in two fields of a finite group on the links of `ℤ^d`, `d ≥ 2`
(`LGT.GroupLattice.latticeDynamics`).

* `LGT.GroupLattice.Clusters.mem_extremePoints`: a translation invariant state with exponentially
  decaying correlations is an extreme point of the set of the translation invariant states.
* `LGT.Hypercubic.exists_clusters`: a limit of ground states of tori with the gap `g` has
  exponentially decaying correlations, with constants that depend on `d`, `g`, `b` and `J` only.
* `LGT.Hypercubic.IsTransition.exists_two_extremal_states`: **at the field `c` of the transition
  there are two different translation invariant ground states of `ℤ^d` with exponentially decaying
  correlations, each extremal among the translation invariant states.** In one of them every
  link has a value other than one with a probability near one, in the other near zero.
* `LGT.Hypercubic.IsTransition.exists_extremal_state`: for every other field there is a state with
  these properties.

At `c` itself the tori are not used: the gap there is exponentially small in `L^d`
(`LGTLean/Examples/CubeSplitting.lean`). The two states are limits for fields `h_n → c` from below
and from above.

**What is not proved.** That the states are pure, that is, extremal among all states, and that every
translation invariant ground state at `c` is a mixture of these two.
-/

open Finset Filter Topology Function ManyBody
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT.GroupLattice

variable {d : ℕ} {G : Type*}

theorem norm_translate_le (z : Fin d → ℤ) (X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G) :
    ‖translate G z X‖ ≤ ‖X‖ := by
  change ‖relabelOperator (linkTranslation z) X.val‖ ≤ ‖X.val‖
  unfold relabelOperator
  have h1 := (embedL2 (configRelabel G (linkTranslation (d := d) z))).norm_toContinuousLinearMap_le
  have h2 : ‖ContinuousLinearMap.adjoint
      (embedL2 (configRelabel G (linkTranslation (d := d) z))).toContinuousLinearMap‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  calc _ ≤ 1 * (‖X.val‖ * 1) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr))
    _ = _ := by ring

/-- The distance of two translated sets of links. -/
theorem le_size_translate {Z : Finset ((Fin d → ℤ) × Fin d)} {r : ℕ} {u v : Fin d → ℤ}
    (h : 2 * r + 2 * (Z.sup fun y ↦ size y.1) ≤ size (v - u)) :
    ∀ y ∈ Z.map (linkTranslation u).toEmbedding, ∀ z ∈ Z.map (linkTranslation v).toEmbedding,
      2 * r ≤ size (z.1 - y.1) := by
  intro y' hy' z' hz'
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hy'
  obtain ⟨z, hz, rfl⟩ := mem_map.1 hz'
  have h1 : size y.1 ≤ Z.sup fun y ↦ size y.1 :=
    Finset.le_sup (f := fun y : (Fin d → ℤ) × Fin d ↦ size y.1) hy
  have h2 : size z.1 ≤ Z.sup fun y ↦ size y.1 :=
    Finset.le_sup (f := fun y : (Fin d → ℤ) × Fin d ↦ size y.1) hz
  have h3 := size_le_add (v - u) (y.1 - z.1)
  have h4 : size (y.1 - z.1) ≤ size y.1 + size z.1 := by
    unfold size
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [Pi.sub_apply]
    omega
  have h5 : ((linkTranslation v).toEmbedding z).1 - ((linkTranslation u).toEmbedding y).1 =
      v - u - (y.1 - z.1) := by
    change z.1 + v - (y.1 + u) = _
    abel
  rw [h5]
  omega

/-- **Exponential clustering makes a translation invariant state extremal** among the translation
invariant states. -/
theorem Clusters.mem_extremePoints (hd : 0 < d) {C κ : ℝ} (hκ : 0 < κ)
    {ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ} (H : Clusters C κ ω)
    (hω : IsState ω) (ht : ∀ z X, ω (translate G z X) = ω X) :
    ω ∈ Set.extremePoints ℝ {ρ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ |
      IsState ρ ∧ ∀ z X, ρ (translate G z X) = ρ X} := by
  refine hω.mem_extremePoints ht (S := {X | ∃ S₀, X.val ∈ (configNet _ G).region S₀})
    (fun X ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_) fun X ⟨Z, hX⟩ ↦ ?_
  · obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
    exact ⟨Y, ⟨S₀, hY⟩, by rwa [dist_eq_norm]⟩
  refine ⟨‖ω‖ * (‖X‖ * ‖X‖) + ‖conj (ω X) * ω X‖, fun ε hε ↦ ?_⟩
  -- a distance at which the correlations are small
  have hlim : Tendsto (fun r : ℕ ↦ |C| * (#Z + 1) * ‖X‖ * ‖X‖ * Real.exp (-κ * r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ ↦ Real.exp (-κ * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hκ))
    simpa using h1.const_mul (|C| * (#Z + 1) * ‖X‖ * ‖X‖)
  obtain ⟨r, hr, hr1⟩ := ((hlim.eventually_le_const hε).and (eventually_ge_atTop 1)).exists
  set s : ℕ := 2 * r + 2 * Z.sup fun y ↦ size y.1 with hs
  set z : ℕ → Fin d → ℤ := fun n ↦ Pi.single ⟨0, hd⟩ ((n * s : ℕ) : ℤ) with hz
  have hdist : ∀ m n, m ≠ n → s ≤ size (z n - z m) := fun m n hmn ↦ by
    have h1 : z n - z m = Pi.single ⟨0, hd⟩ (((n : ℤ) - m) * s) := by
      simp only [hz, ← Pi.single_sub]
      push_cast
      rw [sub_mul]
    rw [h1, size, sum_eq_single ⟨0, hd⟩ (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj]; rfl)
      (fun h ↦ absurd (mem_univ _) h), Pi.single_eq_same, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨z, fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    have h1 := norm_translate_le (z n) X
    gcongr
  · have h1 := H hr1 (le_size_translate (hdist m n hmn))
      (B := star (translate G (z m) X)) (X := translate G (z n) X)
      (star_mem_configNet_region (relabelOperator_mem _ hX)) (relabelOperator_mem _ hX)
    rw [hω.map_star, ht, ht, norm_star, card_map] at h1
    refine h1.trans (le_trans ?_ hr)
    have h2 := norm_translate_le (z n) X
    have h3 := norm_translate_le (z m) X
    have h4 := le_abs_self C
    gcongr

end LGT.GroupLattice

namespace LGT.Hypercubic

open GroupLattice

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **Limits of ground states of tori with the gap `g`** have exponentially decaying
correlations. -/
theorem exists_clusters (hd : 0 < d) (b J : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {a : ℝ}
      {ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ}, IsGappedLimit d a b J g ω →
        Clusters C κ ω := by
  obtain ⟨C, κ, hC, hκ, hcl⟩ := exists_clustering_limit (d := d) hd hg
    (by positivity : 0 < |b| + |J| + 1)
  refine ⟨C, κ, hC, hκ, fun {a ω} ⟨_, h, L, _, E₀, f, hL, hn, hf, hgap, hω⟩ ↦ ?_⟩
  exact hcl (by linarith [abs_nonneg J]) (by linarith [abs_nonneg b]) hL hn hf
    (.of_forall hgap) hω

/-- **Two extremal translation invariant ground states at the transition.** -/
theorem IsTransition.exists_two_extremal_states (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
      ManyBody.IsGroundState (latticeDynamics d G a b J c) ω₁ ∧
      ManyBody.IsGroundState (latticeDynamics d G a b J c) ω₂ ∧
      (∀ l, 1 - d * ε ≤ (ω₁ (nonunit G l)).re ∧ (ω₂ (nonunit G l)).re ≤ d * ε) ∧
      (2 * (d * ε) < 1 → ω₁ ≠ ω₂) ∧ (∃ C κ, 0 < κ ∧ Clusters C κ ω₁ ∧ Clusters C κ ω₂) ∧
      ∀ ω ∈ ({ω₁, ω₂} : Set _), ω ∈ Set.extremePoints ℝ
        {ρ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ |
          IsState ρ ∧ ∀ z X, ρ (translate G z X) = ρ X} := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, κ, -, hκ, hcl⟩ := exists_clusters (G := G) hd0 b J hg
  obtain ⟨ω₁, ω₂, h1, h2, ht, hl, -, hne, hg1, hg2⟩ := H.exists_two_limits hd ha hb hJ
  refine ⟨ω₁, ω₂, h1, h2, hl, hne, ⟨C, κ, hκ, hcl hg1, hcl hg2⟩, ?_⟩
  rintro ω (rfl | rfl)
  · exact Clusters.mem_extremePoints hd0 hκ (hcl hg1) h1.toIsState fun z X ↦ (ht z X).1
  · exact Clusters.mem_extremePoints hd0 hκ (hcl hg2) h2.toIsState fun z X ↦ (ht z X).2

/-- **An extremal translation invariant ground state away from the transition.** -/
theorem IsTransition.exists_extremal_state (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c h : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g)
    (hh : 0 ≤ h) (hne : h ≠ c) :
    ∃ ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
      ManyBody.IsGroundState (latticeDynamics d G a b J h) ω ∧
      (∃ C κ, 0 < κ ∧ Clusters C κ ω) ∧ ω ∈ Set.extremePoints ℝ
        {ρ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ |
          IsState ρ ∧ ∀ z X, ρ (translate G z X) = ρ X} := by
  obtain ⟨C, κ, -, hκ, hst⟩ := H.exists_clustering_state hd ha hb hJ hg
  obtain ⟨ω, h1, ht, h2⟩ := hst h hh hne
  exact ⟨ω, h1, ⟨C, κ, hκ, h2⟩, Clusters.mem_extremePoints (by omega) hκ h2 h1.toIsState ht⟩

end LGT.Hypercubic

end
