/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Solutions of an autonomous differential equation in an open set

Let `f` be a vector field on a real Banach space that is continuously differentiable at the points
of an open set `U`. From the Picard–Lindelöf theorem of Mathlib:

* through every point of `U` there is a solution of `x' = f(x)` in `U` on an open interval
  (`ManyBody.exists_hasDerivAt_mem`);
* two solutions in `U` on the same open interval that agree at one time are equal
  (`ManyBody.eqOn_Ioo_of_hasDerivAt`);
* a solution on `(a, b)` with values in a compact subset of `U` extends to a solution in `U` on a
  larger interval `(a, b')` (`ManyBody.exists_extension_of_isCompact`). So a solution that cannot be
  extended beyond the finite time `b` leaves every compact subset of `U`.

The file states no gauge theory and belongs in QICLean.
-/

open Set Filter Topology
open scoped NNReal

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {U : Set E}

/-- **Existence for a short time.** -/
theorem exists_hasDerivAt_mem [CompleteSpace E] (hU : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    {x : E} (hx : x ∈ U) (t₀ : ℝ) : ∃ α : ℝ → E, α t₀ = x ∧ ∃ ε > 0,
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt α (f (α t)) t ∧ α t ∈ U := by
  obtain ⟨α, h0, ε, hε, h⟩ :=
    (hf x hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hc : ContinuousAt α t₀ := (h t₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc.eventually (h0 ▸ hU.mem_nhds hx : ∀ᶠ y in 𝓝 (α t₀), y ∈ U))
  refine ⟨α, h0, min ε η, lt_min hε hη, fun t ht ↦ ⟨h t ?_, h1 t ?_⟩⟩
  · exact ⟨by linarith [ht.1, min_le_left ε η], by linarith [ht.2, min_le_left ε η]⟩
  · rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1, min_le_right ε η], by linarith [ht.2, min_le_right ε η]⟩

/-- **Uniqueness on an interval.** -/
theorem eqOn_Ioo_of_hasDerivAt (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) {α β : ℝ → E}
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (f (α t)) t ∧ α t ∈ U)
    (hβ : ∀ t ∈ Ioo a b, HasDerivAt β (f (β t)) t ∧ β t ∈ U) (h0 : α t₀ = β t₀) :
    EqOn α β (Ioo a b) := by
  have key : ∀ t ∈ Ioo a b, α t = β t → α =ᶠ[𝓝 t] β := fun t ht h ↦ by
    obtain ⟨K, s, hs, hl⟩ := (hf _ (hα t ht).2).exists_lipschitzOnWith
    have hI : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    refine ODE_solution_unique_of_eventually (v := fun _ ↦ f) (s := fun _ ↦ s) (K := K)
      (.of_forall fun _ ↦ hl) ?_ ?_ h
    · filter_upwards [hI, (hα t ht).1.continuousAt.eventually_mem hs] with r hr h1
      exact ⟨(hα r hr).1, h1⟩
    · filter_upwards [hI, (hβ t ht).1.continuousAt.eventually_mem (h ▸ hs)] with r hr h1
      exact ⟨(hβ r hr).1, h1⟩
  have hsub : Ioo a b ⊆ {t | α =ᶠ[𝓝 t] β} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨t₀, ht₀, key t₀ ht₀ h0⟩ ?_
    rintro t ⟨h1, ht⟩
    refine key t ht ?_
    by_contra hne
    have h2 : ∀ᶠ r in 𝓝 t, α r ≠ β r :=
      ((hα t ht).1.continuousAt.sub (hβ t ht).1.continuousAt).eventually_ne (sub_ne_zero.mpr hne)
        |>.mono fun r hr ↦ sub_ne_zero.mp hr
    obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.mp h1 _ h2
    exact hr hr'.self_of_nhds
  exact fun t ht ↦ (hsub ht).self_of_nhds

/-- **Continuation**: a solution on `(a, b)` with values in a compact subset of `U` extends beyond
`b`. -/
theorem exists_extension_of_isCompact [CompleteSpace E] (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) {a b : ℝ} (hab : a < b) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {α : ℝ → E} (hα : ∀ t ∈ Ioo a b, HasDerivAt α (f (α t)) t ∧ α t ∈ K) :
    ∃ b' > b, ∃ β : ℝ → E, EqOn β α (Ioo a b) ∧
      ∀ t ∈ Ioo a b', HasDerivAt β (f (β t)) t ∧ β t ∈ U := by
  -- The solution is Lipschitz, so it has a limit `x` at `b`.
  have hfK : ContinuousOn f K := fun x hx ↦ (hf x (hKU hx)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfK
  have hL : LipschitzOnWith C.toNNReal α (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hα t ht).1.hasDerivWithinAt) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC _ (hα t ht).2).trans (Real.le_coe_toNNReal C)
  have hle : 𝓝[<] b ≤ 𝓟 (Ioo a b) := le_principal_iff.mpr (Ioo_mem_nhdsLT hab)
  have hcau : Cauchy (map α (𝓝[<] b)) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hL.uniformContinuousOn hle
  obtain ⟨x, hx, hlim⟩ := hK.isComplete _ hcau
    (le_principal_iff.mpr (mem_map.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hab) fun t ht ↦ (hα t ht).2)))
  replace hlim : Tendsto α (𝓝[<] b) (𝓝 x) := hlim
  -- Continue with the solution through `x`.
  obtain ⟨γ, hγ0, ε, hε, hγ⟩ := exists_hasDerivAt_mem hU hf (hKU hx) b
  let β : ℝ → E := fun t ↦ if t < b then α t else γ t
  have hβl : ∀ t < b, β t = α t := fun t ht ↦ ite_eq_left ht
  have hβr : ∀ t, b ≤ t → β t = γ t := fun t ht ↦ ite_eq_right ht.not_gt
  have hβb : β b = x := (hβr b le_rfl).trans hγ0
  refine ⟨b + ε, by linarith, β, fun t ht ↦ hβl t ht.2, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t b with h | h | h
  · have h1 : β =ᶠ[𝓝 t] α := (eventually_lt_nhds h).mono hβl
    rw [hβl t h]
    exact ⟨(hα t ⟨ht.1, h⟩).1.congr_of_eventuallyEq h1, hKU (hα t ⟨ht.1, h⟩).2⟩
  · subst h
    rw [hβb]
    refine ⟨?_, hKU hx⟩
    have hr : HasDerivWithinAt β (f x) (Ici t) t := by
      have h1 := (hγ t ⟨by linarith, by linarith⟩).1.hasDerivWithinAt (s := Ici t)
      rw [hγ0] at h1
      exact h1.congr (fun r hr ↦ hβr r hr) (hβr t le_rfl)
    have hd : ∀ r ∈ Ioo a t, HasDerivAt β (f (α r)) r := fun r hr ↦
      (hα r hr).1.congr_of_eventuallyEq ((eventually_lt_nhds hr.2).mono hβl)
    have hl : HasDerivWithinAt β (f x) (Iic t) t := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo a t)
        (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt) ?_ (Ioo_mem_nhdsLT hab) ?_
      · rw [ContinuousWithinAt, hβb]
        refine (hlim.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)).congr' ?_
        exact eventually_nhdsWithin_of_forall fun r hr ↦ (hβl r hr.2).symm
      · refine ((hf x (hKU hx)).continuousAt.tendsto.comp hlim).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with r hr
        exact (hd r hr).deriv.symm
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · have h1 : β =ᶠ[𝓝 t] γ := (eventually_gt_nhds h).mono fun r hr ↦ hβr r (le_of_lt hr)
    have h2 := hγ t ⟨by linarith, ht.2⟩
    rw [hβr t h.le]
    exact ⟨h2.1.congr_of_eventuallyEq h1, h2.2⟩

end ManyBody
