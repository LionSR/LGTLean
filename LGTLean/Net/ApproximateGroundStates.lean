/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.State
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Limits of states that are nearly ground states

Let `τ_t` be a strongly continuous group of isometries of a C*-algebra, and let `ρ_n` be states that
satisfy the conditions of a ground state up to errors that vanish for `n → ∞`, for every element and
every filter (`ManyBody.IsApproximateGroundState`).

`ManyBody.IsApproximateGroundState.exists_isGroundState`: **then the states `ρ_n` have a limit along
an ultrafilter of indices that contains all sets `{n ≥ N}`, and every such limit is a ground
state.** In particular every bound that the means of an element satisfy for large `n` holds for the
limit.

The algebra need not be separable. So in general no subsequence converges, and dominated convergence
cannot be applied along the ultrafilter. Instead `∫ f(t) ω(X* τ_t(X)) dt` is the value of `ω` at the
one element `X* ∫ f(t) τ_t(X) dt`.

**What is not proved.** A limit of this kind need not be given by density matrices on the finite
regions.
-/

open Filter Topology MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace ManyBody

variable {𝒬 : Type*} [NormedRing 𝒬] [NormedAlgebra ℂ 𝒬] [StarRing 𝒬]

/-- **States that are nearly ground states** of the group `τ`, with errors that vanish for
`n → ∞`. -/
structure IsApproximateGroundState (τ : ℝ → 𝒬 → 𝒬) (ρ : ℕ → 𝒬 →L[ℂ] ℂ) : Prop where
  isState : ∀ n, IsState (ρ n)
  norm_le : ∀ n, ‖ρ n‖ ≤ 1
  invariant : ∀ t X, Tendsto (fun n ↦ ρ n (τ t X) - ρ n X) atTop (𝓝 0)
  integral : ∀ (X : 𝒬) (f : ℝ → ℂ), Integrable f →
    (∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) →
      Tendsto (fun n ↦ ∫ t, f t * ρ n (star X * τ t X)) atTop (𝓝 0)

omit [StarRing 𝒬] in
/-- Functionals of norm at most one converge along every ultrafilter. -/
theorem exists_forall_tendsto_ultrafilter {I : Type*} {ρ : I → 𝒬 →L[ℂ] ℂ} (h : ∀ i, ‖ρ i‖ ≤ 1)
    (U : Ultrafilter I) : ∃ ω : 𝒬 →L[ℂ] ℂ, ∀ X, Tendsto (fun i ↦ ρ i X) U (𝓝 (ω X)) := by
  have h1 := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := 𝒬) 0 1
  obtain ⟨ω, -, hω⟩ := h1.ultrafilter_le_nhds (U.map fun i ↦ StrongDual.toWeakDual (ρ i)) (by
    rw [le_principal_iff]
    refine Ultrafilter.mem_coe.2 (Ultrafilter.mem_map.2 (univ_mem' fun i ↦ ?_))
    simpa using h i)
  refine ⟨WeakDual.toStrongDual ω, fun X ↦ ?_⟩
  exact ((WeakDual.continuous_eval continuous_id X).tendsto ω).comp hω

variable [CompleteSpace 𝒬] {τ : ℝ → 𝒬 → 𝒬} {ρ : ℕ → 𝒬 →L[ℂ] ℂ}

/-- **A limit of states that are nearly ground states is a ground state.** -/
theorem IsApproximateGroundState.isGroundState (h : IsApproximateGroundState τ ρ)
    (hc : ∀ X, Continuous fun t ↦ τ t X) (hn : ∀ t X, ‖τ t X‖ ≤ ‖X‖) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {ω : 𝒬 →L[ℂ] ℂ} (hω : ∀ X, Tendsto (fun n ↦ ρ n X) l (𝓝 (ω X))) :
    IsGroundState τ ω where
  toIsState := IsState.of_tendsto h.isState hω
  invariant t X := by
    have h1 := tendsto_nhds_unique ((hω (τ t X)).sub (hω X)) ((h.invariant t X).mono_left hl)
    exact sub_eq_zero.1 h1
  continuous A B := ω.continuous.comp (continuous_const.mul (hc B))
  integral_eq_zero X f hf hf0 := by
    have h1 : Integrable fun t ↦ f t • τ t X :=
      hf.smul_bdd ‖X‖ (hc X).aestronglyMeasurable (.of_forall fun t ↦ hn t X)
    have h2 : ∀ ω' : 𝒬 →L[ℂ] ℂ, ω' (star X * ∫ t, f t • τ t X) =
        ∫ t, f t * ω' (star X * τ t X) := fun ω' ↦ by
      have h4 := (ω'.comp (ContinuousLinearMap.mul ℂ 𝒬 (star X))).integral_comp_comm h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', map_smul,
        smul_eq_mul] at h4
      exact h4.symm
    have h3 := hω (star X * ∫ t, f t • τ t X)
    simp only [h2] at h3
    exact tendsto_nhds_unique h3 ((h.integral X f hf hf0).mono_left hl)

/-- **Existence of a limit**, which is a ground state. -/
theorem IsApproximateGroundState.exists_isGroundState (h : IsApproximateGroundState τ ρ)
    (hc : ∀ X, Continuous fun t ↦ τ t X) (hn : ∀ t X, ‖τ t X‖ ≤ ‖X‖) :
    ∃ (U : Ultrafilter ℕ) (ω : 𝒬 →L[ℂ] ℂ), (U : Filter ℕ) ≤ atTop ∧
      (∀ X, Tendsto (fun n ↦ ρ n X) U (𝓝 (ω X))) ∧ IsGroundState τ ω := by
  obtain ⟨ω, hω⟩ := exists_forall_tendsto_ultrafilter h.norm_le (Ultrafilter.of atTop)
  exact ⟨_, ω, Ultrafilter.of_le atTop, hω, h.isGroundState hc hn (Ultrafilter.of_le atTop) hω⟩

end ManyBody

end
