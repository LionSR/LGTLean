/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Ratios
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Finite Ising moment vectors and their limits

We keep the set J of observed vertices fixed and permit an arbitrary
finite ferromagnet around it. The resulting moments form a bounded
set in a single finite dimensional space. Its closure retains both
Griffiths' inequality and the terminal Poincaré comparison.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J V E : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [Fintype E]

local notation "𝕁" => J → ZMod 2

omit [Fintype J] [DecidableEq J] in
private theorem chi_push_on (s : Finset J) (e : J → V) (u : 𝕁) (σ : V → ℤˣ) :
    chi (push s e u) σ = ∏ j ∈ s, if u j = 0 then 1 else ((σ (e j) : ℤ) : ℝ) := by
  classical
  unfold push
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj,prod_insert hj,chi_add,ih]
    rcases Hypercube.zmod_two_eq_zero_or_one (u j) with h | h <;> simp [h,chi_single]

omit [DecidableEq J] in
theorem chi_push (e : J → V) (u : 𝕁) (σ : V → ℤˣ) :
    chi (push univ e u) σ = chi u (σ ∘ e) := chi_push_on _ _ _ _

/-- The normalized terminal moments of some finite zero-field ferromagnet.
The constant c is its partition sum, as follows on taking u = 0. -/
def Realized (h : 𝕁 → ℝ) : Prop :=
  h 0 = 1 ∧ ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E)
      (e : J ↪ V) (src dst : E → V) (t : E → ℝ) (c : ℝ), 0 < c ∧
    (∀ i, 0 ≤ t i) ∧ (∀ i, t i ≤ 1) ∧
    ∀ u, c * h u = ∑ σ, chi u (σ ∘ e) * weight src dst t σ

/-- Limits are taken over the surrounding graphs, not over J. -/
def IsMoment (h : 𝕁 → ℝ) : Prop := h ∈ closure {g | Realized g}

variable {h : (J → ZMod 2) → ℝ}

omit [DecidableEq J] in
theorem Realized.nonempty : {g : 𝕁 → ℝ | Realized g}.Nonempty := by
  classical
  let src : Empty → J := Empty.elim
  let t : Empty → ℝ := Empty.elim
  let c := ∑ σ, weight src src t σ
  have hc : 0 < c := sum_weight_pos (fun i ↦ i.elim) (fun i ↦ i.elim)
  let h (u : 𝕁) := (∑ σ, chi u σ * weight src src t σ) / c
  refine ⟨h,?_,J,Empty,inferInstance,inferInstance,inferInstance,Function.Embedding.refl J,
    src,src,t,c,hc,fun i ↦ i.elim,fun i ↦ i.elim,fun u ↦ ?_⟩
  · simpa only [h,chi_zero,one_mul] using div_self hc.ne'
  exact mul_div_cancel₀ _ hc.ne'

theorem Realized.bounds (hr : Realized h) :
    HasRatios h h ∧ ∀ {X : Type} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
      (f : 𝕁 → X), HasComparison h f := by
  obtain ⟨h₀,V,E,fV,dV,fE,e,src,dst,t,c,hc,ht,ht',he⟩ := hr
  have hc' : c = ∑ σ, weight src dst t σ := by simpa [h₀] using he 0
  have he' : h = fun u ↦ mean src dst t (chi (push univ e u)) := by
    funext u
    rw [mean_eq,← hc',eq_div_iff hc.ne',mul_comm,he]
    simp only [chi_push]
  rw [he']
  refine ⟨?_,fun f ↦ ?_⟩
  · simpa only [add_zero] using terminal_ratios (src := src) (dst := dst) ht ht' e 0
  · simpa only [add_zero] using terminal_spin_poincare (src := src) (dst := dst) e ht 0 f

omit [DecidableEq J] in
theorem IsMoment.zero (hh : IsMoment h) : h 0 = 1 := by
  obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp hh
  have he : (fun i ↦ g i 0) = fun _ ↦ (1 : ℝ) := funext fun i ↦ (hg i).1
  have hl := tendsto_pi_nhds.mp hg' 0
  rw [he] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

theorem IsMoment.bounds (hh : IsMoment h) :
    HasRatios h h ∧ ∀ {X : Type} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
      (f : 𝕁 → X), HasComparison h f := by
  obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp hh
  have ht := tendsto_pi_nhds.mp hg'
  exact ⟨HasRatios.of_tendsto ht ht (Eventually.of_forall fun i ↦ (Realized.bounds (hg i)).1),
    fun f ↦ HasComparison.of_tendsto ht
      (Eventually.of_forall fun i ↦ (Realized.bounds (hg i)).2 f)⟩

omit [DecidableEq J] in
theorem IsMoment.nonneg (hh : IsMoment h) (u : 𝕁) : 0 ≤ h u := by
  classical
  exact hh.bounds.1.1 u

omit [DecidableEq J] in
theorem IsMoment.le_one (hh : IsMoment h) (u : 𝕁) : h u ≤ 1 := by
  classical
  have hp := hh.bounds.1.2 u u
  rw [twice,hh.zero] at hp
  nlinarith

theorem isCompact_moment (J : Type) [Fintype J] :
    IsCompact {h : (J → ZMod 2) → ℝ | IsMoment h} := by
  classical
  refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset isClosed_closure ?_
  exact fun h hh ↦ ⟨IsMoment.nonneg hh,IsMoment.le_one hh⟩

end LGT.Ising.Boundary
