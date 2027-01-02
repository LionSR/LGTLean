/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# States of two particles from operators that create one particle

Let `B₁(t)` and `B₂(t)` be bounded operators on a Hilbert space that create from the vector `Ω`, the
vacuum, the vectors `Ψ₁` and `Ψ₂` at every time `t`: `B_j(t) Ω = Ψ_j`. Let the commutators
`[B₁(s), B₂(t)]` tend to zero in the norm for `t → ∞` and `|s - t| ≤ 1`, with a sum over the
integers that converges. Then

* `B₁(t) B₂(t) Ω` converges for `t → ∞` (`ManyBody.exists_tendsto_two_particles`), and
  `B₂(t) B₁(t) Ω` has the same limit (`ManyBody.tendsto_two_particles_comm`);
* if also `B₁(t)* B₁'(t) Ω` is a multiple of `Ω`, the scalar products of the limits are the products
  `⟪Ψ₁, Ψ₁'⟫ ⟪Ψ₂, Ψ₂'⟫` (`ManyBody.tendsto_inner_two_particles`).

These are the last steps of the construction of scattering states by Haag and Ruelle, in the form of
arXiv:1412.2970 for lattice systems, with differences in the place of the derivatives in the time.
**The operators are a hypothesis.** That they exist for a given model, with these commutators, is
not proved here.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Ω Ψ₁ Ψ₂ : E} {B₁ B₂ : ℝ → E →L[ℂ] E}

omit [CompleteSpace E] in
/-- The change of the state in the time is a commutator. -/
theorem norm_two_particles_sub_le (h₁ : ∀ t, B₁ t Ω = Ψ₁) (h₂ : ∀ t, B₂ t Ω = Ψ₂) (s t : ℝ) :
    ‖B₁ s (B₂ s Ω) - B₁ t (B₂ t Ω)‖ ≤
      (‖B₁ s * B₂ t - B₂ t * B₁ s‖ + ‖B₁ t * B₂ t - B₂ t * B₁ t‖) * ‖Ω‖ := by
  have h3 : B₁ s (B₂ s Ω) - B₁ t (B₂ t Ω) =
      (B₁ s * B₂ t - B₂ t * B₁ s) Ω - (B₁ t * B₂ t - B₂ t * B₁ t) Ω := by
    simp only [_root_.sub_apply, mul_apply_eq_comp, h₁, h₂]
    abel
  rw [h3, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _))

/-- **The state of two particles exists**: the limit of `B₁(t) B₂(t) Ω` for `t → ∞`. -/
theorem exists_tendsto_two_particles (h₁ : ∀ t, B₁ t Ω = Ψ₁) (h₂ : ∀ t, B₂ t Ω = Ψ₂) {ε : ℕ → ℝ}
    (hε : Summable ε) (hc : ∀ (n : ℕ) (s t : ℝ), (n : ℝ) ≤ s → s ≤ n + 1 → (n : ℝ) ≤ t →
      t ≤ n + 1 → ‖B₁ s * B₂ t - B₂ t * B₁ s‖ ≤ ε n) :
    ∃ Φ, Tendsto (fun t ↦ B₁ t (B₂ t Ω)) atTop (𝓝 Φ) := by
  have h3 : ∀ (n : ℕ) (s t : ℝ), (n : ℝ) ≤ s → s ≤ n + 1 → (n : ℝ) ≤ t → t ≤ n + 1 →
      ‖B₁ s (B₂ s Ω) - B₁ t (B₂ t Ω)‖ ≤ 2 * ‖Ω‖ * ε n := fun n s t a b c d ↦ by
    refine (norm_two_particles_sub_le h₁ h₂ s t).trans ?_
    have := mul_le_mul_of_nonneg_right (add_le_add (hc n s t a b c d) (hc n t t c d c d))
      (norm_nonneg Ω)
    linarith
  have h4 : CauchySeq fun n : ℕ ↦ B₁ n (B₂ n Ω) := by
    refine cauchySeq_of_dist_le_of_summable _ (fun n ↦ ?_) (hε.mul_left (2 * ‖Ω‖))
    rw [dist_eq_norm]
    exact h3 n n (n + 1 : ℕ) le_rfl (by linarith) (by push_cast; linarith) (by push_cast; rfl)
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete h4
  refine ⟨Φ, ?_⟩
  have h5 : Tendsto (fun t : ℝ ↦ 2 * ‖Ω‖ * ε ⌊t⌋₊) atTop (𝓝 0) := by
    simpa using (hε.tendsto_atTop_zero.comp (tendsto_nat_floor_atTop (α := ℝ))).const_mul (2 * ‖Ω‖)
  have h6 : Tendsto (fun t : ℝ ↦ B₁ t (B₂ t Ω) - B₁ (⌊t⌋₊ : ℝ) (B₂ (⌊t⌋₊ : ℝ) Ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h3 ⌊t⌋₊ t ⌊t⌋₊ (Nat.floor_le ht) (Nat.lt_floor_add_one t).le le_rfl (by linarith)
  have h7 := h6.add (hΦ.comp (tendsto_nat_floor_atTop (α := ℝ)))
  rw [zero_add] at h7
  exact h7.congr fun t ↦ sub_add_cancel _ _

omit [CompleteSpace E] in
/-- **The order of the two particles does not matter.** -/
theorem tendsto_two_particles_comm {l : Filter ℝ} {Φ : E}
    (h : Tendsto (fun t ↦ B₁ t (B₂ t Ω)) l (𝓝 Φ))
    (hc : Tendsto (fun t ↦ ‖B₁ t * B₂ t - B₂ t * B₁ t‖) l (𝓝 0)) :
    Tendsto (fun t ↦ B₂ t (B₁ t Ω)) l (𝓝 Φ) := by
  have h1 : Tendsto (fun t ↦ (B₁ t * B₂ t - B₂ t * B₁ t) Ω) l (𝓝 0) :=
    squeeze_zero_norm (fun t ↦ ContinuousLinearMap.le_opNorm _ _)
      (by simpa using hc.mul_const ‖Ω‖)
  have h2 := h.sub h1
  rw [sub_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp only [_root_.sub_apply, mul_apply_eq_comp]
  abel

/-- **The scalar products of the states of two particles** are those of independent particles. The
vector `B₁(t)* B₁'(t) Ω` is a multiple of `Ω`, the commutators of `B₂'(t)` with `B₁(t)*` and with
`B₁'(t)` tend to zero, the last one also after the multiplication with the norm of `B₁(t)`. -/
theorem tendsto_inner_two_particles {Ψ₁' Ψ₂' : E} {B₁' B₂' : ℝ → E →L[ℂ] E} {l : Filter ℝ}
    (hΩ : ‖Ω‖ = 1) (h₁ : ∀ t, B₁ t Ω = Ψ₁) (h₂ : ∀ t, B₂ t Ω = Ψ₂) (h₁' : ∀ t, B₁' t Ω = Ψ₁')
    (h₂' : ∀ t, B₂' t Ω = Ψ₂')
    (hv : ∀ t, ∃ c : ℂ, ContinuousLinearMap.adjoint (B₁ t) (B₁' t Ω) = c • Ω)
    (hc : Tendsto (fun t ↦ ‖ContinuousLinearMap.adjoint (B₁ t) * B₂' t -
      B₂' t * ContinuousLinearMap.adjoint (B₁ t)‖) l (𝓝 0))
    (hc' : Tendsto (fun t ↦ ‖B₁ t‖ * ‖B₁' t * B₂' t - B₂' t * B₁' t‖) l (𝓝 0)) :
    Tendsto (fun t ↦ ⟪B₁ t (B₂ t Ω), B₁' t (B₂' t Ω)⟫_ℂ) l
      (𝓝 (⟪Ψ₁, Ψ₁'⟫_ℂ * ⟪Ψ₂, Ψ₂'⟫_ℂ)) := by
  have hv' : ∀ t, ContinuousLinearMap.adjoint (B₁ t) (B₁' t Ω) = ⟪Ψ₁, Ψ₁'⟫_ℂ • Ω := fun t ↦ by
    obtain ⟨c, hct⟩ := hv t
    have h3 := congrArg (fun x ↦ ⟪Ω, x⟫_ℂ) hct
    rw [ContinuousLinearMap.adjoint_inner_right, h₁, h₁', inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ] at h3
    rw [hct, h3]
    simp
  set R : ℝ → E := fun t ↦ (ContinuousLinearMap.adjoint (B₁ t) * B₂' t -
      B₂' t * ContinuousLinearMap.adjoint (B₁ t)) Ψ₁' +
    ContinuousLinearMap.adjoint (B₁ t) ((B₁' t * B₂' t - B₂' t * B₁' t) Ω) with hR
  have h3 : ∀ t, ⟪B₁ t (B₂ t Ω), B₁' t (B₂' t Ω)⟫_ℂ =
      ⟪Ψ₁, Ψ₁'⟫_ℂ * ⟪Ψ₂, Ψ₂'⟫_ℂ + ⟪Ψ₂, R t⟫_ℂ := fun t ↦ by
    have h4 : ContinuousLinearMap.adjoint (B₁ t) (B₁' t (B₂' t Ω)) = ⟪Ψ₁, Ψ₁'⟫_ℂ • Ψ₂' + R t := by
      have h5 := congrArg (B₂' t) (hv' t)
      rw [map_smul, h₂', h₁'] at h5
      simp only [hR, _root_.sub_apply, mul_apply_eq_comp, map_sub, h₁', h₂', h5]
      abel
    rw [← ContinuousLinearMap.adjoint_inner_right, h4, h₂, inner_add_right, inner_smul_right]
  have h4 : Tendsto R l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t ↦ ‖ContinuousLinearMap.adjoint (B₁ t) * B₂' t -
      B₂' t * ContinuousLinearMap.adjoint (B₁ t)‖ * ‖Ψ₁'‖ +
        ‖B₁ t‖ * ‖B₁' t * B₂' t - B₂' t * B₁' t‖ * ‖Ω‖) (fun t ↦ ?_)
      (by simpa using (hc.mul_const ‖Ψ₁'‖).add (hc'.mul_const ‖Ω‖))
    refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  simp only [h3]
  have h5 := (((innerSL ℂ Ψ₂).continuous.tendsto 0).comp h4).const_add (⟪Ψ₁, Ψ₁'⟫_ℂ * ⟪Ψ₂, Ψ₂'⟫_ℂ)
  rw [map_zero, add_zero] at h5
  exact h5

end ManyBody

end
