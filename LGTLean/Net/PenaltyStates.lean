/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PenaltyDynamics
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# States without violations under a strong local penalty

The consequences of `LGTLean/Net/PenaltyDynamics.lean` for states `ψ` without violations,
`M_x ψ = 0` for all `x`, on a Hilbert space. Such a state does not see the penalty, and stays
without violations under the effective Hamiltonian. Hence at the time `t`, up to
`‖B‖ errorConst (1 + t)^{2p+1}/Γ`, whatever the size of the system:

* the mean value of a local observable `B` is that for the effective Hamiltonian
  (`IsPenaltySystem.norm_inner_sub_effective_le`);
* if the errors `η_k` have no matrix elements between states without violations, their averages
  vanish on these states, and the mean value of `B` is that for the Hamiltonian without errors
  (`IsPenaltySystem.norm_inner_sub_le`);
* the mean value of an operator that vanishes on the states without violations is zero, for
  arbitrary errors (`IsPenaltySystem.norm_inner_violation_le`).

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.stateEvolution` — `e^{-itH} ψ`.

## Main results

* `ManyBody.LocalNet.IsPenaltySystem.norm_inner_sub_le` — **a strong penalty removes local errors**.
* `ManyBody.LocalNet.IsPenaltySystem.norm_inner_violation_le` — **the violations stay small**.
-/

open Finset
open scoped Real InnerProductSpace

noncomputable section

namespace ManyBody

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-! ### The evolution of a state -/

/-- The state `e^{-itH} ψ`. -/
def stateEvolution (H : 𝓗 →L[ℂ] 𝓗) (t : ℝ) (ψ : 𝓗) : 𝓗 :=
  NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) ψ

/-- The Schrödinger and the Heisenberg picture. -/
theorem inner_stateEvolution {H : 𝓗 →L[ℂ] 𝓗} (hH : IsSelfAdjoint H) (t : ℝ)
    (B : 𝓗 →L[ℂ] 𝓗) (ψ : 𝓗) :
    ⟪stateEvolution H t ψ, B (stateEvolution H t ψ)⟫_ℂ = ⟪ψ, conjEvolution H t B ψ⟫_ℂ := by
  rw [stateEvolution, conjEvolution, ← star_exp_neg hH t, ← ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem norm_stateEvolution {H : 𝓗 →L[ℂ] 𝓗} (hH : IsSelfAdjoint H) (t : ℝ) (ψ : 𝓗) :
    ‖stateEvolution H t ψ‖ = ‖ψ‖ := by
  have h := inner_stateEvolution hH t 1 ψ
  have h1 : conjEvolution H t 1 = 1 := by rw [conjEvolution, mul_one, exp_mul_exp_neg]
  rw [h1] at h
  have h2 : ‖stateEvolution H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg _ h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- Two operators that agree on an invariant subspace have the same evolution there. -/
theorem stateEvolution_congr {H H' : 𝓗 →L[ℂ] 𝓗} {P : Submodule ℂ 𝓗}
    (h : ∀ φ ∈ P, H φ = H' φ) (hP : ∀ φ ∈ P, H φ ∈ P) (t : ℝ) {ψ : 𝓗} (hψ : ψ ∈ P) :
    stateEvolution H t ψ = stateEvolution H' t ψ := by
  have h1 : ∀ n : ℕ, (((-t : ℂ) • (Complex.I • H)) ^ n) ψ =
      (((-t : ℂ) • (Complex.I • H')) ^ n) ψ ∧ (((-t : ℂ) • (Complex.I • H)) ^ n) ψ ∈ P := fun n ↦ by
    induction n with
    | zero => exact ⟨rfl, hψ⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      refine ⟨?_, P.smul_mem _ (P.smul_mem _ (hP _ ih.2))⟩
      rw [← ih.1]
      simp only [smul_apply, h _ ih.2]
  have h2 : ∀ G : 𝓗 →L[ℂ] 𝓗, HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • G ^ n) ψ)
      (NormedSpace.exp G ψ) := fun G ↦
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G).mapL (ContinuousLinearMap.apply ℂ 𝓗 ψ)
  refine (h2 _).unique ((h2 _).congr_fun fun n ↦ ?_)
  rw [smul_apply, smul_apply, (h1 n).1]

/-- An invariant closed subspace, given as the kernel of an operator that commutes with `H`. -/
theorem apply_stateEvolution_eq_zero {H N : 𝓗 →L[ℂ] 𝓗} (h : Commute N H) (t : ℝ) {ψ : 𝓗}
    (hψ : N ψ = 0) : N (stateEvolution H t ψ) = 0 := by
  have h1 : Commute N (NormedSpace.exp ((-t : ℂ) • (Complex.I • H))) :=
    ((h.smul_right Complex.I).smul_right _).exp_right
  have h2 := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 ↦ A ψ) h1.eq
  exact h2.trans (by rw [mul_apply_eq_comp, hψ, map_zero])

namespace LocalNet.IsPenaltySystem

variable {V K I : Type*} [Fintype V] [Fintype K] [Fintype I] {𝔄 : LocalNet ℂ V (𝓗 →L[ℂ] 𝓗)}
  {S : K → Finset V} {D : V → 𝓗 →L[ℂ] 𝓗} {Φ Ψ : 𝔄.Interaction S} {M : I → 𝓗 →L[ℂ] 𝓗}
  {T : I → Finset V} {S₀ : K → Finset V} {J ε δ : ℝ} {b : ℕ}
  (h : IsPenaltySystem 𝔄 D Φ Ψ M T S₀ J ε δ b)
include h

/-- In a state without violations the penalty does not contribute to the evolution. -/
theorem inner_conjEvolution_effective (Γ t : ℝ) (B : 𝓗 →L[ℂ] 𝓗) {ψ : 𝓗} (hψ : ∀ x, M x ψ = 0) :
    ⟪ψ, conjEvolution (∑ v, D v + h.effective.hamiltonian + (Γ : ℂ) • ∑ x, M x) t B ψ⟫_ℂ =
      ⟪stateEvolution (∑ v, D v + h.effective.hamiltonian) t ψ,
        B (stateEvolution (∑ v, D v + h.effective.hamiltonian) t ψ)⟫_ℂ := by
  have hN : (∑ x, M x) ψ = 0 := by
    rw [_root_.sum_apply]
    exact sum_eq_zero fun x _ ↦ hψ x
  have hΓN : IsSelfAdjoint ((Γ : ℂ) • ∑ x, M x) := by
    rw [IsSelfAdjoint, star_smul, h.isSelfAdjoint_sum_penalty.star_eq]
    congr 1
    exact Complex.conj_ofReal Γ
  have hs := h.isSelfAdjoint_effective_hamiltonian
  rw [← inner_stateEvolution (hs.add hΓN)]
  have h1 : stateEvolution (∑ v, D v + h.effective.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ =
      stateEvolution (∑ v, D v + h.effective.hamiltonian) t ψ := by
    refine stateEvolution_congr (P := (∑ x, M x : 𝓗 →L[ℂ] 𝓗).ker) (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
      t hN
    · rw [add_apply, smul_apply,
        show (∑ x, M x : 𝓗 →L[ℂ] 𝓗) φ = 0 from hφ, smul_zero, add_zero]
    · have h2 : Commute (∑ x, M x)
          (∑ v, D v + h.effective.hamiltonian + (Γ : ℂ) • ∑ x, M x) :=
        h.commute_effective_hamiltonian.add_right ((Commute.refl _).smul_right _)
      have h3 := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 ↦ A φ) h2.eq
      exact h3.trans (by rw [mul_apply_eq_comp,
        show (∑ x, M x : 𝓗 →L[ℂ] 𝓗) φ = 0 from hφ, map_zero])
  rw [h1]

/-- **Local observables under a strong penalty.** Let the state `ψ` have no violations, `M_x ψ = 0`
for all `x`. At the time `t` the mean value of a local observable `B` for the Hamiltonian
`Σ_v D_v + Σ_k (h_k + η_k) + Γ Σ_x M_x` differs from that for the effective Hamiltonian by at most
`‖B‖ ‖ψ‖² errorConst (1 + t)^{2p+1}/Γ`, whatever the size of the system. -/
theorem norm_inner_sub_effective_le [DecidableEq K] {Γ t c : ℝ} (hΓ : 0 < Γ)
    (ht : 0 ≤ t) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hc : 0 ≤ c) {p : ℕ} {Y Z : Finset V}
    {B : 𝓗 →L[ℂ] 𝓗} (hB : B ∈ 𝔄.region Y) (hYZ : Y ⊆ Z)
    (hZ : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z)
    (hgrow : ∀ r, ((ball S Z r).card : ℝ) ≤ c * (1 + r) ^ p) {ψ : 𝓗} (hψ : ∀ x, M x ψ = 0) :
    ‖⟪stateEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ,
        B (stateEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ)⟫_ℂ -
        ⟪stateEvolution (∑ v, D v + h.effective.hamiltonian) t ψ,
          B (stateEvolution (∑ v, D v + h.effective.hamiltonian) t ψ)⟫_ℂ‖ ≤
      ‖B‖ * (errorConst J ε δ b p c * (1 + t) ^ (2 * p + 1)) / Γ * ‖ψ‖ ^ 2 := by
  have hΓN : IsSelfAdjoint ((Γ : ℂ) • ∑ x, M x) := by
    rw [IsSelfAdjoint, star_smul, h.isSelfAdjoint_sum_penalty.star_eq]
    congr 1
    exact Complex.conj_ofReal Γ
  have hs : IsSelfAdjoint (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) :=
    (((isSelfAdjoint_sum _ fun v _ ↦ h.isSelfAdjoint_onSite v).add
      (isSelfAdjoint_sum _ fun k _ ↦ h.isSelfAdjoint_term k)).add
        (isSelfAdjoint_sum _ fun k _ ↦ h.isSelfAdjoint_error k)).add hΓN
  rw [inner_stateEvolution hs, ← h.inner_conjEvolution_effective Γ t B hψ, ← inner_sub_right,
    ← sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := h.norm_conjEvolution_sub_le_of_growth hΓ ht hJ hε hδ hc hB hYZ hZ hgrow
  have h2 := (ContinuousLinearMap.le_of_opNorm_le _ h1 ψ)
  calc _ ≤ ‖ψ‖ * _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg ψ)
    _ = _ := by ring

/-- If the errors have no matrix elements between the states without violations, their averages
vanish on these states. -/
theorem orbitAverage_apply_eq_zero {k : K}
    (hΨ : ∀ φ φ', (∑ x, M x) φ = 0 → (∑ x, M x) φ' = 0 → ⟪φ', Ψ.term k φ⟫_ℂ = 0) {φ : 𝓗}
    (hφ : (∑ x, M x) φ = 0) : orbitAverage (∑ x, M x) (Ψ.term k) φ = 0 := by
  set N := ∑ x, M x with hN
  set φ' := orbitAverage N (Ψ.term k) φ with hφ'
  have h1 : N φ' = 0 := by
    have h2 := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 ↦ A φ) (commute_orbitAverage h.exp_penalty (Ψ.term k)).eq
    exact h2.trans (by rw [mul_apply_eq_comp, hφ, map_zero])
  -- `⟨φ', (h - average) φ⟩ = ⟨φ', [N, A] φ⟩ = 0`
  have h2 : ⟪φ', (Ψ.term k - orbitAverage N (Ψ.term k)) φ⟫_ℂ = 0 := by
    rw [← lie_orbitPotential h.exp_penalty, Ring.lie_def, sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hφ, map_zero, sub_zero]
    have h3 := h.isSelfAdjoint_sum_penalty.star_eq
    rw [← hN, ContinuousLinearMap.star_eq_adjoint] at h3
    rw [← ContinuousLinearMap.adjoint_inner_left, h3, h1, inner_zero_left]
  rw [sub_apply, inner_sub_right, hΨ φ φ' hφ h1, zero_sub, neg_eq_zero,
    ← hφ', inner_self_eq_zero] at h2
  exact h2

/-- If the errors have no matrix elements between the states without violations, the effective
dynamics of these states is that of the Hamiltonian without errors. -/
theorem stateEvolution_effective
    (hΨ : ∀ k φ φ', (∑ x, M x) φ = 0 → (∑ x, M x) φ' = 0 → ⟪φ', Ψ.term k φ⟫_ℂ = 0) (t : ℝ) {ψ : 𝓗}
    (hψ : ∀ x, M x ψ = 0) :
    stateEvolution (∑ v, D v + h.effective.hamiltonian) t ψ =
      stateEvolution (∑ v, D v + Φ.hamiltonian) t ψ := by
  refine stateEvolution_congr (P := (∑ x, M x : 𝓗 →L[ℂ] 𝓗).ker) (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_) t ?_
  · have h1 : h.effective.hamiltonian =
        Φ.hamiltonian + ∑ k, orbitAverage (∑ x, M x) (Ψ.term k) := sum_add_distrib
    have h2 : (∑ k, orbitAverage (∑ x, M x) (Ψ.term k)) φ = 0 := by
      rw [_root_.sum_apply]
      exact sum_eq_zero fun k _ ↦ h.orbitAverage_apply_eq_zero (hΨ k) hφ
    rw [h1, ← add_assoc, add_apply _ (∑ k, _), h2, add_zero]
  · have h3 := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 ↦ A φ) h.commute_effective_hamiltonian.eq
    exact h3.trans (by rw [mul_apply_eq_comp,
      show (∑ x, M x : 𝓗 →L[ℂ] 𝓗) φ = 0 from hφ, map_zero])
  · change (∑ x, M x) ψ = 0
    rw [_root_.sum_apply]
    exact sum_eq_zero fun x _ ↦ hψ x

/-- **A strong penalty removes local errors.** Let the state `ψ` have no violations, and let the
errors `η_k` have no matrix elements between states without violations. Then at the time `t` the
mean value of a local observable `B` for the Hamiltonian with the errors and the penalty
`Σ_v D_v + Σ_k (h_k + η_k) + Γ Σ_x M_x` differs from that for the Hamiltonian without errors
`Σ_v D_v + Σ_k h_k` by at most `‖B‖ ‖ψ‖² errorConst (1 + t)^{2p+1}/Γ`, whatever the size of the
system. -/
theorem norm_inner_sub_le [DecidableEq K] {Γ t c : ℝ} (hΓ : 0 < Γ)
    (ht : 0 ≤ t) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hc : 0 ≤ c) {p : ℕ} {Y Z : Finset V}
    {B : 𝓗 →L[ℂ] 𝓗} (hB : B ∈ 𝔄.region Y) (hYZ : Y ⊆ Z)
    (hZ : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z)
    (hgrow : ∀ r, ((ball S Z r).card : ℝ) ≤ c * (1 + r) ^ p)
    (hΨ : ∀ k φ φ', (∑ x, M x) φ = 0 → (∑ x, M x) φ' = 0 → ⟪φ', Ψ.term k φ⟫_ℂ = 0) {ψ : 𝓗}
    (hψ : ∀ x, M x ψ = 0) :
    ‖⟪stateEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ,
        B (stateEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ)⟫_ℂ -
        ⟪stateEvolution (∑ v, D v + Φ.hamiltonian) t ψ,
          B (stateEvolution (∑ v, D v + Φ.hamiltonian) t ψ)⟫_ℂ‖ ≤
      ‖B‖ * (errorConst J ε δ b p c * (1 + t) ^ (2 * p + 1)) / Γ * ‖ψ‖ ^ 2 := by
  rw [← h.stateEvolution_effective hΨ t hψ]
  exact h.norm_inner_sub_effective_le hΓ ht hJ hε hδ hc hB hYZ hZ hgrow hψ

/-- **The violations stay small.** If the penalty terms are positive and the state `ψ` has no
violations, then at the time `t` the mean value of a local operator `B` that vanishes on the states
without violations, such as `B = M_x`, is at most `‖B‖ ‖ψ‖² errorConst (1 + t)^{2p+1}/Γ`. The
errors `η_k` are arbitrary. -/
theorem norm_inner_violation_le [DecidableEq K] {Γ t c : ℝ} (hΓ : 0 < Γ)
    (ht : 0 ≤ t) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hc : 0 ≤ c) {p : ℕ} {Y Z : Finset V}
    {B : 𝓗 →L[ℂ] 𝓗} (hB : B ∈ 𝔄.region Y) (hYZ : Y ⊆ Z)
    (hZ : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z)
    (hgrow : ∀ r, ((ball S Z r).card : ℝ) ≤ c * (1 + r) ^ p)
    (hB0 : ∀ φ, (∑ x, M x) φ = 0 → B φ = 0) {ψ : 𝓗} (hψ : ∀ x, M x ψ = 0) :
    ‖⟪stateEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ,
        B (stateEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t ψ)⟫_ℂ‖ ≤
      ‖B‖ * (errorConst J ε δ b p c * (1 + t) ^ (2 * p + 1)) / Γ * ‖ψ‖ ^ 2 := by
  have h1 := h.norm_inner_sub_effective_le hΓ ht hJ hε hδ hc hB hYZ hZ hgrow hψ
  have hN : (∑ x, M x) ψ = 0 := by
    rw [_root_.sum_apply]
    exact sum_eq_zero fun x _ ↦ hψ x
  rwa [hB0 _ (apply_stateEvolution_eq_zero h.commute_effective_hamiltonian t hN), inner_zero_right,
    sub_zero] at h1

end LocalNet.IsPenaltySystem

end ManyBody
