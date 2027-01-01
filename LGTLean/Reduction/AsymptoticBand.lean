/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StoneTheorem
import LGTLean.Reduction.AsymptoticVectors

/-!
# The projection on an isolated band of asymptotically local vectors

Let `A_i` be self-adjoint operators in Hilbert spaces `H_i`, not bounded in general, and let
`v_i : 𝒜 → H_i` be as in `LGTLean/Reduction/AsymptoticVectors.lean`. Let the local vectors be a core
in the following uniform sense: for `μ = ± ρ`, `Y ∈ 𝒜` and `ε > 0` there are `O, C ∈ 𝒜` with
`A_i v_i(O) = v_i(C)` and `‖v_i(C) + i μ v_i(O) - v_i(Y)‖ ≤ ε` eventually. Then the resolvents
`(A_i + i μ)⁻¹` preserve the asymptotically local families (`LGT.IsAsymptoticallyLocal.resolventI`).

Let the spectrum of `A_i` on an invariant subspace have a part in `[-δ, δ]`, with the spectral
subspace `W_i`, and no other part in `(-γ, γ)`, with `4 δ² ≤ ρ²` and `3 ρ² ≤ γ²`. Then the
projection on `W_i` preserves the asymptotically local families
(`LGT.IsAsymptoticallyLocal.of_band`), because it is a uniform limit of polynomials in
`ρ² (A_i² + ρ²)⁻¹`.

No gauge theory is mentioned; this file belongs in QICLean.
-/

open Filter Topology ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

section Bump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {ρ : ℝ} (hρ : ρ ≠ 0)

/-- The bounded operator `ρ² (A² + ρ²)⁻¹`. -/
def resolventBump : E →L[ℂ] E :=
  ((ρ ^ 2 : ℝ) : ℂ) • (hA.resolventI hρ * hA.resolventI (neg_ne_zero.2 hρ))

/-- **Near `1` on the part of the spectrum near zero.** -/
theorem norm_resolventBump_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (hδρ : 4 * δ ^ 2 ≤ ρ ^ 2) {w y y' : E}
    (h : (w, y) ∈ A.graph) (h' : (y, y') ∈ A.graph) (hy : ‖y'‖ ≤ δ * ‖y‖)
    (hw : ‖y‖ ≤ δ * ‖w‖) : ‖resolventBump hA hρ w - w‖ ≤ 1 / 4 * ‖w‖ := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  -- `(A - i ρ) (A + i ρ) w = A² w + ρ² w`
  have h1 : hA.resolventI (neg_ne_zero.2 hρ)
      ((y' + (ρ * Complex.I) • y) + ((-ρ : ℝ) * Complex.I) • (y + (ρ * Complex.I) • w)) =
        y + (ρ * Complex.I) • w :=
    hA.resolventI_apply_add _ (A.graph.add_mem h' (A.graph.smul_mem _ h))
  have h2 := hA.resolventI_apply_add hρ h
  have h3 : (y' + (ρ * Complex.I) • y) + ((-ρ : ℝ) * Complex.I) • (y + (ρ * Complex.I) • w) =
      y' + ((ρ ^ 2 : ℝ) : ℂ) • w := by
    rw [smul_add, smul_smul]
    have h4 : ((-ρ : ℝ) : ℂ) * Complex.I * (ρ * Complex.I) = ((ρ ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(ρ : ℂ) ^ 2) * Complex.I_mul_I
    rw [h4]
    push_cast
    module
  rw [h3] at h1
  have h5 : resolventBump hA hρ w - w =
      -(hA.resolventI hρ (hA.resolventI (neg_ne_zero.2 hρ) y')) := by
    have h6 : hA.resolventI hρ (hA.resolventI (neg_ne_zero.2 hρ) (y' + ((ρ ^ 2 : ℝ) : ℂ) • w)) =
        w := by rw [h1, h2]
    rw [map_add, map_add, map_smul, map_smul] at h6
    change ((ρ ^ 2 : ℝ) : ℂ) • hA.resolventI hρ (hA.resolventI (neg_ne_zero.2 hρ) w) - w = _
    nth_rewrite 2 [← h6]
    abel
  have h7 := hA.mul_norm_resolventI_le hρ (hA.resolventI (neg_ne_zero.2 hρ) y')
  have h8 := hA.mul_norm_resolventI_le (neg_ne_zero.2 hρ) y'
  rw [abs_neg] at h8
  have h9 : ρ ^ 2 * ‖hA.resolventI hρ (hA.resolventI (neg_ne_zero.2 hρ) y')‖ ≤ ‖y'‖ := by
    rw [← sq_abs, sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)).trans h8
  have h10 : ‖y'‖ ≤ δ ^ 2 * ‖w‖ := by
    rw [sq, mul_assoc]
    exact hy.trans (mul_le_mul_of_nonneg_left hw hδ)
  rw [h5, norm_neg]
  refine le_of_mul_le_mul_left (h9.trans (h10.trans ?_)) hρ2
  nlinarith [norm_nonneg w]

/-- **Small on the part of the spectrum far from zero.** -/
theorem norm_resolventBump_le {γ : ℝ} (hγ : 3 * ρ ^ 2 ≤ γ ^ 2) {W : Submodule ℂ E}
    (hW : ∀ w ∈ W, hA.resolventI (neg_ne_zero.2 hρ) w ∈ W)
    (hWγ : ∀ x y, (x, y) ∈ A.graph → x ∈ W → γ ^ 2 * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2)
    (hW' : ∀ w ∈ W, hA.resolventI hρ w ∈ W) {w : E} (hw : w ∈ W) :
    ‖resolventBump hA hρ w‖ ≤ 1 / 4 * ‖w‖ := by
  have key : ∀ {μ : ℝ} (hμ : μ ≠ 0), μ ^ 2 = ρ ^ 2 → (∀ w ∈ W, hA.resolventI hμ w ∈ W) →
      ∀ w ∈ W, 2 * |ρ| * ‖hA.resolventI hμ w‖ ≤ ‖w‖ := fun {μ} hμ hμρ hWμ w hw ↦ by
    have h1 := hA.resolventI_mem_graph hμ w
    have h2 := hWγ _ _ h1 (hWμ w hw)
    have h3 := norm_add_smul_I_sq (μ := μ) (hA.mem_graph_iff_inner.mp h1 _ _ h1)
    rw [sub_add_cancel, hμρ] at h3
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
    rw [h3, mul_pow, mul_pow, sq_abs]
    nlinarith [sq_nonneg ‖hA.resolventI hμ w‖]
  have h1 := key (neg_ne_zero.2 hρ) (neg_sq ρ) hW w hw
  have h2 := key hρ rfl hW' _ (hW w hw)
  change ‖((ρ ^ 2 : ℝ) : ℂ) • hA.resolventI hρ (hA.resolventI (neg_ne_zero.2 hρ) w)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ρ), ← sq_abs]
  nlinarith [abs_nonneg ρ]

end Bump

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝒜 : Type*} [AddCommGroup 𝒜]
  [Module ℂ 𝒜] {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {A : ∀ i, H i →ₗ.[ℂ] H i} (hA : ∀ i, IsSelfAdjoint (A i))

/-- **The local vectors are a common core**: for every `Y ∈ 𝒜` and `ε > 0` there are `O, C ∈ 𝒜` with
`A_i v_i(O) = v_i(C)` and `‖v_i(C) + i μ v_i(O) - v_i(Y)‖ ≤ ε` eventually. -/
def IsLocalCore (l : Filter I) (v : ∀ i, 𝒜 →ₗ[ℂ] H i) (A : ∀ i, H i →ₗ.[ℂ] H i) (μ : ℝ) : Prop :=
  ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
    ‖v i C + (μ * Complex.I) • v i O - v i Y‖ ≤ ε

/-- **The resolvents preserve the asymptotically local families.** -/
theorem IsAsymptoticallyLocal.resolventI {μ : ℝ} (hμ : μ ≠ 0) (hc : IsLocalCore l v A μ)
    {y : ∀ i, H i} (h : IsAsymptoticallyLocal l v y) :
    IsAsymptoticallyLocal l v fun i ↦ (hA i).resolventI hμ (y i) := by
  have hn : ∀ i w, ‖(hA i).resolventI hμ w‖ ≤ |μ|⁻¹ * ‖w‖ := fun i w ↦ by
    rw [← div_eq_inv_mul, le_div_iff₀ (abs_pos.2 hμ), mul_comm]
    exact (hA i).mul_norm_resolventI_le hμ w
  refine h.map (C := |μ|⁻¹) (.of_forall fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hn i)) fun Y ε hε ↦ ?_
  obtain ⟨O, C, hOC⟩ := hc Y (|μ| * ε) (by positivity)
  refine ⟨O, hOC.mono fun i hi ↦ ?_⟩
  have h1 := (hA i).resolventI_apply_add hμ hi.1
  have h2 : (hA i).resolventI hμ (v i Y) - v i O =
      -(hA i).resolventI hμ (v i C + (μ * Complex.I) • v i O - v i Y) := by
    rw [map_sub, h1, neg_sub]
  change ‖(hA i).resolventI hμ (v i Y) - v i O‖ ≤ ε
  rw [h2, norm_neg]
  refine (hn i _).trans ((mul_le_mul_of_nonneg_left hi.2 (by positivity)).trans (le_of_eq ?_))
  rw [inv_mul_cancel_left₀ (abs_ne_zero.2 hμ)]

/-- **The projection on an isolated band preserves the asymptotically local families.** Let `W_i` be
the subspace of the band, on which `A_i` has norm at most `δ`, and let `W'_i` be preserved by the
resolvents, with `‖A_i w‖ ≥ γ ‖w‖` on `W'_i`, `4 δ² ≤ ρ²`, `3 ρ² ≤ γ²`. If `w_i + w'_i` with
`w_i ∈ W_i`, `w'_i ∈ W'_i` is asymptotically local, then `w_i` is. -/
theorem IsAsymptoticallyLocal.of_band {ρ δ γ : ℝ} (hρ : ρ ≠ 0) (hδ : 0 ≤ δ)
    (hδρ : 4 * δ ^ 2 ≤ ρ ^ 2) (hγ : 3 * ρ ^ 2 ≤ γ ^ 2) (hc : IsLocalCore l v A ρ)
    (hc' : IsLocalCore l v A (-ρ)) {W W' : ∀ i, Submodule ℂ (H i)}
    (hWR : ∀ᶠ i in l, ∀ w ∈ W i, resolventBump (hA i) hρ w ∈ W i)
    (hW : ∀ᶠ i in l, ∀ w ∈ W i, ∃ y ∈ W i, (w, y) ∈ (A i).graph ∧ ‖y‖ ≤ δ * ‖w‖)
    (hW' : ∀ᶠ i in l, (∀ w ∈ W' i, (hA i).resolventI hρ w ∈ W' i) ∧
      (∀ w ∈ W' i, (hA i).resolventI (neg_ne_zero.2 hρ) w ∈ W' i) ∧
      ∀ x y, (x, y) ∈ (A i).graph → x ∈ W' i → γ ^ 2 * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2)
    {w w' : ∀ i, H i} (hw : ∀ i, w i ∈ W i) (hw' : ∀ i, w' i ∈ W' i) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖w i‖ + ‖w' i‖ ≤ C) (h : IsAsymptoticallyLocal l v fun i ↦ w i + w' i) :
    IsAsymptoticallyLocal l v w := by
  refine of_smoothStep (s := fun i ↦ resolventBump (hA i) hρ) (fun y hy ↦ ?_) (W := W) (W' := W')
    ?_ hw hw' hC h
  · exact ((hy.resolventI hA (neg_ne_zero.2 hρ) hc').resolventI hA hρ hc).smul _
  · filter_upwards [hWR, hW, hW'] with i k1 k2 k3
    refine ⟨k1, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · exact (W' i).smul_mem _ (k3.1 _ (k3.2.1 _ hw))
    · obtain ⟨y, hy, h1, h2⟩ := k2 w hw
      obtain ⟨y', -, h3, h4⟩ := k2 y hy
      exact norm_resolventBump_sub_le (hA i) hρ hδ hδρ h1 h3 h4 h2
    · exact norm_resolventBump_le (hA i) hρ hγ k3.2.1 k3.2.2 k3.1 hw

end LGT

end
