/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternVacua
import LGTLean.Reduction.SectorBounds

/-!
# The lowest level of the unperturbed energies after a perturbation

Let `H = ∑_b h_b + ∑_X V_X`, and let a unitary operator `U` bring `H` to the form `E + ∑_b h_b` up
to the relative error `r` and the error `η` (`LGT.PatternGap.IsTransform`). Let `F` be a closed
subspace that all local operators preserve, for a gauge theory the gauge-invariant states. Among the
configurations that occur in `F` let finitely many `p_i` have the lowest value `m₁` of `∑_b h_b`,
and let the value be at least `m₂` on all others.

`LGT.PatternGap.IsTransform.exists_isGappedGroundSpaceOn_level`: **if
`(1 + r) m₁ + η < (1 - r) m₂ - η`, then `H` has on `F` exactly as many low eigenvectors as there are
`p_i`**, with energies in an interval of the length `2 r m₁ + 2 η`, and the gap `(1 - r) (m₂ - m₁)`
above the lower end of the interval. The unperturbed level is degenerate; the perturbation can split
it, and the splitting is not resolved.

For `m₁ = 0` this is contained in
`LGT.PatternGap.IsTransform.exists_isGappedGroundSpaceOn_window`. The file mentions no gauge theory
and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.FluxTail LGT.LocalCutoff LGT.UniformTrotter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [Fintype ι]
  {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {κ₀ η r E : ℝ}
  {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)}

/-- **The low states of the lowest level.** See the module docstring. -/
theorem IsTransform.exists_isGappedGroundSpaceOn_level (hT : IsTransform h I J 𝒞 V κ₀ η r U E)
    {A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hUA : IsEquivalent (fun x ↦ ∑ b, h b x) U A A')
    (hr1 : r ≤ 1) (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, star A ∈ 𝒞 X) (hVm : ∀ X, V X ∈ 𝒞 X)
    (hVs : ∀ X, IsSelfAdjoint (V X)) {p : ι → 𝔼 → κ} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
    {D : ℕ → Set (𝔼 → κ)} (hp : Function.Injective p)
    (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ))) (hpF : ∀ i, ketL2 (p i) ∈ F)
    (hF𝒞 : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F)
    (hphase : ∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F)
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = ∑ b, h b x)
    (hFS : ∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) (hD : ∀ M, (D M).Finite) (hDmono : Monotone D)
    (hDex : ∀ x, ∃ M, x ∈ D M) {m₁ m₂ : ℝ} (hm₁ : ∀ i, ∑ b, h b (p i) = m₁) (hm : m₁ ≤ m₂)
    (hm₂ : ∀ χ ∈ F, ∀ x, χ x ≠ 0 → (∀ i, p i ≠ x) → m₂ ≤ ∑ b, h b x)
    (hlt : (1 + r) * m₁ + η < (1 - r) * m₂ - η) :
    ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E' : ι → ℝ),
      IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E' (E + (1 - r) * m₁ - η)
        (2 * r * m₁ + 2 * η) ((1 - r) * (m₂ - m₁)) := by
  classical
  have hU := hT.mem_unitary
  have : CompleteSpace F := hFc.completeSpace_coe
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).1
  have hadj : ∀ ψ φ, ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ := fun ψ φ ↦
    ContinuousLinearMap.adjoint_inner_left U φ ψ
  have hUn : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, ← hadj, hU2, ← @norm_eq_sqrt_re_inner ℂ]
  have hUF' : ∀ ψ ∈ F, star U ψ ∈ F := star_apply_mem_of_forall h𝒞 hT.map_mem hFc hF𝒞
  -- the trial states
  let e : ι → ConfigL2 𝔼 κ := fun i ↦ star U (ketL2 (p i))
  have hUe : ∀ i, U (e i) = ketL2 (p i) := fun i ↦ hU1 _
  have he : LinearIndependent ℂ e := by
    refine LinearIndependent.of_comp (U : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) ?_
    have h1 : (U : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) ∘ e = fun i ↦ ketL2 (p i) := funext hUe
    rw [h1, Fintype.linearIndependent_iff]
    intro g hg i
    have h2 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ⟪ketL2 (p i), ψ⟫_ℂ) hg
    simp only [inner_sum, inner_smul_right, inner_ketL2, inner_zero_right] at h2
    have h3 : ∀ j, g j * ketL2 (p j) (p i) = if j = i then g j else 0 := fun j ↦ by
      rw [ketL2_apply]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, hp.eq_iff, Ne.symm hj]
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2
  have heL : ∀ w ∈ Submodule.span ℂ (Set.range e), ∀ x, (∀ i, p i ≠ x) → U w x = 0 := by
    intro w hw x hx
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hUe, ketL2_apply, ite_eq_right fun h ↦ hx i h.symm]
    | zero => rw [map_zero]; rfl
    | add y z _ _ hy hz => rw [map_add, lp.coeFn_add, Pi.add_apply, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, lp.coeFn_smul, Pi.smul_apply, hy, smul_zero]
  have hTF : ∀ ψ ∈ F, (∑ X, V X) ψ ∈ F := fun ψ hψ ↦ by
    rw [_root_.sum_apply]
    exact Submodule.sum_mem _ fun X _ ↦ hF𝒞 X _ (hVm X) ψ hψ
  have hTs : IsSelfAdjoint (∑ X, V X) := isSelfAdjoint_sum _ fun X _ ↦ hVs X
  -- the bound of the form from below
  have hlow : ∀ {c : ℝ} (w : ConfigL2 𝔼 κ), (∀ x, U w x ≠ 0 → c ≤ ∑ b, h b x) →
      ∀ z : ConfigL2 𝔼 κ, (∀ x, z x = (∑ b, h b x : ℝ) * w x + (∑ X, V X) w x) →
        (E + (1 - r) * c - η) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := fun {c} w hc z hz ↦ by
    obtain ⟨h2, h3⟩ := hT.form w (z - (∑ X, V X) w) fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
    rw [sub_add_cancel] at h3
    have h5 : c * ‖w‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖U w x‖ ^ 2 := by
      rw [← hUn w, ← tsum_norm_sq, ← tsum_mul_left]
      refine ((FluxTail.summable_norm_sq _).mul_left c).tsum_le_tsum (fun x ↦ ?_) h2
      by_cases hx : U w x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right (hc x hx) (sq_nonneg _)
    nlinarith [(abs_le.1 h3).1, mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hr1)]
  have hall : ∀ w ∈ F, ∀ x, U w x ≠ 0 → m₁ ≤ ∑ b, h b x := fun w hw x hx ↦ by
    by_cases hxp : ∃ i, p i = x
    · obtain ⟨i, rfl⟩ := hxp
      exact (hm₁ i).ge
    · exact hm.trans (hm₂ _ (hT.map_mem F hFc hF𝒞 w hw) x hx fun i hi ↦ hxp ⟨i, hi⟩)
  obtain ⟨Ψ, E', hΨ⟩ := exists_isGappedGroundSpaceOn_of_trialStates (K := F)
    (d := fun x ↦ ∑ b, h b x) (T := ∑ X, V X) hd' hdd hFS hTs hTF hphase hD hDmono hDex
    (fun i ↦ hUF' _ (hpF i)) he (m := E + (1 - r) * m₁ - η) (μ := E + (1 + r) * m₁ + η)
    (γ := E + (1 - r) * m₂ - η) (by linarith)
    (fun w hw ↦ by
      have h1 : ∀ x, (((m₁ : ℝ) : ℂ) • U w) x = ((∑ b, h b x : ℝ) : ℂ) * U w x := fun x ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hx : ∃ i, p i = x
        · obtain ⟨i, rfl⟩ := hx
          rw [hm₁]
        · rw [heL w hw x fun i hi ↦ hx ⟨i, hi⟩, mul_zero, mul_zero]
      obtain ⟨φ, hφ⟩ := hUA.exists_star (U w) _ h1
      rw [hU2] at hφ
      refine ⟨φ + (∑ X, V X) w, fun x ↦ by rw [lp.coeFn_add, Pi.add_apply, hφ], ?_⟩
      obtain ⟨-, h3⟩ := hT.form w φ hφ
      have h4 : ∑' x, (∑ b, h b x) * ‖U w x‖ ^ 2 = m₁ * ‖w‖ ^ 2 := by
        rw [← hUn w, ← tsum_norm_sq, ← tsum_mul_left]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : ∃ i, p i = x
        · obtain ⟨i, rfl⟩ := hx
          rw [hm₁]
        · rw [heL w hw x fun i hi ↦ hx ⟨i, hi⟩]; simp
      rw [h4] at h3
      linarith [(abs_le.1 h3).2])
    (fun w hw z hz ↦ hlow w (hall w hw) z hz)
    (fun w hwF hwe z hz ↦ hlow w (fun x hx ↦ hm₂ _ (hT.map_mem F hFc hF𝒞 w hwF) x hx
      fun i hi ↦ hx (by rw [← hi, ← inner_ketL2, ← hadj]; exact hwe i)) z hz)
  refine ⟨Ψ, E', ?_⟩
  convert hΨ using 1 <;> ring

end PatternGap

end LGT

end
