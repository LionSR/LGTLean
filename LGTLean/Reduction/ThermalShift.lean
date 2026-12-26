/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ComplexShift
import LGTLean.Reduction.ProductVacuum.GaussLattice

/-!
# Complex shifts for Gibbs states with infinitely many states of a site

Let `ρ` be the Gibbs state of `H = u + ∑_k T_k` on the vectors in `ℓ²(𝔼 → κ)` that a projection `P`
fixes (`LGT.IsThermalFamily`), with a function `u ≥ 0` of the configuration that is not bounded, and
bounded `T_k`. Let `θ` be a real function of the configuration that every `T_k` changes by `± δ_k`.

**The theorem** (`LGT.IsThermalFamily.norm_mean_le_of_shift`). A bounded operator `O` that raises
`θ` by `c` satisfies `|ρ(O)| ≤ ‖O‖ e^{-c + β ∑_k ‖T_k‖ (cosh δ_k - 1)}`.

The energy `u` does not enter, so there is no condition on the size of the couplings in it. For a
conserved charge `Q = ∑_x q_x` one takes `θ = ∑_x φ_x q_x`: with constant `φ` the terms do not
change `θ`, and with a slowly varying `φ` the bound is an estimate of Mermin–Wagner type.

The file mentions no gauge theory and belongs in QICLean.
-/

open Finset ManyBody Matrix Filter LGT.ProductVacuum
open scoped InnerProductSpace lp Topology Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace IsThermalFamily

variable {𝔼 κ ι η : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype ι]
  {u : (𝔼 → κ) → ℝ} {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {β : ℝ} {ψ : η → ConfigL2 𝔼 κ}
  {lam p : η → ℝ} {z : ℝ}

/-- **The complex shift for a Gibbs state.** The function `lvl` is used for a cutoff only. -/
theorem norm_mean_le_of_shift (h : IsThermalFamily u (∑ k, T k) β ψ lam p z) (hβ : 0 < β)
    (hu : ∀ x, 0 ≤ u x) (hT : ∀ k, IsSelfAdjoint (T k)) {P : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hP : IsStarProjection P) (hPT : ∀ k, Commute P (T k)) (hPψ : ∀ k, P (ψ k) = ψ k)
    (hψ : ∀ x, P x = x → HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) {lvl : κ → ℝ}
    (hlvl : ∀ c, {x | lvl x ≤ c}.Finite)
    (hPl : ∀ x y, P (ketL2 y) x ≠ 0 → ∀ s, lvl (x s) = lvl (y s))
    (hPu : ∀ x y, P (ketL2 y) x ≠ 0 → u x = u y) {θ : (𝔼 → κ) → ℝ}
    (hPθ : ∀ x y, P (ketL2 y) x ≠ 0 → θ x = θ y) {δ : ι → ℝ}
    (hTθ : ∀ k x y, T k (ketL2 y) x ≠ 0 → |θ x - θ y| = δ k)
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c : ℝ}
    (hO : ∀ x y, O (ketL2 y) x ≠ 0 → θ x - θ y = c) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ ‖O‖ * Real.exp (-c + β * ∑ k, ‖T k‖ * (Real.cosh (δ k) - 1)) := by
  classical
  set F : ℕ → Finset κ := fun c ↦ (hlvl c).toFinset with hFdef
  have hmemF : ∀ x c, x ∈ F c ↔ lvl x ≤ c := fun x c ↦ by simp [hFdef]
  have hFe : ∀ x, ∀ᶠ c : ℕ in atTop, x ∈ F c := fun x ↦ by
    simp only [hmemF]
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop (lvl x)
  have hFcl : ∀ c, ∀ x ∈ F c, ∀ y, lvl y = lvl x → y ∈ F c := fun c x hx y hy ↦
    (hmemF y c).2 (hy.trans_le ((hmemF x c).1 hx))
  have htail := GaussLattice.tendsto_tail (F := F) h.orthonormal.1 (fun k ↦ (h.weight_pos k).le)
    h.hasSum.summable hFe
  have hTsum : IsSelfAdjoint (∑ k, T k) := isSelfAdjoint_sum _ fun k _ ↦ hT k
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a small weight outside
  have hf : Tendsto (fun t : ℝ ↦ 2 * ‖O‖ * √(2 * t + β * ‖∑ k, T k‖ * √t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ ↦ 2 * ‖O‖ * √(2 * t + β * ‖∑ k, T k‖ * √t) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, Real.sqrt_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht0, ht1⟩, htε⟩ : ∃ t : ℝ, (0 < t ∧ t < 1) ∧
      2 * ‖O‖ * √(2 * t + β * ‖∑ k, T k‖ * √t) ≤ ε :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
      (hf.eventually (ge_mem_nhds hε))).exists
  obtain ⟨N, hNt⟩ := (htail.eventually (ge_mem_nhds ht0)).exists
  set j := stateBox 𝔼 (F N) with hj
  have hcons : ∀ a, ∀ x, (∀ b, j b ≠ x) → P (ketL2 x) (j a) = 0 := fun a x hx ↦ by
    by_contra hne
    exact hx (fun s ↦ ⟨x s, hFcl N _ (a s).property _ (hPl _ _ hne s).symm⟩) rfl
  have hherm : ∀ {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, IsSelfAdjoint X →
      (compressMatrix j X).IsHermitian := fun hX ↦ by
    rw [IsHermitian, conjTranspose_compressMatrix, hX.adjoint_eq]
  set Q := compressMatrix j P with hQ
  have hQ2 : Q * Q = Q := by
    rw [hQ, ← compressMatrix_mul_of_conserve j hcons, hP.isIdempotentElem.eq]
  set H := diagonal (fun a ↦ (u (j a) : ℂ)) + ∑ k, compressMatrix j (T k) with hH
  have hHe : H = diagonal (fun a ↦ (u (j a) : ℂ)) + compressMatrix j (∑ k, T k) := by
    rw [hH, compressMatrix_sum]
  have hHh : H.IsHermitian := by
    rw [hHe]
    refine IsHermitian.add ?_ (hherm hTsum)
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    exact Complex.conj_ofReal _
  have hQT : ∀ {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, IsSelfAdjoint X → Commute P X →
      Commute Q (compressMatrix j X) := fun hX hc ↦
    commute_compressMatrix_of_conserve j hcons hP.isSelfAdjoint hX hc
  have hQH : Commute Q H := by
    rw [hHe]
    refine Commute.add_right (commute_diagonal_of_forall fun x y hxy ↦ ?_)
      (hQT hTsum (Commute.sum_right _ _ _ fun k _ ↦ hPT k))
    rw [hPu _ _ hxy]
  obtain ⟨hZ, hdist⟩ := h.norm_expectation_sub_trace_le hu hTsum hβ j hHe hHh
    (hherm hP.isSelfAdjoint) hQ2 hQH (fun k ↦ by
      rw [compressMatrix_mulVec_of_conserve j hcons, hPψ])
    (fun g hg ↦ hψ _ (apply_finiteL2_of_conserve j (fun a x hx h0 ↦
      hx (fun s ↦ ⟨x s, hFcl N _ (a s).property _ (hPl _ _ h0 s)⟩) rfl) hg)) ht0 ht1 hNt
  have key := norm_trace_gibbs_mul_le_of_shift (u := fun a ↦ u (j a)) (θ := fun a ↦ θ (j a))
    (T := fun k ↦ compressMatrix j (T k)) (P := Q) (O := compressMatrix j O) (δ := δ) (c := c)
    hβ.le (fun k ↦ hherm (hT k)) (fun k x y hxy ↦ hTθ k _ _ hxy) (hherm hP.isSelfAdjoint) hQ2
    (fun x y hxy ↦ hPu _ _ hxy) (fun k ↦ hQT (hT k) (hPT k)) (fun x y hxy ↦ hPθ _ _ hxy)
    fun x y hxy ↦ hO _ _ hxy
  have h1 := (hdist O hx₀).trans htε
  set Z := (Q * NormedSpace.exp (-(β • H))).trace with hZdef
  have hZn : 0 < ‖Z‖ := hZ.trans_le (Complex.re_le_norm Z)
  have h2 : ‖(Z⁻¹ • (Q * NormedSpace.exp (-(β • H))) * compressMatrix j O).trace‖ ≤
      ‖O‖ * Real.exp (-c + β * ∑ k, ‖T k‖ * (Real.cosh (δ k) - 1)) := by
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hZn, mul_comm]
    refine key.trans ?_
    have h3 : ∀ k, 0 ≤ Real.cosh (δ k) - 1 := fun k ↦ sub_nonneg.2 (Real.one_le_cosh _)
    gcongr
    · exact norm_compressMatrix_le j O
    · exact h3 _
    · exact norm_compressMatrix_le j _
    · exact Complex.re_le_norm Z
  calc ‖x₀‖ = ‖(Z⁻¹ • (Q * NormedSpace.exp (-(β • H))) * compressMatrix j O).trace +
        (x₀ - (Z⁻¹ • (Q * NormedSpace.exp (-(β • H))) * compressMatrix j O).trace)‖ := by
          rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h1)

end IsThermalFamily

end LGT

end
