/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxSpectrum

/-!
# Several nearly degenerate lowest eigenvalues and a gap

`ManyBody.HasLowEigenspace A n E₀ δ Δ`: the self-adjoint operator `A` has exactly `n` eigenvalues,
counted with multiplicity, below `E₀ + Δ`; they lie in `[E₀, E₀ + δ]`, and the rest of the spectrum
is in `[E₀ + Δ, ∞)`. For `n = 1` and `δ = 0` this is `ManyBody.IsGappedOperator`.

`ManyBody.IsCompactResolvent.hasLowEigenspace` derives it from the Rayleigh bounds at the levels
`0`, `n - 1` and `n`.

The file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **Exactly `n` eigenvalues below a gap**: orthonormal eigenvectors `Ω_i`, `i < n`, with
eigenvalues in `[E₀, E₀ + δ]`; every eigenvector with an eigenvalue below `E₀ + Δ` is a combination
of them, and the other points of the spectrum are real numbers at least `E₀ + Δ`. -/
structure HasLowEigenspace [CompleteSpace 𝓗] (A : 𝓗 →ₗ.[ℂ] 𝓗) (n : ℕ) (E₀ δ Δ : ℝ) : Prop where
  isSelfAdjoint : IsSelfAdjoint A
  exists_low : ∃ (Ω : Fin n → 𝓗) (E : Fin n → ℝ), Orthonormal ℂ Ω ∧
    (∀ i, (Ω i, (E i : ℂ) • Ω i) ∈ A.graph) ∧ (∀ i, E₀ ≤ E i ∧ E i ≤ E₀ + δ) ∧
    (∀ (x : 𝓗) (e : ℝ), e < E₀ + Δ → (x, (e : ℂ) • x) ∈ A.graph →
      x ∈ Submodule.span ℂ (Set.range Ω)) ∧
    ∀ z ∈ spectrumSet A, (∃ i, z = E i) ∨ ∃ t : ℝ, z = t ∧ E₀ + Δ ≤ t

namespace IsCompactResolvent

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ}
  {R : 𝓗 →L[ℂ] 𝓗}

/-- **The low eigenvalues from the Rayleigh bounds** at the levels `0`, `n - 1` and `n`. -/
theorem hasLowEigenspace [CompleteSpace 𝓗] (h : IsCompactResolvent J T s R)
    (hJ : Function.Injective J) {n : ℕ} {E₀ δ Δ : ℝ}
    (h0 : ∀ e ∈ ritzBounds J T 0, E₀ ≤ e)
    (h1 : ∀ ε > 0, ∃ e ∈ ritzBounds J T (n - 1), e ≤ E₀ + δ + ε)
    (h2 : ∀ e ∈ ritzBounds J T n, E₀ + Δ ≤ e) :
    HasLowEigenspace (operatorOn J T).closure n E₀ δ Δ := by
  have hbdd : ∀ k, BddBelow (ritzBounds J T k) := fun k ↦
    ⟨E₀, fun e he ↦ h0 e (ritzBounds_anti k.zero_le he)⟩
  have hne : ∀ i : Fin n, (ritzBounds J T i).Nonempty := fun i ↦ by
    obtain ⟨e, he, -⟩ := h1 1 one_pos
    exact ⟨e, ritzBounds_anti (Nat.le_sub_one_of_lt i.isLt) he⟩
  have hhigh : ∀ k, n ≤ k → (ritzBounds J T k).Nonempty → E₀ + Δ ≤ ritzValue J T k :=
    fun k hk hk' ↦ le_csInf hk' fun e he ↦ h2 e (ritzBounds_anti hk he)
  obtain ⟨v, hv, -⟩ := h.exists_hilbertBasis_ritzValue hJ
  let ι : Fin n → {k | (ritzBounds J T k).Nonempty} := fun i ↦ ⟨i, hne i⟩
  have hι : Function.Injective ι := fun i j hij ↦ Fin.ext (congrArg Subtype.val hij)
  refine ⟨h.isSelfAdjoint_closure, fun i ↦ v (ι i), fun i ↦ ritzValue J T i,
    v.orthonormal.comp ι hι, fun i ↦ hv (ι i), fun i ↦ ⟨le_csInf (hne i) fun e he ↦
      h0 e (ritzBounds_anti (Nat.zero_le _) he), le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
    fun x e he hx ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨e, he, hle⟩ := h1 ε hε
    exact (csInf_le (hbdd i) (ritzBounds_anti (Nat.le_sub_one_of_lt i.isLt) he)).trans hle
  · -- the coefficients of the higher eigenvectors vanish
    have hc : ∀ k : {k | (ritzBounds J T k).Nonempty}, n ≤ k.val → ⟪v k, x⟫_ℂ = 0 := fun k hk ↦ by
      have h3 := h.inner_symm_of_mem_graph (hv k) hx
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h3
      by_contra h4
      have h5 := Complex.ofReal_injective (mul_right_cancel₀ h4 h3)
      linarith [hhigh k.val hk k.property]
    have h3 : x = ∑ i, ⟪v (ι i), x⟫_ℂ • v (ι i) := by
      refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
      rw [v.repr_apply_apply, v.repr_apply_apply]
      by_cases hk : k.val < n
      · have h4 : k = ι ⟨k.val, hk⟩ := Subtype.ext rfl
        rw [h4]
        exact ((v.orthonormal.comp ι hι).inner_right_fintype (fun i ↦ ⟪v (ι i), x⟫_ℂ) _).symm
      · rw [hc k (not_lt.1 hk), inner_sum]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        rw [inner_smul_right, v.orthonormal.2 fun h4 ↦ hk (by rw [h4]; exact i.isLt), mul_zero]
    rw [h3]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [h.spectrumSet_eq hJ] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    by_cases hkn : k < n
    · exact .inl ⟨⟨k, hkn⟩, rfl⟩
    · exact .inr ⟨_, rfl, hhigh k (not_lt.1 hkn) hk⟩

end IsCompactResolvent

end ManyBody

end
