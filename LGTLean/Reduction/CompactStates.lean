/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutantNet
import LGTLean.Net.State
import LGTLean.Reduction.PositiveEnergy

/-!
# Convergent subsequences of states on the local operators

Let `𝔄` be a net of algebras of bounded operators on `ℓ²(X)` over countably many sites, and let
`ψ_n` be normalized vectors. The space of states of the C*-algebra of the local operators is not
sequentially compact in general. It is enough that for every finite region `Y` there are sets `B_k`
of configurations, such that the operators `1_{B_k} A 1_{B_k}`, `A` localized in `Y`, lie in a
finite-dimensional space, and that the weight of the `ψ_n` outside `B_k` tends to zero as `k → ∞`,
uniformly in `n`. Then a subsequence of the states `⟨ψ_n, · ψ_n⟩` converges on every element of the
algebra (`LGT.FluxTail.exists_tendsto_vectorState_of_fg`).

`LGTLean/Reduction/LimitState.lean` applies this to the fluxes on the links of a lattice, and
`LGTLean/Reduction/ConfigLimitState.lean` to sites with any set of states.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology ManyBody ManyBody.LocalNet
open scoped lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X E : Type*}

/-- The compression of a state to a set of configurations that contains all but the weight `δ`. -/
theorem norm_vectorFunctional_sub_cut_le {ψ : ℓ²(X, ℂ)} (hψ : ‖ψ‖ = 1) {B : Set X} {δ : ℝ}
    (hδ : ‖cut Bᶜ ψ‖ ^ 2 ≤ δ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖vectorFunctional ψ A - vectorFunctional ψ (cut B * A * cut B)‖ ≤ 2 * ‖A‖ * √δ := by
  refine (norm_vectorFunctional_sub_compress_le ψ A (isSelfAdjoint_cut B)
    (norm_cut_apply_le B ψ)).trans ?_
  rw [hψ, one_mul, sub_cut_apply]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hδ) (by positivity)

/-- **Compactness.** Let the set of sites be countable. For every region `Y` let the compressions of
the operators in `𝔄_Y` to the sets `B k Y` span finite-dimensional spaces, and let the weight of the
normalized vectors `ψ_n` outside `B k Y` be at most `δ k Y`, where `δ k Y → 0` as `k → ∞`. Then
there is a subsequence along which `⟨ψ_n, A ψ_n⟩` converges for every element `A` of the C*-algebra
of the local operators. -/
theorem exists_tendsto_vectorState_of_fg [Countable E]
    {𝔄 : LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} (h𝔄 : 𝔄.IsCommutantNet)
    {B : ℕ → Finset E → Set X}
    (hfg : ∀ k Y, ∃ W : Submodule ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), W.FG ∧
      ∀ A ∈ 𝔄.region Y, cut (B k Y) * A * cut (B k Y) ∈ W)
    {ψ : ℕ → ℓ²(X, ℂ)} (hψ : ∀ n, ‖ψ n‖ = 1) {δ : ℕ → Finset E → ℝ}
    (hδ : ∀ Y, Tendsto (fun k ↦ δ k Y) atTop (𝓝 0))
    (hw : ∀ k Y n, ‖cut (B k Y)ᶜ (ψ n)‖ ^ 2 ≤ δ k Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ω : starQuasiLocal h𝔄 →L[ℂ] ℂ,
      ∀ A, Tendsto (fun n ↦ vectorState _ (ψ (φ n)) A) atTop (𝓝 (ω A)) := by
  classical
  choose W hW hWA using fun p : Finset E × ℕ ↦ hfg p.2 p.1
  choose G hG using hW
  obtain ⟨φ, hφ, hlim⟩ := exists_strictMono_forall_exists_tendsto
    (D := ⋃ p, (G p : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))))
    (Set.countable_iUnion fun p ↦ (G p).countable_toSet)
    (ρ := fun n ↦ vectorFunctional (ψ n)) (C := 1) fun n ↦ by
      simpa [hψ n] using norm_vectorFunctional_le (ψ n)
  have hA : ∀ A ∈ starQuasiLocal h𝔄,
      ∃ a, Tendsto (fun n ↦ vectorFunctional (ψ (φ n)) A) atTop (𝓝 a) := by
    refine fun A hA ↦ hlim A fun ε hε ↦ ?_
    obtain ⟨Y, B', hB, hAB⟩ := exists_norm_sub_lt _ hA (half_pos hε)
    -- the accuracy that is needed for `Y` and `B'`
    have h0 : Tendsto (fun k : ℕ ↦ 2 * ‖B'‖ * √(δ k Y)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto _).comp (hδ Y)).const_mul (2 * ‖B'‖)
    obtain ⟨k, hk⟩ := (h0.eventually_le_const (half_pos hε)).exists
    refine ⟨cut (B k Y) * B' * cut (B k Y), ?_, fun n ↦ ?_⟩
    · refine Submodule.span_mono (Set.subset_iUnion _ (Y, k)) ?_
      rw [hG]
      exact hWA (Y, k) _ hB
    · have h1 : ‖vectorFunctional (ψ n) A - vectorFunctional (ψ n) B'‖ ≤ ε / 2 := by
        rw [← map_sub]
        refine (norm_vectorFunctional_apply_le _ _).trans ?_
        rw [hψ n, one_pow, mul_one]
        exact hAB.le
      have h2 := norm_vectorFunctional_sub_cut_le (hψ n) (hw k Y n) B'
      exact (norm_sub_le_norm_sub_add_norm_sub _ (vectorFunctional (ψ n) B') _).trans
        ((add_le_add h1 (h2.trans hk)).trans_eq (add_halves ε))
  choose a ha using fun A : starQuasiLocal h𝔄 ↦ hA A A.property
  exact ⟨φ, hφ, continuousLinearMapOfTendsto (fun n ↦ vectorState _ (ψ (φ n)))
    (tendsto_pi_nhds.2 ha), ha⟩

end FluxTail

end LGT

end
