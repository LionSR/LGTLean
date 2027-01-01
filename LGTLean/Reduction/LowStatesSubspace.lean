/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoVacua

/-!
# The low states in a smaller subspace

Let `H = d + T` have, on a subspace `K`, finitely many low states with energies in `[E₀, E₀ + δ]`
and the gap `Δ > δ` above `E₀` (`LGT.FluxTail.IsGappedGroundSpaceOn`).

`LGT.FluxTail.IsGappedGroundSpaceOn.mem_of_le`: **if `H` has as many low states in the same window
on a smaller subspace, for example a sector of a symmetry, then all low states lie in it.**

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

namespace IsGappedGroundSpaceOn

variable {X ι : Type*} [Fintype ι] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K K₂ : Submodule ℂ ℓ²(X, ℂ)} {Ψ Ψ₂ : ι → ℓ²(X, ℂ)} {E E₂ : ι → ℝ} {E₀ δ Δ : ℝ}
  {B : ℕ → Set X}

/-- **The low states of a subspace with as many low states in a smaller one** lie in the smaller
one. -/
theorem mem_of_le (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) (hB : ∀ M, (B M).Finite)
    (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)
    (hδ : δ < Δ) {Δ₂ : ℝ} (h₂ : IsGappedGroundSpaceOn K₂ d T Ψ₂ E₂ E₀ δ Δ₂) (hK : K₂ ≤ K) (j : ι) :
    Ψ j ∈ K₂ := by
  have h1 : Submodule.span ℂ (Set.range Ψ₂) ≤ Submodule.span ℂ (Set.range Ψ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h.mem_span_of_eigen hB hmono hex hBK (hK (h₂.mem i))
      (by linarith [h₂.energy_le i]) (h₂.eigen i)
  have h2 : Submodule.span ℂ (Set.range Ψ₂) = Submodule.span ℂ (Set.range Ψ) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
    refine Submodule.eq_of_le_of_finrank_eq h1 ?_
    rw [finrank_span_eq_card h.orthonormal.linearIndependent,
      finrank_span_eq_card h₂.orthonormal.linearIndependent]
  have h3 : Submodule.span ℂ (Set.range Ψ₂) ≤ K₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h₂.mem i
  exact h3 (h2 ▸ Submodule.subset_span ⟨j, rfl⟩)

end IsGappedGroundSpaceOn

end FluxTail

end LGT

end
