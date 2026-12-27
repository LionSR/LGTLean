/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GappedLimitState
import LGTLean.Reduction.ConfigLimitState

/-!
# Limits of vectors for sites with finitely many states

For countably many sites with finitely many states each, every sequence of unit vectors has a
subsequence along which the expectations of all quasi-local operators converge to those of a state
(`ManyBody.exists_subseq_limitState`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT LGT.FluxTail
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

/-- **Compactness of the states**, for countably many sites with finitely many states. -/
theorem exists_subseq_limitState {𝔼 κ : Type*} [Countable 𝔼] [Finite κ] {ψ : ℕ → ConfigL2 𝔼 κ}
    (hψ : ∀ n, ‖ψ n‖ = 1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ, ω 1 = 1 ∧
        ∀ X, Tendsto (fun n ↦ ⟪ψ (φ n), X.val (ψ (φ n))⟫_ℂ) atTop (𝓝 (ω X)) := by
  classical
  have := Fintype.ofFinite κ
  have ht : IsTightConfig ψ := fun e ε hε ↦ ⟨Finset.univ, fun n ↦ by
    have h1 : {x : 𝔼 → κ | x e ∉ (Finset.univ : Finset κ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Finset.mem_univ _)
    rw [h1]
    have h2 : cut (∅ : Set (𝔼 → κ)) (ψ n) = 0 := lp.ext (funext fun x ↦
      cut_apply_of_notMem (Set.notMem_empty x) _)
    rw [h2, norm_zero]
    simpa using hε.le⟩
  obtain ⟨φ, hφ, ω₀, h1⟩ := ht.exists_tendsto_vectorState hψ
  obtain ⟨ω, hω1, hω⟩ := exists_limitState (l := atTop) (u := fun n ↦ ψ (φ n)) (fun n ↦ hψ _)
    fun S₀ X _ ↦ ⟨_, h1 ⟨X.val, X.property⟩⟩
  exact ⟨φ, hφ, ω, hω1, hω⟩

end ManyBody

end
