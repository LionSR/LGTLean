/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactPeterWeyl

/-!
# Vectors that transform like a component of an irreducible representation

Let `A` be an irreducible matrix representation of a group `G`. A vector `z` of another
representation `B` *transforms like the component `i₀` of `A`* if every relation
`Σ_g c_g A(g)_{i i₀} = 0` for all `i`, with finitely many coefficients `c_g`, implies
`Σ_g c_g B(g) z = 0`. This condition is linear in `z`, and it needs neither the other components of
the multiplet nor an integral over the group. If `B` is irreducible and not equivalent to `A`, only
`z = 0` satisfies it (`LGT.CompactGroup.eq_zero_of_transforms_like`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The orbit of a nonzero vector spans an irreducible representation. -/
theorem exists_sum_mulVec_eq (A : G →* Matrix m m ℂ) [(mulVecRepresentation A).IsIrreducible]
    {u : m → ℂ} (hu : u ≠ 0) (w : m → ℂ) : ∃ c : G →₀ ℂ, (c.sum fun g r ↦ r • (A g *ᵥ u)) = w := by
  let Φ : (G →₀ ℂ) →ₗ[ℂ] (m → ℂ) := Finsupp.linearCombination ℂ fun g ↦ A g *ᵥ u
  let S : Subrepresentation (mulVecRepresentation A) :=
    { toSubmodule := LinearMap.range Φ
      apply_mem_toSubmodule := by
        rintro h _ ⟨c, rfl⟩
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c c' hc hc' => rw [map_add, map_add]; exact add_mem hc hc'
        | single g r =>
          refine ⟨Finsupp.single (h * g) r, ?_⟩
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
          change _ = r • (A h *ᵥ (A g *ᵥ u))
          rw [Matrix.mulVec_mulVec, map_mul] }
  have hS : S = ⊤ := by
    refine (eq_bot_or_eq_top S).resolve_left fun h ↦ hu ?_
    have h1 : u ∈ S.toSubmodule := ⟨Finsupp.single 1 1, by
      rw [Finsupp.linearCombination_single, map_one, Matrix.one_mulVec, one_smul]⟩
    rw [h] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  have h1 : w ∈ S.toSubmodule := by
    rw [hS]
    exact Submodule.mem_top
  exact h1

/-- **A vector of an irreducible representation `B` that transforms like a component of an
inequivalent irreducible representation `A` vanishes.** -/
theorem eq_zero_of_transforms_like (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)
    [(mulVecRepresentation A).IsIrreducible] [(mulVecRepresentation B).IsIrreducible]
    [IsEmpty ((mulVecRepresentation A).Equiv (mulVecRepresentation B))] {u : m → ℂ} (hu : u ≠ 0)
    {z : n → ℂ} (h : ∀ c : G →₀ ℂ, (c.sum fun g r ↦ r • (A g *ᵥ u)) = 0 →
      (c.sum fun g r ↦ r • (B g *ᵥ z)) = 0) : z = 0 := by
  let Φ : (G →₀ ℂ) →ₗ[ℂ] (m → ℂ) := Finsupp.linearCombination ℂ fun g ↦ A g *ᵥ u
  let Ψ : (G →₀ ℂ) →ₗ[ℂ] (n → ℂ) := Finsupp.linearCombination ℂ fun g ↦ B g *ᵥ z
  have hΦ : Function.Surjective Φ := fun w ↦ exists_sum_mulVec_eq A hu w
  obtain ⟨σ, hσ⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hΦ)
  let T : (m → ℂ) →ₗ[ℂ] (n → ℂ) := Ψ ∘ₗ σ
  have hT : ∀ c, T (Φ c) = Ψ c := fun c ↦ by
    have h1 : Φ (σ (Φ c) - c) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hσ (Φ c)
    have h2 : Ψ (σ (Φ c) - c) = 0 := h _ h1
    rwa [map_sub, sub_eq_zero] at h2
  have hAB : ∀ k, B k * LinearMap.toMatrix' T = LinearMap.toMatrix' T * A k := fun k ↦ by
    refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
    obtain ⟨c, rfl⟩ := hΦ w
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    change Matrix.toLin' (B k) (T (Φ c)) = T (Matrix.toLin' (A k) (Φ c))
    rw [hT]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' => simp only [map_add, hc, hc']
    | single g r =>
      have h1 : Matrix.toLin' (A k) (Φ (Finsupp.single g r)) = Φ (Finsupp.single (k * g) r) := by
        simp only [Φ, Finsupp.linearCombination_single, map_smul, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, map_mul]
      rw [h1, hT]
      simp only [Ψ, Finsupp.linearCombination_single, map_smul, Matrix.toLin'_apply,
        Matrix.mulVec_mulVec, map_mul]
  have h1 := FiniteFourier.eq_zero_of_isEmpty_equiv A B hAB
  have h2 : T = 0 := LinearMap.toMatrix'.injective (h1.trans (map_zero _).symm)
  have h3 := hT (Finsupp.single 1 1)
  rw [h2, LinearMap.zero_apply] at h3
  simpa [Ψ, Finsupp.linearCombination_single] using h3.symm

end CompactGroup

end LGT
