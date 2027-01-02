/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Joint

/-!
# The comparison with a common reference column

Only the odd column is rescaled. The Griffiths factor in its ratio
inequality is the ordinary even column of the same graph.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {J : Type} [Fintype J] [DecidableEq J]
  {h g : (J → ZMod 2) → ℝ} {H : (Option J → ZMod 2) → ℝ}

local notation "𝕁" => J → ZMod 2

theorem Joint.realized (hj : Joint h g) : Realized h := by
  obtain ⟨_, H, _, hr, _, he, _⟩ := hj
  obtain ⟨h₀, V, E, fV, dV, fE, e, src, dst, t, c, hc, ht, ht', hw⟩ := hr
  let j : J ↪ V := ⟨e ∘ some, e.injective.comp (fun _ _ ↦ Option.some.inj)⟩
  refine ⟨by rw [← he, mark_zero, h₀], V, E, fV, dV, fE, j, src, dst, t, c, hc, ht, ht', fun u ↦ ?_⟩
  rw [← he, hw]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [chi, Fintype.prod_option, chi]
  simp only [mark, Option.elim, ite_true, one_mul]
  rfl

theorem Joint.zero (hj : Joint h g) : g 0 = 0 := by
  obtain ⟨_, H, c, hr, hc, _, he⟩ := hj
  have hc' := (he 0).symm
  rw [mark_single, hr.singleton] at hc'
  exact (mul_eq_zero.mp hc').resolve_left hc.ne'

theorem Joint.comparison (hj : Joint h g) {X : Type}
    [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : 𝕁 → X) : HasComparison g f := by
  obtain ⟨_, H, c, hr, hc, _, he⟩ := hj
  obtain ⟨h₀, V, E, fV, dV, fE, e, src, dst, t, r, hp, ht, _, hw⟩ := hr
  let j : J ↪ V := ⟨e ∘ some, e.injective.comp (fun _ _ ↦ Option.some.inj)⟩
  have hr' : r = ∑ σ, weight src dst t σ := by simpa [h₀] using hw 0
  have hb (u : 𝕁) : H (mark 1 u) =
      mean src dst t (chi (push univ j u + Pi.single (e none) 1)) := by
    have hu : push univ e (mark 1 u) = push univ j u + Pi.single (e none) 1 := by
      rw [push, Fintype.sum_option, add_comm]
      rfl
    rw [← hu, mean_eq, ← hr', eq_div_iff hp.ne', mul_comm, hw]
    simp only [chi_push]
  apply HasComparison.unscale hc
  simp only [← he, hb]
  exact terminal_spin_poincare j ht (Pi.single (e none) 1) f

theorem Joint.ratios (hj : Joint h g) : HasRatios g h := by
  obtain ⟨_, H, c, hr, hc, he, hg⟩ := hj
  have hp := hr.bounds.1
  constructor
  · intro u
    have ht := hp.1 (mark 1 u)
    rw [hg] at ht
    exact nonneg_of_mul_nonneg_right ht hc
  intro u v
  have ht := hp.2 (mark 1 u) (mark 0 v)
  rw [mark_add, add_zero, he, hg, hg, mul_assoc] at ht
  exact le_of_mul_le_mul_left ht hc

end LGT.Ising.Boundary
