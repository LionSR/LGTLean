/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Bonds

/-!
# An auxiliary terminal for the odd sector

Observe one further spin. The moments without it give h, those
including it give g up to normalization. It is essential that the
two columns come from the same graph.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J : Type} [Fintype J] [DecidableEq J]
  {h g : (J → ZMod 2) → ℝ} {H : (Option J → ZMod 2) → ℝ}

local notation "𝕁" => J → ZMod 2

/-- Add one source at the auxiliary terminal if z = 1. -/
def mark (z : ZMod 2) (u : 𝕁) (i : Option J) := i.elim z u

omit [Fintype J] [DecidableEq J] in
theorem mark_add (z t : ZMod 2) (u v : 𝕁) :
    mark z u + mark t v = mark (z + t) (u + v) := by
  funext i
  cases i <;> rfl

omit [Fintype J] [DecidableEq J] in
theorem mark_zero : mark 0 (0 : 𝕁) = 0 := by
  funext i
  cases i <;> rfl

omit [Fintype J] in
theorem mark_single : mark 1 (0 : 𝕁) = Pi.single none 1 := by
  ext i
  cases i <;> simp [mark]

omit [Fintype J] in
theorem mark_pair (x y : J) :
    mark 0 (pairCharge x y) = pairCharge (some x) (some y) := by
  ext i
  cases i <;> simp [mark, pairCharge, Pi.single_apply, Option.elim]

omit [Fintype J] in
theorem mark_source (x : J) :
    mark 1 (Pi.single x 1) = pairCharge none (some x) := by
  ext i
  cases i <;> simp [mark, pairCharge, Pi.single_apply, Option.elim]

/-- Joint finite representation with the two columns normalized independently. -/
def Joint (h g : 𝕁 → ℝ) : Prop :=
  (∑ u, g u) = 1 ∧ ∃ (H : (Option J → ZMod 2) → ℝ) (c : ℝ), Realized H ∧ 0 < c ∧
    (∀ u, H (mark 0 u) = h u) ∧ (∀ u, H (mark 1 u) = c * g u)

omit [DecidableEq J] in
theorem Realized.singleton (hr : Realized h) [DecidableEq J] (x : J) :
    h (Pi.single x 1) = 0 := by
  obtain ⟨_, V, E, fV, dV, fE, e, src, dst, t, c, hc, _, _, he⟩ := hr
  have hw (σ : V → ℤˣ) : weight src dst t (-σ) = weight src dst t σ := by
    simp [weight_apply, bond_apply]
  have hs := Equiv.sum_comp (Equiv.neg (V → ℤˣ))
    (fun σ ↦ chi (Pi.single x 1) (σ ∘ e) * weight src dst t σ)
  simp only [Equiv.neg_apply, hw, chi_single, Function.comp_apply, Pi.neg_apply, Units.val_neg,
    Int.cast_neg, neg_mul, sum_neg_distrib] at hs
  have he' := he (Pi.single x 1)
  simp only [chi_single, Function.comp_apply] at he'
  exact (mul_eq_zero.mp (show c * h (Pi.single x 1) = 0 by linarith only [he', hs])).resolve_left
    hc.ne'

theorem HasComparison.unscale {X : Type} [PseudoMetricSpace X] {f : 𝕁 → X}
    {c : ℝ} (hc : 0 < c) (hs : HasComparison (fun u ↦ c * h u) f) : HasComparison h f := by
  let k := c ^ 2
  have hk : 0 < k := sq_pos_of_pos hc
  have ho (x y) : overlap (fun u ↦ c * h u) x y = k * overlap h x y := by
    simp only [overlap, mul_sum, k]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hl (x y) : pairLoad univ (fun u ↦ c * h u) x y = k * pairLoad univ h x y := by
    simp only [pairLoad, ho, ← mul_max_of_nonneg _ _ hk.le, ← mul_add, ← mul_sum]
  have he (x y) : edgeEnergy (fun u ↦ c * h u) f x y = k * edgeEnergy h f x y := by
    simp only [edgeEnergy, conductance, mul_pow, ← mul_min_of_nonneg _ _ (sq_nonneg c),
      k, mul_sum, mul_assoc]
  have hw : weightedPairs univ (fun u ↦ c * h u) f = k ^ 2 * weightedPairs univ h f := by
    simp only [weightedPairs, hl, he, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hd : spread (fun u ↦ c * h u) f = k ^ 2 * spread h f := by
    simp only [spread, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by unfold k; ring
  unfold HasComparison at hs ⊢
  rw [hw, hd] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  linarith only [hs]

end LGT.Ising.Boundary
