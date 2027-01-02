/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Routing

/-!
# Routing pair moves on the square torus

Let `V = (ℤ/L)²`, written `Fin 2 → ZMod L`. Subsets of a finite set `V` are written as indicator
functions `u : V → ZMod 2`, so that symmetric difference is addition, and
`pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`). For a function `h` of subsets
and a map `f` to a metric space, `directedEnergy h f x y = ∑_u h(u)² dist(f u, f(u + δ_x + δ_y))²`
is the energy of the moves by `{x, y}`, and `pairEnergy univ h f` is the sum over all pairs `x, y`
of the energies with the smaller weight `min (h(u)², h(u + δ_x + δ_y)²)`.

Assume `AxisBound h m`: `m² h(u)² ≤ h(u + δ_x + δ_y)²` for all `u` and all `x, y` in the same row or
column. Then `m² pairEnergy ≤ 2 L⁴ (A₀ + A₁)`, where `A_μ` is the sum of the energies of the moves
by nearest neighbours in direction `μ`. A pair is joined through the corner that shares one
coordinate with each of its ends, and each half is a path along an axis. Since one sums over all
translates of a path, each of its steps contributes exactly the sum over the parallel bonds.

## Main definitions

* `LGT.Ising.Boundary.axisEnergy`: the energy `A_μ` of the nearest-neighbour moves in direction `μ`.
* `LGT.Ising.Boundary.AxisBound`: the lower bound on ratios along the axes.

## Main results

* `LGT.Ising.Boundary.AxisBound.pairEnergy`: the bound `m² pairEnergy ≤ 2 L⁴ (A₀ + A₁)`.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L] {X : Type*} [PseudoMetricSpace X]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2

/-- The sum over all `x` of the energies of the moves by the nearest-neighbour pair `{x, x + e_μ}`.
-/
def axisEnergy (h : 𝕊 → ℝ) (f : 𝕊 → X) (μ : Fin 2) :=
  ∑ x : 𝕍, directedEnergy h f x (x + Pi.single μ 1)

/-- For all sets `u` and all pairs `{x, x + j e_μ}` in a row or column,
`m² h(u)² ≤ h(u + δ_x + δ_{x + j e_μ})²`. Written without a quotient, this allows zeros of `h`. -/
def AxisBound (h : 𝕊 → ℝ) (m : ℝ) : Prop :=
  ∀ (x : 𝕍) (μ : Fin 2) (j : ZMod L) (u : 𝕊),
    m ^ 2 * h u ^ 2 ≤ h (u + pairCharge x (x + Pi.single μ j)) ^ 2

variable {h : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {m : ℝ}

theorem axisEnergy_nonneg (h : 𝕊 → ℝ) (f : 𝕊 → X) (μ : Fin 2) :
    0 ≤ axisEnergy h f μ :=
  sum_nonneg fun _ _ ↦ directedEnergy_nonneg _ _ _ _

/-- Summed over all starting points `x`, the energies of the moves by `{x, x + j e_μ}` are at most
`L² / m²` times the nearest-neighbour energy in direction `μ`. -/
theorem AxisBound.axis (hm : AxisBound h m) (f : 𝕊 → X) (μ : Fin 2) (j : ZMod L) :
    m ^ 2 * (∑ x : 𝕍, directedEnergy h f x (x + Pi.single μ j)) ≤
      (L : ℝ) ^ 2 * axisEnergy h f μ := by
  let s (k : ℕ) : 𝕍 := Pi.single μ (k : ZMod L)
  have h₀ : s 0 = 0 := by simp [s]
  have hs : s j.val = Pi.single μ j := by simp [s]
  have h₁ (k : ℕ) : s (k + 1) = s k + Pi.single μ 1 := by simp [s, Pi.single_add]
  have hu (k : ℕ) :
      ∑ x : 𝕍, directedEnergy h f (x + s k) (x + s (k + 1)) = axisEnergy h f μ := by
    refine Fintype.sum_equiv (Equiv.addRight (s k)) _ _ fun x ↦ ?_
    rw [Equiv.coe_addRight, h₁, add_assoc]
  have hstep (x : 𝕍) :
      m ^ 2 * directedEnergy h f x (x + Pi.single μ j) ≤ (j.val : ℝ) *
        ∑ k ∈ range j.val, directedEnergy h f (x + s k) (x + s (k + 1)) := by
    have hc := directedEnergy_path h f (fun k ↦ x + s k) j.val (m := m)
      (fun k _ u ↦ by rw [h₀, add_zero]; exact hm x μ k u)
    rwa [h₀, add_zero, hs] at hc
  rw [mul_sum]
  refine (sum_le_sum fun x _ ↦ hstep x).trans ?_
  rw [← mul_sum, sum_comm]
  simp only [hu, sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr j.val_lt.le) _) (axisEnergy_nonneg _ _ _)

omit [NeZero L] in
private theorem split_offset (r : 𝕍) :
    r + Pi.single 1 (-r 1) = Pi.single 0 (r 0) := by
  ext i
  fin_cases i <;> simp

/-- Summed over all `x`, the energies of the moves by `{x, x + r}` are at most `2 L² / m²` times the
sum of the nearest-neighbour energies in the two directions. -/
theorem AxisBound.displacement (hm : AxisBound h m) (f : 𝕊 → X) (r : 𝕍) :
    m ^ 2 * (∑ x : 𝕍, edgeEnergy h f x (x + r)) ≤ 2 * (L : ℝ) ^ 2 *
      (axisEnergy h f 0 + axisEnergy h f 1) := by
  have hc := sum_le_sum (s := univ) (fun x _ ↦ edgeEnergy_split h f x (x + r)
    (x + Pi.single 0 (r 0)))
  rw [← mul_sum, sum_add_distrib] at hc
  have he : (∑ x, directedEnergy h f (x + r) (x + Pi.single 0 (r 0))) =
      ∑ y : 𝕍, directedEnergy h f y (y + Pi.single 1 (-r 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun x ↦ ?_
    rw [Equiv.coe_addRight, add_assoc, split_offset]
  rw [he] at hc
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg m), hm.axis f 0 (r 0), hm.axis f 1 (-r 1)]

/-- The energy of all pair moves satisfies `m² pairEnergy univ h f ≤ 2 L⁴ (A₀ + A₁)`, where `A_μ` is
the nearest-neighbour energy in direction `μ`. -/
theorem AxisBound.pairEnergy (hm : AxisBound h m) (f : 𝕊 → X) :
    m ^ 2 * Boundary.pairEnergy univ h f ≤
      2 * (L : ℝ) ^ 4 * (axisEnergy h f 0 + axisEnergy h f 1) := by
  have he : Boundary.pairEnergy univ h f = ∑ r : 𝕍, ∑ x : 𝕍, edgeEnergy h f x (x + r) := by
    rw [Boundary.pairEnergy, sum_comm (f := fun r x ↦ edgeEnergy h f x (x + r))]
    exact sum_congr rfl fun x _ ↦ (Equiv.sum_comp (Equiv.addLeft x) (edgeEnergy h f x)).symm
  rw [he, mul_sum]
  refine (sum_le_sum fun r _ ↦ hm.displacement f r).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

end LGT.Ising.Boundary
