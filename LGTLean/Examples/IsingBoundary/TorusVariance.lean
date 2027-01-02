/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Square
import LGTLean.Examples.IsingBoundary.Variance

/-!
# A Poincaré inequality with nearest-neighbour moves on the square torus

Let `V = (ℤ/L)²`, written `Fin 2 → ZMod L`. Subsets of a finite set `V` are written as indicator
functions `u : V → ZMod 2`, so that symmetric difference is addition, and
`pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`). For a function `h` of subsets
let `π = law h` be the probability proportional to `h²`.

Suppose that `HasComparison h f` holds, the Poincaré inequality with moves by arbitrary pairs, and
that `AxisBound h m` holds: `m² h(u)² ≤ h(u + δ_x + δ_y)²` for all pairs in a common row or column
(label (46b); its source is not recorded here). Let `m > 0` and `∑_u h(u)² > 0`. Then the variance
of `f` under `π`, for `f` with values in a real inner product space, is at most `12 L⁶ / m²` times
the energy of the nearest-neighbour moves, `∑_{⟨x,y⟩} ∑_u π(u) ‖f(u) − f(u + δ_x + δ_y)‖²`. In
particular an axial lower bound `m = c/L⁵` gives the factor `12 L¹⁶ / c²`. The axial bound is a
hypothesis of this file.

## Main results

* `LGT.Ising.Boundary.compare_torus`: routing of the pair moves along the axes.
* `LGT.Ising.Boundary.torus_variance_bound`: the variance bound with a general constant `K`.
* `LGT.Ising.Boundary.HasComparison.torus_variance`: the bound with the factor `12 L⁶ / m²`.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2

variable {h : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {m : ℝ}

/-- If `spread h f ≤ K * mass h * pairEnergy univ h f` with `K ≥ 0` and `AxisBound h m` holds, then
`m² spread h f ≤ 2 K L⁴ mass h (A₀ + A₁)`, where `A_μ = axisEnergy h f μ` is the energy of the
nearest-neighbour moves in direction `μ`. -/
theorem compare_torus {K : ℝ} (hK : 0 ≤ K) {X : Type*} [PseudoMetricSpace X] {f : 𝕊 → X}
    (hc : spread h f ≤ K * mass h * pairEnergy univ h f) (hm : AxisBound h m) :
    m ^ 2 * spread h f ≤
      2 * K * (L : ℝ) ^ 4 * mass h * (axisEnergy h f 0 + axisEnergy h f 1) := by
  have hh : 0 ≤ mass h := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg m),
    mul_le_mul_of_nonneg_left (hm.pairEnergy f) (show 0 ≤ K * mass h by positivity)]

variable {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
  {f : ((Fin 2 → ZMod L) → ZMod 2) → X}

/-- Let `spread h f ≤ K * mass h * pairEnergy univ h f` with `K ≥ 0`, let `AxisBound h m` hold and
let `mass h > 0`. Then `m²` times the variance of `f` under the probability `law h` is at most
`K L⁴` times the energy of the nearest-neighbour moves, for `f` with values in a real inner product
space. -/
theorem torus_variance_bound {K : ℝ} (hK : 0 ≤ K)
    (hc : spread h f ≤ K * mass h * pairEnergy univ h f)
    (hm : AxisBound h m) (hh : 0 < mass h) :
    m ^ 2 * (∑ u, law h u * ‖f u - ∑ v, law h v • f v‖ ^ 2) ≤ K * (L : ℝ) ^ 4 *
      ∑ μ : Fin 2, ∑ x : 𝕍, ∑ u, law h u *
        ‖f u - f (u + pairCharge x (x + Pi.single μ 1))‖ ^ 2 := by
  rw [variance_eq_half _ (sum_law hh), Fin.sum_univ_two]
  simp only [← dist_eq_norm, law, div_mul_div_comm]
  simp only [div_mul_eq_mul_div, ← sum_div, ← add_div]
  change m ^ 2 * (spread h f / (mass h * mass h) / 2) ≤
    K * (L : ℝ) ^ 4 * ((axisEnergy h f 0 + axisEnergy h f 1) / mass h)
  field_simp
  linarith only [compare_torus hK hc hm]

omit [InnerProductSpace ℝ X] in
/-- On `(ℤ/L)²` the comparison inequality gives `spread h f ≤ 12 L² * mass h * pairEnergy univ h f`.
-/
theorem HasComparison.torus_size (hc : HasComparison h f) :
    spread h f ≤ 12 * (L : ℝ) ^ 2 * mass h * pairEnergy univ h f := by
  have hs : Fintype.card (Fin 2 → ZMod L) = L ^ 2 := by simp
  simpa only [hs, Nat.cast_pow] using hc.size

/-- **Poincaré inequality on the torus.** If `HasComparison h f`, `AxisBound h m` and `mass h > 0`
hold, then `m²` times the variance of `f` under `π = law h` is at most
`12 L⁶ ∑_{⟨x,y⟩} ∑_u π(u) ‖f(u) − f(u + δ_x + δ_y)‖²`, the sum being over nearest neighbours. -/
theorem HasComparison.torus_variance (hc : HasComparison h f)
    (hm : AxisBound h m) (hh : 0 < mass h) :
    m ^ 2 * (∑ u, law h u * ‖f u - ∑ v, law h v • f v‖ ^ 2) ≤ 12 * (L : ℝ) ^ 6 *
      ∑ μ : Fin 2, ∑ x : 𝕍, ∑ u, law h u *
        ‖f u - f (u + pairCharge x (x + Pi.single μ 1))‖ ^ 2 := by
  rw [show 12 * (L : ℝ) ^ 6 = 12 * (L : ℝ) ^ 2 * (L : ℝ) ^ 4 by ring]
  exact torus_variance_bound (by positivity) hc.torus_size hm hh

end LGT.Ising.Boundary
