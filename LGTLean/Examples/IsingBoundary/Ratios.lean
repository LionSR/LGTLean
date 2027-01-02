/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Terminals
import LGTLean.Examples.IsingGaugeDualEnergies
import LGTLean.Examples.IsingBoundary.TorusVariance

/-!
# Lower bounds on ratios of Ising correlations

Consider the zero-field Ising model on a finite graph with vertex set `V`, edges `e` from `src e` to
`dst e` and bond parameters `t e ≥ 0` (the hyperbolic tangents of the usual couplings): a
configuration `σ : V → {±1}` has the weight `∏_e (1 + t_e σ_{src e} σ_{dst e})`, and
`mean src dst t` is the normalized expectation. A set of vertices is encoded by its indicator
function `u : V → ZMod 2`, so that symmetric difference is addition. The spin product over `u` is
`chi u σ = ∏_{u x = 1} σ_x`, and `pairCharge x y = δ_x + δ_y` is the set `{x, y}` (empty if
`x = y`).

Let `e : J ↪ V` select vertices and let `b ⊆ V` be a fixed set of extra sources. With
`g(v) = ⟨∏_{x ∈ v} σ_{e x}⟩` and `h(u)` the expectation of the spins in `e(u) + b`, the second
Griffiths inequality gives, for `0 ≤ t_e ≤ 1`, `h(u) g(v) ≤ h(u + v)`. Hence the ratios
`h(u + v) / h(u)` are bounded below by the correlations `g(v)`, in which the extra source does not
occur. `HasRatios h g` states this inequality together with `h ≥ 0`. It passes to pointwise limits.
On the torus `(ℤ/L)²` a lower bound `m` on `g` for the pairs in a common row or column implies
`AxisBound h m`, the hypothesis `m² h(u)² ≤ h(u + δ_x + δ_y)²` of the Poincaré inequality with
nearest-neighbour moves.

## Main definitions

* `LGT.Ising.Boundary.HasRatios`: nonnegativity of `h` and the inequality `h u * g v ≤ h (u + v)`.

## Main results

* `LGT.Ising.Boundary.terminal_ratios`: the inequality for finite Ising graphs.
* `LGT.Ising.Boundary.HasRatios.of_tendsto`: it passes to pointwise limits.
* `LGT.Ising.Boundary.HasRatios.axis`: lower bounds along the axes of the square torus.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E J : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq J] [Fintype J]

local notation "𝕊" => V → ZMod 2
local notation "𝕁" => J → ZMod 2

/-- The function `h` is nonnegative and `h u * g v ≤ h (u + v)` for all `u` and `v`. In the
application `g` is a correlation function without extra sources and `h` is one with a fixed extra
source. -/
def HasRatios (h g : 𝕁 → ℝ) : Prop :=
  (∀ u, 0 ≤ h u) ∧ ∀ u v, h u * g v ≤ h (u + v)

omit [DecidableEq J] in
/-- **Griffiths' second inequality with an extra source.** For bond parameters in `[0, 1]`, selected
vertices `e : J ↪ V` and a set `b` of extra sources, the correlations `h` with the extra source and
`g` without it satisfy `HasRatios h g`. -/
theorem terminal_ratios {src dst : E → V} {t : E → ℝ}
    (ht : ∀ e, 0 ≤ t e) (ht' : ∀ e, t e ≤ 1) (e : J ↪ V) (b : 𝕊) :
    HasRatios (fun u ↦ mean src dst t (chi (push univ e u + b)))
      (fun v ↦ mean src dst t (chi (push univ e v))) := by
  classical
  refine ⟨fun _ ↦ mean_nonneg ht ht' (GroupElement.isPositive_chi _), fun u v ↦ ?_⟩
  dsimp only
  rw [push_add, add_right_comm]
  have he : chi (push univ e u + b + push univ e v) =
      fun σ ↦ chi (push univ e u + b) σ * chi (push univ e v) σ :=
    funext (chi_add _ _)
  rw [he]
  exact coupledMean_mul_coupledMean_le ht ht'
    (GroupElement.isPositive_chi _) (GroupElement.isPositive_chi _)

omit [DecidableEq J] [Fintype J] in
/-- If `a i` and `b i` converge pointwise to `h` and `g`, and `HasRatios (a i) (b i)` holds
eventually, then `HasRatios h g` holds. -/
theorem HasRatios.of_tendsto {I : Type*} {l : Filter I} [l.NeBot]
    {h g : 𝕁 → ℝ} {a b : I → 𝕁 → ℝ}
    (ha : ∀ u, Tendsto (fun i ↦ a i u) l (nhds (h u)))
    (hb : ∀ u, Tendsto (fun i ↦ b i u) l (nhds (g u)))
    (hc : ∀ᶠ i in l, HasRatios (a i) (b i)) : HasRatios h g := by
  refine ⟨fun u ↦ ge_of_tendsto (ha u) (hc.mono fun _ hi ↦ hi.1 u), fun u v ↦ ?_⟩
  exact le_of_tendsto_of_tendsto ((ha u).mul (hb v)) (ha (u + v))
    (hc.mono fun _ hi ↦ hi.2 u v)

variable {L : ℕ}

/-- On the torus `(ℤ/L)²`, if `HasRatios h g` holds and `g ≥ m ≥ 0` at all pairs `{x, x + j e_μ}` in
a row or column, then `m² h(u)² ≤ h(u + δ_x + δ_{x + j e_μ})²` for all `u`. -/
theorem HasRatios.axis {h g : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {m : ℝ}
    (hG : HasRatios h g) (hm : 0 ≤ m)
    (hp : ∀ (x : Fin 2 → ZMod L) (μ : Fin 2) (j : ZMod L),
       m ≤ g (pairCharge x (x + Pi.single μ j))) : AxisBound h m := by
  intro x μ j u
  rw [← mul_pow, mul_comm m]
  exact pow_le_pow_left₀ (mul_nonneg (hG.1 _) hm)
    ((mul_le_mul_of_nonneg_left (hp x μ j) (hG.1 u)).trans (hG.2 _ _)) _

end LGT.Ising.Boundary
