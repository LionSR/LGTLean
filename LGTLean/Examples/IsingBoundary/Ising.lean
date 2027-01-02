/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Poincare
import LGTLean.Examples.IsingBoundary.Switching

/-!
# The Poincaré inequality for the spin correlations of an Ising graph

Consider the zero-field Ising model on a finite graph with vertex set `V`, edges `e` from `src e` to
`dst e` and bond parameters `t e ≥ 0` (the hyperbolic tangents of the usual couplings): a
configuration `σ : V → {±1}` has the weight `∏_e (1 + t_e σ_{src e} σ_{dst e})`, and
`mean src dst t` is the normalized expectation. A set of vertices is encoded by its indicator
function `u : V → ZMod 2`, so that symmetric difference is addition. The spin product over `u` is
`chi u σ = ∏_{u x = 1} σ_x`, and `pairCharge x y = δ_x + δ_y` is the set `{x, y}` (empty if
`x = y`). In the high-temperature expansion, `⟨chi u⟩ = loopSum u / loopSum 0`, where
`loopSum src dst t u` is the sum of `∏_{e ∈ F} t_e` over the edge sets `F` with boundary
`bdry F = u`, and the boundary of `F` is the set of vertices of odd degree in `F`.

Let `P` be a set of vertices, called terminals, and `b` a fixed set of further sources, which need
not lie in `P`. The function `terminalMoment P b u = ⟨chi (u + b)⟩` for `u ⊆ P`, set to zero for the
other `u`, has an expansion over edge sets with switchable weights (`Histories`). Hence the
unnormalized variance `spread h f = ∑_{u,v} h(u)² h(v)² ‖f(u) − f(v)‖²` of this function `h`
satisfies `spread h f ≤ 12 #P mass h ∑_{x,y ∈ P} edgeEnergy h f x y`, where `mass h = ∑_u h(u)²` and
`edgeEnergy h f x y = ∑_u min (h(u)², h(u + δ_x + δ_y)²) ‖f(u) − f(u + δ_x + δ_y)‖²`. The constant
does not depend on the number of the other vertices, and bond parameters may be zero.

## Main definitions

* `LGT.Ising.Boundary.terminalMoment`: the correlations of the terminals with an extra source.

## Main results

* `LGT.Ising.Boundary.terminal_weighted`: the bound by pair energies weighted by their loads.
* `LGT.Ising.Boundary.terminal_poincare`: the inequality above.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {t : E → ℝ} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- If `a` is contained in `P`, then `u + a` is contained in `P` if and only if `u` is. -/
theorem Supported.translate {a : 𝕊} (ha : Supported P a) (u : 𝕊) :
    Supported P (u + a) ↔ Supported P u := by
  refine ⟨fun h₁ ↦ ?_, fun h₁ ↦ h₁.add ha⟩
  simpa only [cancel_pair] using h₁.add ha

open Classical in
/-- The correlation `⟨∏_{x ∈ u + b} σ_x⟩` of an Ising graph, for sets `u` of terminals and a fixed
extra source set `b`. It is set to zero if `u` is not contained in `P`. -/
def terminalMoment (src dst : E → V) (t : E → ℝ) (P : Finset V) (b u : 𝕊) : ℝ :=
  if Supported P u then loopSum src dst t (u + b) / loopSum src dst t 0 else 0

open Classical in
private def switchedWeight (src dst : E → V) (t : E → ℝ) (P : Finset V)
    (b : 𝕊) (D : Finset E) (u : 𝕊) : ℝ :=
  if Supported P (bdry src dst D) ∧ Supported P u then
    pairWeight src dst t D (u + b) / (loopSum src dst t 0) ^ 2
  else 0

omit [DecidableEq E] in
theorem terminalMoment_nonneg (ht : ∀ e, 0 ≤ t e) (b u : 𝕊) :
    0 ≤ terminalMoment src dst t P b u := by
  classical
  unfold terminalMoment
  split_ifs
  · exact div_nonneg (loopSum_nonneg ht _) (loopSum_zero_pos ht).le
  exact le_rfl

omit [DecidableEq E] in
/-- If `terminalMoment` is nonzero at `u` and at `u + a`, then `a` is contained in `P`. -/
theorem terminalMoment_support {a b u : 𝕊}
    (hne : terminalMoment src dst t P b u * terminalMoment src dst t P b (u + a) ≠ 0) :
    Supported P a := by
  have hu : Supported P u := by
    by_contra hn
    simp [terminalMoment, hn] at hne
  have hv : Supported P (u + a) := by
    by_contra hn
    simp [terminalMoment, hn] at hne
  exact (hu.translate a).mp (add_comm u a ▸ hv)

private theorem switchedWeight_total (b a u : 𝕊) :
    (∑ D ∈ layer src dst a, switchedWeight src dst t P b D u) =
      terminalMoment src dst t P b u * terminalMoment src dst t P b (u + a) := by
  by_cases ha : Supported P a
  · by_cases hu : Supported P u
    · have he (D : Finset E) (hd : D ∈ layer src dst a) :
          switchedWeight src dst t P b D u =
            pairWeight src dst t D (u + b) / (loopSum src dst t 0) ^ 2 := by
        simp [switchedWeight, (mem_filter.mp hd).2, ha, hu]
      rw [sum_congr rfl he, ← sum_div, layer, sum_pairWeight]
      simp only [terminalMoment, hu, hu.add ha, ↓reduceIte]
      rw [div_mul_div_comm, sq, add_right_comm u b a]
    simp [terminalMoment, switchedWeight, hu]
  rw [not_not.mp (mt terminalMoment_support ha)]
  exact sum_eq_zero fun D hd ↦ by simp [switchedWeight, (mem_filter.mp hd).2, ha]

private theorem ising_histories (ht : ∀ e, 0 ≤ t e) (b : 𝕊) :
    Histories src dst P (switchedWeight src dst t P b) (terminalMoment src dst t P b) := by
  classical
  refine ⟨?_, terminalMoment_nonneg ht b, fun _ _ ↦ terminalMoment_support,
    switchedWeight_total b, ?_⟩
  · intro D u
    unfold switchedWeight
    split_ifs
    · exact div_nonneg (pairWeight_nonneg ht _ _) (sq_nonneg _)
    exact le_rfl
  · intro D a ha haP u
    simp only [switchedWeight, haP.translate, add_right_comm u a b, ha.invariant]

omit [DecidableEq E] in
/-- For bond parameters `t ≥ 0` and `h = terminalMoment src dst t P b`,
`spread h f ≤ 4 * weightedPairs P h f`: the sum of the pair energies with the loads
`pairLoad P h x y`. -/
theorem terminal_weighted (ht : ∀ e, 0 ≤ t e) (P : Finset V) (b : 𝕊) (f : 𝕊 → X) :
    spread (terminalMoment src dst t P b) f ≤
      4 * weightedPairs P (terminalMoment src dst t P b) f := by
  classical
  exact (ising_histories ht b).weighted f

omit [DecidableEq E] in
/-- **Poincaré inequality for an Ising graph.** For bond parameters `t ≥ 0` and
`h = terminalMoment src dst t P b`, the spread of `f` is at most
`12 #P * mass h * pairEnergy P h f`, in which each ordered pair move has the smaller of its two
weights. -/
theorem terminal_poincare (ht : ∀ e, 0 ≤ t e) (P : Finset V) (b : 𝕊) (f : 𝕊 → X) :
    spread (terminalMoment src dst t P b) f ≤
      12 * (#P : ℝ) * mass (terminalMoment src dst t P b) *
        pairEnergy P (terminalMoment src dst t P b) f := by
  classical
  exact (ising_histories ht b).poincare f

end LGT.Ising.Boundary
