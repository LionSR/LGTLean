/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Ising
import LGTLean.Examples.IsingBoundary.Variance
import LGTLean.Examples.IsingSharpness

/-!
# The Poincaré inequality for the spins at selected vertices

Consider the zero-field Ising model on a finite graph with vertex set `V`, edges `e` from `src e` to
`dst e` and bond parameters `t e ≥ 0` (the hyperbolic tangents of the usual couplings): a
configuration `σ : V → {±1}` has the weight `∏_e (1 + t_e σ_{src e} σ_{dst e})`, and
`mean src dst t` is the normalized expectation. A set of vertices is encoded by its indicator
function `u : V → ZMod 2`, so that symmetric difference is addition. The spin product over `u` is
`chi u σ = ∏_{u x = 1} σ_x`, and `pairCharge x y = δ_x + δ_y` is the set `{x, y}` (empty if
`x = y`).

Let `e : J ↪ V` select a finite set of vertices, and let `push univ e u` be the image in `V` of a
subset `u` of `J`. The function `h(u) = ⟨chi (push u + b)⟩`, with a fixed set `b ⊆ V` of extra
sources, satisfies the comparison inequality `HasComparison h f`, which refers to subsets of `J`
only. For `b = 0` this gives the following bound for the probability `π` on subsets of `J`
proportional to `h²`: the variance of `f` is at most `6 |J| ∑_{x,y ∈ J} ∑_u min (π(u), π(u + δ_x +
δ_y)) ‖f(u) − f(u + δ_x + δ_y)‖²`. The constant does not depend on the rest of the graph, so the
bound can be used for the spins of one time slice of a cylinder of arbitrary length.

## Main results

* `LGT.Ising.Boundary.terminal_spin_poincare`: the comparison inequality with extra sources.
* `LGT.Ising.Boundary.terminal_spin_variance`: the bound on the variance.
* `LGT.Ising.Boundary.mean_chi`: the expectation of a spin product as a quotient of loop sums.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X J : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq J] [Fintype J] [PseudoMetricSpace X]

local notation "𝕊" => V → ZMod 2
local notation "𝕁" => J → ZMod 2

variable {src dst : E → V} {t : E → ℝ} (e : J ↪ V)

omit [Fintype V] [DecidableEq J] in
private theorem push_left [Finite V] (a : 𝕁) : push univ e a ∘ e = a := by
  classical
  let _ := Fintype.ofFinite V
  ext i
  exact push_apply e.injective.injOn a (mem_univ i)

omit [Fintype V] [DecidableEq J] in
private theorem push_supported (a : 𝕁) : Supported (univ.image e) (push univ e a) := by
  intro x hx
  by_contra hn
  apply hx
  rw [push, Finset.sum_apply]
  refine sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne ?_ _
  exact fun H ↦ hn (mem_image.mpr ⟨j, hj, H.symm⟩)

omit [Fintype V] [DecidableEq J] in
private theorem push_surj [Finite V] {a : 𝕊} (ha : Supported (univ.image e) a) :
    a ∈ Set.range (push univ e) := by
  classical
  let _ := Fintype.ofFinite V
  use a ∘ e
  ext i
  by_cases hi : i ∈ univ.image e
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact push_apply e.injective.injOn _ hj
  rw [not_not.mp (mt (ha i) hi)]
  exact not_not.mp (mt (push_supported e _ i) hi)

/-- The high-temperature expansion: the expectation of the product of the spins in `a` is
`loopSum src dst t a / loopSum src dst t 0`. -/
theorem mean_chi (a : 𝕊) :
    mean src dst t (chi a) = loopSum src dst t a / loopSum src dst t 0 := by
  classical
  have hc : (Fintype.card (V → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₀ := sum_chi_mul_weight src dst t 0
  simp only [chi_zero, one_mul] at h₀
  rw [mean_eq, sum_chi_mul_weight, h₀, mul_div_mul_left _ _ hc]

omit [DecidableEq J] in
private theorem terminal_eq (a b : 𝕊) (ha : Supported (univ.image e) a) :
    terminalMoment src dst t (univ.image e) b a = mean src dst t (chi (a + b)) := by
  simp [terminalMoment, ha, mean_chi]

private theorem embed_sum (b : 𝕊) (g : 𝕊 → ℝ → ℝ) (hg : ∀ a, g a 0 = 0) :
    (∑ a, g a (terminalMoment src dst t (univ.image e) b a)) =
      ∑ u, g (push univ e u) (mean src dst t (chi (push univ e u + b))) := by
  symm
  have hi : Function.Injective (push univ e) :=
    Function.LeftInverse.injective (g := fun a ↦ a ∘ e) (push_left e)
  refine Fintype.sum_of_injective (push univ e) hi _ _ ?_ ?_
  · intro a ha
    have h₀ := mt (push_surj e (a := a)) ha
    simp [terminalMoment, h₀, hg]
  exact fun u ↦ by rw [terminal_eq e _ b (push_supported e u)]

omit [Fintype V] in
private theorem embed_pair [Finite V] (x y : J) (u : 𝕁) :
    push univ e u + pairCharge (e x) (e y) = push univ e (u + pairCharge x y) := by
  let _ := Fintype.ofFinite V
  rw [pairCharge, pairCharge, push_add, push_add, push_single (mem_univ x),
    push_single (mem_univ y)]

private theorem embed_edge (x y : J) (b : 𝕊) (f : 𝕁 → X) :
    edgeEnergy (terminalMoment src dst t (univ.image e) b) (fun u ↦ f (u ∘ e)) (e x) (e y) =
      edgeEnergy (fun u ↦ mean src dst t (chi (push univ e u + b))) f x y := by
  let H := terminalMoment src dst t (univ.image e) b
  let g (a : 𝕊) (z : ℝ) := min (z ^ 2) (H (a + pairCharge (e x) (e y)) ^ 2) *
    cost (fun u ↦ f (u ∘ e)) a (a + pairCharge (e x) (e y))
  have hg (a : 𝕊) : g a 0 = 0 := by simp [g, min_eq_left (sq_nonneg _)]
  refine (embed_sum e b g hg).trans ?_
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [g, H, embed_pair, terminal_eq e _ b (push_supported e _),
    cost, push_left, conductance]

private theorem embed_overlap (x y : J) (b : 𝕊) :
    overlap (terminalMoment src dst t (univ.image e) b) (e x) (e y) =
      overlap (fun u ↦ mean src dst t (chi (push univ e u + b))) x y := by
  let H := terminalMoment src dst t (univ.image e) b
  let g (u : 𝕊) (z : ℝ) := z * H (u + pairCharge (e x) (e y))
  refine (embed_sum e b g (by simp [g])).trans ?_
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [g, H, embed_pair, terminal_eq e _ b (push_supported e _)]

private theorem embed_spread (b : 𝕊) (f : 𝕁 → X) :
    spread (terminalMoment src dst t (univ.image e) b) (fun u ↦ f (u ∘ e)) =
      spread (fun u ↦ mean src dst t (chi (push univ e u + b))) f := by
  let H := terminalMoment src dst t (univ.image e) b
  let F (u : 𝕊) := f (u ∘ e)
  let g (a : 𝕊) (z : ℝ) := ∑ v, z ^ 2 * H v ^ 2 * cost F a v
  refine (embed_sum e b g (by simp [g])).trans ?_
  refine sum_congr rfl fun u _ ↦ ?_
  let c := mean src dst t (chi (push univ e u + b))
  let r (a : 𝕊) (z : ℝ) := c ^ 2 * z ^ 2 * cost F (push univ e u) a
  refine (embed_sum e b r (by simp [r])).trans ?_
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [r, c, cost, F, push_left]

/-- For an Ising graph with bond parameters `t ≥ 0`, selected vertices `e : J ↪ V` and a set `b` of
extra sources, the function `h(u) = ⟨∏_{x ∈ e(u) + b} σ_x⟩` on subsets `u` of `J` satisfies
`HasComparison h f` for every `f` with values in a real inner product space. -/
theorem terminal_spin_poincare {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ht : ∀ i, 0 ≤ t i) (b : 𝕊) (f : 𝕁 → Y) :
    let h (u : 𝕁) := mean src dst t (chi (push univ e u + b))
    HasComparison h f := by
  have hc := terminal_weighted (src := src) (dst := dst) ht (univ.image e) b
    (fun u ↦ f (u ∘ e))
  simp only [embed_spread, weightedPairs, pairLoad, sum_image e.injective.injOn,
             embed_edge, embed_overlap] at hc
  exact hc

/-- **Poincaré inequality for selected spins.** For an Ising graph with bond parameters `t ≥ 0` and
selected vertices `e : J ↪ V`, let `π` be the probability on subsets `u` of `J` proportional to
`⟨∏_{x ∈ u} σ_{e x}⟩²`. The variance of a function `f` with values in a real inner product space is
at most `6 |J| ∑_{x,y} ∑_u min (π(u), π(u + δ_x + δ_y)) ‖f(u) − f(u + δ_x + δ_y)‖²`. The parameters
may exceed `1`; then the correlations are quotients of signed sums, but their squares still define a
probability. -/
theorem terminal_spin_variance {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ht : ∀ i, 0 ≤ t i) (f : 𝕁 → Y) :
    let π := law (fun u ↦ mean src dst t (chi (push univ e u)))
    (∑ u, π u * ‖f u - ∑ v, π v • f v‖ ^ 2) ≤ 6 * (Fintype.card J : ℝ) *
      ∑ x, ∑ y, ∑ u, min (π u) (π (u + pairCharge x y)) *
        ‖f u - f (u + pairCharge x y)‖ ^ 2 := by
  classical
  have hc := terminal_spin_poincare (src := src) (dst := dst) e ht 0 f
  simp only [add_zero] at hc
  apply hc.variance
  have h₀ : mean src dst t (chi (push univ e 0)) = 1 := by
    rw [push_zero, mean_chi, div_self (loopSum_zero_pos ht).ne']
  refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, mem_univ _, ?_⟩
  norm_num [h₀]

end LGT.Ising.Boundary
