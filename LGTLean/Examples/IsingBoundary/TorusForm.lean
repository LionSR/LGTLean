/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Neighbour
import LGTLean.Examples.IsingBoundary.Dirichlet

/-!
# A spectral gap from lower bounds on axial correlations

On the periodic square `V = (ℤ/L)²` let `A = squareAction L a b` be minus the transverse-field Ising
Hamiltonian in the basis of spin products, without constants:
`(A h)(u) = a ∑_{⟨x,y⟩} h(u + δ_x + δ_y) + b (∑_x (−1)^{u x}) h(u)` for functions of subsets
`u : V → ZMod 2`.

For a finite set `J`, `IsMoment h` says that `h : (J → ZMod 2) → ℝ` is a limit of functions
`u ↦ ⟨∏_{u x = 1} σ_x⟩` given by the spins at `J` in finite zero-field ferromagnetic Ising models
whose vertex sets contain `J`. The index `u` is the indicator function of a subset of `J`, and
`pairCharge x y = δ_x + δ_y` is the pair `{x, y}`. Let `h` be such a function with `A h = r h`, and
let `AxisBound h m` hold: `m² h(u)² ≤ h(u + δ_x + δ_y)²` for all `u` and all `x, y` in the same row
or column. If `a > 0` and `b ≥ 0`, then every `g` that is orthogonal to `h` and vanishes where `h`
does satisfies `⟨g, A g⟩ ≤ (r − a (a/(a + 4b)) m² / (24 L⁶)) ⟨g, g⟩`.

The ground state transform writes `r ⟨g, g⟩ − ⟨g, A g⟩` as an energy with the weights
`h(u) h(u + δ_x + δ_y)` of nearest-neighbour pairs, which are at least `(a/(a + 4b)) h(u)²`. The
Poincaré inequality for the probability proportional to `h²` with nearest-neighbour moves, whose
constant is `12 L⁶/m²`, bounds this energy from below. The axial bound enters only in the Poincaré
inequality.

## Main definitions

* `LGT.Ising.Boundary.squareAction`: the operator `A`.

## Main results

* `LGT.Ising.Boundary.IsMoment.nearest`: nearest-neighbour correlations are at least `a/(a + 4b)`.
* `LGT.Ising.Boundary.IsMoment.torus_form`: the bound on the quadratic form.
* `LGT.Ising.Boundary.HasRatios.torus_form`, `LGT.Ising.Boundary.HasRatios.torus_form_bound`: the
  same with the properties of `h` as hypotheses.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L]
  {h : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {a b r m : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2

/-- Minus the transverse-field Ising Hamiltonian of the periodic square `(ℤ/L)²` in the basis of
spin products, without constant terms, with the bond coupling `a` and the transverse field `b`. -/
abbrev squareAction (L : ℕ) [NeZero L] (a b : ℝ) :=
  momentAction (tsrc L 2) (tdst L 2) (fun _ ↦ a) (fun _ ↦ b)

/-- If `h` is a limit of correlation functions of finite ferromagnets with
`squareAction L a b h = r h`, `a > 0` and `b ≥ 0`, then the correlation of two neighbouring spins is
at least `a/(a + 4b)`. -/
theorem IsMoment.nearest (hh : IsMoment h) (ha : 0 < a) (hb : 0 ≤ b)
    (he : squareAction L a b h = r • h) (x : 𝕍) (μ : Fin 2) :
    a / (a + 4 * b) ≤ h (pairCharge x (x + Pi.single μ 1)) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  have hc := hh.neighbour (fun _ ↦ ha.le) (fun _ ↦ hb) he (x, μ)
  rw [show (2 : ℝ) * (b + b) = 4 * b by ring] at hc
  exact hc

private theorem centered_variance {K : ℝ} (hK : 0 < K) (hp : 0 < mass h) (hm : AxisBound h m)
    {g f : 𝕊 → ℝ} (hc : spread h f ≤ K * mass h * pairEnergy univ h f)
    (hg : ∀ u, g u = h u * f u) (ho : h ⬝ᵥ g = 0) :
    m ^ 2 * (g ⬝ᵥ g) ≤ K * (L : ℝ) ^ 4 *
    ∑ e, ∑ u, h u ^ 2 *
        (f u - f (u + pairCharge (tsrc L 2 e) (tdst L 2 e))) ^ 2 := by
  have hmean : ∑ u, law h u • f u = 0 := by
    have hc (u) : h u ^ 2 * f u = h u * g u := by rw [hg, pow_two, mul_assoc]
    simp only [law, smul_eq_mul, div_mul_eq_mul_div, ← sum_div, hc]
    rw [← dotProduct, ho, zero_div]
  have hv := torus_variance_bound hK.le hc hm hp
  have hsq (u) : h u ^ 2 * f u ^ 2 = g u * g u := by rw [hg, ← mul_pow, pow_two]
  simp only [hmean, sub_zero] at hv
  simp only [Real.norm_eq_abs, sq_abs, law, div_mul_eq_mul_div, hsq,
    ← sum_div, ← mul_div_assoc] at hv
  rw [Fintype.sum_prod_type_right]
  exact (div_le_div_iff_of_pos_right hp).mp hv

/-- Let `h` satisfy `A h = r h` and `h(u) w(v) ≤ h(u + v)` for a function `w` that is at least
`a/(a + 4b)` at nearest-neighbour pairs, let `AxisBound h m` hold and `∑_u h(u)² > 0`. If
`spread h f ≤ K * mass h * pairEnergy univ h f` for all real functions `f`, then
`⟨g, A g⟩ ≤ (r − a (a/(a + 4b)) m² / (2 K L⁴)) ⟨g, g⟩` for every `g` that is orthogonal to `h` and
vanishes where `h` does. -/
theorem HasRatios.torus_form_bound {K : ℝ} (hK : 0 < K)
    {w : 𝕊 → ℝ} (hh : HasRatios h w) (ha : 0 < a) (hb : 0 ≤ b)
    (hn : ∀ (x : 𝕍) (μ : Fin 2), a / (a + 4 * b) ≤ w (pairCharge x (x + Pi.single μ 1)))
    (hp : 0 < mass h) (hc : ∀ f : 𝕊 → ℝ, spread h f ≤ K * mass h * pairEnergy univ h f)
    (he : squareAction L a b h = r • h) (hm : AxisBound h m) {g : 𝕊 → ℝ}
    (hz : ∀ u, h u = 0 → g u = 0) (ho : h ⬝ᵥ g = 0) :
    g ⬝ᵥ squareAction L a b g ≤
      (r - a * (a / (a + 4 * b)) * m ^ 2 / (2 * K * (L : ℝ) ^ 4)) * (g ⬝ᵥ g) := by
  let f (u) := g u / h u
  have hg (u) : g u = h u * f u := by
    by_cases h₀ : h u = 0
    · rw [hz u h₀, h₀, zero_mul]
    exact (mul_div_cancel₀ _ h₀).symm
  let p := fun e ↦ pairCharge (tsrc L 2 e) (tdst L 2 e)
  let d := a / (a + 4 * b)
  have hd : 0 < d := by unfold d; positivity
  let D := ∑ e, ∑ u, h u ^ 2 * (f u - f (u + p e)) ^ 2
  have hl : a * d * D ≤ 2 * (r * (g ⬝ᵥ g) - g ⬝ᵥ squareAction L a b g) := by
    rw [moment_dirichlet he hg]
    unfold D
    rw [mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h₁ : d ≤ w (p e) := hn e.1 e.2
    have h₂ : h u * d ≤ h (u + p e) :=
      (mul_le_mul_of_nonneg_left h₁ (hh.1 _)).trans (hh.2 u _)
    rw [pow_two, mul_left_comm, mul_comm d]
    exact mul_le_mul_of_nonneg_left h₂ (hh.1 _)
  have hv : m ^ 2 * (g ⬝ᵥ g) ≤ K * (L : ℝ) ^ 4 * D := centered_variance hK hp hm (hc f) hg ho
  have hL := NeZero.pos L
  rw [sub_mul, le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  change a * d * m ^ 2 * (g ⬝ᵥ g) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hv (mul_pos ha hd).le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ K * (L : ℝ) ^ 4 by positivity)]

/-- The same bound with the constant `24 L⁶` in place of `2 K L⁴`, if the comparison inequality
`HasComparison h f` holds for all real functions `f`. -/
theorem HasRatios.torus_form {w : 𝕊 → ℝ} (hh : HasRatios h w) (ha : 0 < a) (hb : 0 ≤ b)
    (hn : ∀ (x : 𝕍) (μ : Fin 2), a / (a + 4 * b) ≤ w (pairCharge x (x + Pi.single μ 1)))
    (hp : 0 < mass h) (hc : ∀ f : 𝕊 → ℝ, HasComparison h f)
    (he : squareAction L a b h = r • h) (hm : AxisBound h m) {g : 𝕊 → ℝ}
    (hz : ∀ u, h u = 0 → g u = 0) (ho : h ⬝ᵥ g = 0) :
    g ⬝ᵥ squareAction L a b g ≤
      (r - a * (a / (a + 4 * b)) * m ^ 2 / (24 * (L : ℝ) ^ 6)) * (g ⬝ᵥ g) := by
  have hL := NeZero.pos L
  rw [show 24 * (L : ℝ) ^ 6 = 2 * (12 * (L : ℝ) ^ 2) * (L : ℝ) ^ 4 by ring]
  exact hh.torus_form_bound (by positivity) ha hb hn hp (fun f ↦ (hc f).torus_size)
    he hm hz ho

/-- **Gap from axial correlations.** Let `h` be a limit of correlation functions of finite
ferromagnets with `A h = r h`, where `a > 0` and `b ≥ 0`, and let `AxisBound h m` hold. If `g` is
orthogonal to `h` and vanishes where `h` does, then
`⟨g, A g⟩ ≤ (r − a (a/(a + 4b)) m² / (24 L⁶)) ⟨g, g⟩`. -/
theorem IsMoment.torus_form (hh : IsMoment h) (ha : 0 < a) (hb : 0 ≤ b)
    (he : squareAction L a b h = r • h) (hm : AxisBound h m) {g : 𝕊 → ℝ}
    (hz : ∀ u, h u = 0 → g u = 0) (ho : h ⬝ᵥ g = 0) :
    g ⬝ᵥ squareAction L a b g ≤
      (r - a * (a / (a + 4 * b)) * m ^ 2 / (24 * (L : ℝ) ^ 6)) * (g ⬝ᵥ g) :=
  hh.bounds.1.torus_form ha hb (hh.nearest ha hb he)
    (sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, mem_univ _, by norm_num [hh.zero]⟩)
    hh.bounds.2 he hm hz ho

end LGT.Ising.Boundary
