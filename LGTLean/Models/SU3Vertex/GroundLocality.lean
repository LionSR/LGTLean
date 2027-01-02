/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundCompression
import LGTLean.Net.Krylov.LocalVector

/-!
# Approximating the zero eigenvector from equations on short intervals

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

On the sector of dimension `d = n + 2`, the zero eigenvector of the seventh Casimir operator is
`ψ = Σ_i z_i g_i` (`Q.ground s (n + 1) t`), with the signed kets `g_i = ±k_i` after the exchange
and `z_i > 0`. The `z_i` solve `n + 1` linear equations with four consecutive unknowns each, with
the coefficients `D = Q.ratioData n t`. The equations restricted to an interval have a positive
solution, unique up to a factor, whose ratios of neighbours are exponentially close to those of `z`
away from the ends of the interval.

* `D.seek` is an index within distance one of every maximum of `z`, found by bisection, each step
  comparing two neighbours in the solution on a short interval.
* `D.selected w` is the set of indices at distance at most `w + 1` from `D.seek`.
* `D.compactVector w δ` is the solution on this set extended on each side by `⌈log_7 ⌈(w + 1)/δ⌉⌉`
  equations (or up to the end of the chain).

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.local_ground`: for `0 < ε < 1` put `w = ⌈√((d + 1) log(2/ε))⌉`.
The state `y = Σ_i y_i g_i`, `i ∈ D.selected w`, with `y_i = D.compactVector w √ε i`, has at most
`min(d, 2w + 3)` naive kets, is a nonzero vector of the sector, and satisfies
`|⟨y, ψ⟩|² ≥ (1 - ε) ‖y‖² ‖ψ‖²`. The total size of the systems that are solved is bounded in
`LocalGroundCost.lean`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody ManyBody.FourTerm ManyBody.LogConcavity

/-- The state `Σ_i y_i g_i` over the indices at distance at most `w + 1` from `D.seek`, where `y`
solves the equations on a slightly larger interval. No coefficient `z_i` of the zero eigenvector
enters. -/
def cropped (w : ℕ) (δ : ℝ) :=
  let D := Q.ratioData n t
  ∑ i ∈ D.selected w, (D.compactVector w δ i : ℂ) • Q.signedKet s (n + 1) t i

/-- The approximation lies in the sector. -/
theorem cropped_mem (w : ℕ) (δ : ℝ) :
    Q.cropped s n t w δ ∈ sector (Q.weight (n + 1) t s) := by
  unfold cropped
  refine sum_mem fun i _ ↦ ?_
  rw [signedKet, alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega)))

/-- For `0 < δ ≤ 1` there is a scalar `a` with
`‖a y - ψ‖² ≤ (exp(-w(w + 1)/(n + 3)) + (δ/2)²) ‖ψ‖²` for `y = Q.cropped s n t w δ`. -/
theorem cropped_error (w : ℕ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ a : ℂ, RelativeApproximation (Q.ground s (n + 1) t) (a • Q.cropped s n t w δ)
      (tailBudget n w + (δ / 2) ^ 2) := by
  let D := Q.ratioData n t
  let z := Q.amplitude n t
  let y := D.compactVector w δ
  let u := fun i : Fin (n + 2) ↦ (scaleRatio z y D.seek i : ℂ)
  let a : ℂ := (z D.seek / y D.seek : ℝ)
  have h := Q.amplitude_fits n t
  have hc := Q.curvature n t
  have he : a • Q.cropped s n t w δ = ∑ i ∈ D.selected w, u i • Q.groundTerm s n t i := by
    unfold cropped
    dsimp only
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (z i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Q.amplitude_pos n t (i := i) (by omega)).ne'
    simp only [u, scaleRatio, groundTerm, smul_smul, a, Complex.ofReal_div, Complex.ofReal_mul]
    rw [show Q.amplitude n t i = z i by rfl, div_mul_cancel₀ _ hp]
  refine ⟨a, he.symm ▸ Q.ground_approximation s n t (D.selected w) u ?_ ?_⟩
  · intro i hi
    simp only [u, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.selected_error w δ hc hd hd' hi
  · rw [← tailBudget_eq]
    exact h.selected_tail w hc

/-- **Approximation from local equations.** Let `d = n + 2` be the dimension, `0 < ε < 1` and
`w = ⌈√((d + 1) log(2/ε))⌉`. The state `y = Q.cropped s n t w √ε` has at most `min(d, 2w + 3)`
naive kets, is a nonzero vector of the sector, and satisfies `|⟨y, x⟩|² ≥ (1 - ε) ‖x‖² ‖y‖²` with
the zero eigenvector `x`. There is no condition on the chain. For a sector with one ket see
`ground_spec`. -/
theorem local_ground {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let w := radius n (ε / 2)
    let x := Q.ground s (n + 1) t
    let y := Q.cropped s n t w (Real.sqrt ε)
    ((Q.ratioData n t).selected w).card ≤ min (n + 2) (2 * w + 3) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨a, ha⟩ := Q.cropped_error s n t (radius n (ε / 2)) (Real.sqrt_pos.mpr he)
    (Real.sqrt_le_one.mpr he'.le)
  have hh : tailBudget n (radius n (ε / 2)) + (Real.sqrt ε / 2) ^ 2 ≤ ε := by
    linarith only [he, Real.sq_sqrt he.le, radius_spec n (half_pos he)]
  exact ⟨RatioData.selected_card _ _, Q.cropped_mem _ _ _ _ _,
    RelativeApproximation.ray (ha.mono hh) (Q.ground_ne_zero _ _ _) he'⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
