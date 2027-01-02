/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LocalGroundCost
import LGTLean.Net.Krylov.IntegerVector
import LGTLean.Net.Krylov.BlockSize

/-!
# Approximating the zero eigenvector with small integer coefficients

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
`ψ = Σ_i z_i g_i` with `z_i > 0` and the signed kets `g_i = ±k_i` after the exchange. Let
`D = Q.ratioData n t` be the coefficients of the linear equations for `z`, and `D.seek` an index
within distance one of every maximum of `z`, found by bisection.

The integers `D.integers k S i` are computed outwards from `D.seek`, where the value is at most
`S`. Each is obtained from the previous one by multiplication with an estimate of the ratio of
neighbouring `z_i` and rounding down. The ratios come from equations on blocks of `k + 1`
neighbouring pairs, extended by `k` equations on each side.

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.integer_ground`: let `0 < ε < 1`,

    w ≥ ⌈√((d + 1) log(2/ε))⌉,  k ≥ ⌈log_7 ⌈(w + 1)/√ε⌉⌉,  S ≥ ⌈8(w + 2)(2w + 3)/ε⌉.

Then `y = Σ_i D.integers k S i · g_i`, summed over the indices at distance at most `w + 1` from
`D.seek`, has at most `min(d, 2w + 3)` terms with coefficients between `0` and `S`; it is a nonzero
vector of the sector with `|⟨y, ψ⟩|² ≥ (1 - ε) ‖y‖² ‖ψ‖²`; and the systems that are solved have
together at most `10 √(d - 1) + 6(w + 1 + k)` unknowns. All bounds are uniform in `x`, `y`, `t`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

/-- The state `Σ_i m_i g_i` with the integers `m_i = D.integers k S i`, summed over the indices at
distance at most `w + 1` from `D.seek`. -/
def integerState (w k S : ℕ) :=
  let D := Q.ratioData n t
  ∑ i ∈ D.selected w, (D.integers k S i : ℂ) • Q.signedKet s (n + 1) t i

/-- The state with integer coefficients lies in the sector. -/
theorem integerState_mem (w k S : ℕ) :
    Q.integerState s n t w k S ∈ sector (Q.weight (n + 1) t s) := by
  unfold integerState
  refine sum_mem fun i _ ↦ ?_
  rw [signedKet, alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega)))

variable {ε : ℝ} {w k S : ℕ}

/-- If `w ≥ ⌈√((n + 3) log(1/ε))⌉`, then the tail bound `exp(-w(w + 1)/(n + 3))` is at most `ε`. -/
theorem tail_spec (he : 0 < ε) (hw : radius n ε ≤ w) : tailBudget n w ≤ ε := by
  have h₁ := (Real.sqrt_le_left (Nat.cast_nonneg w)).mp (Nat.ceil_le.mp hw)
  rw [tailBudget, ← Real.le_log_iff_exp_le he, div_le_iff₀ (by positivity : (0 : ℝ) < n + 3)]
  linarith only [h₁, Nat.cast_nonneg (α := ℝ) w]

/-- Under the stated lower bounds on `w`, `k`, `S` there is a scalar `a` with `‖a y - ψ‖² ≤ ε ‖ψ‖²`
for the state `y = Q.integerState s n t w k S`. -/
theorem integerState_error (he : 0 < ε) (hw : radius n (ε / 2) ≤ w)
    (hk : padding (w + 1) (Real.sqrt ε) ≤ k) (hS : ceiling (w + 1) ε ≤ S) :
    ∃ a : ℂ, RelativeApproximation (Q.ground s (n + 1) t)
      (a • Q.integerState s n t w k S) ε := by
  let D := Q.ratioData n t
  let z := Q.amplitude n t
  have h := Q.amplitude_fits n t
  have hc := Q.curvature n t
  obtain ⟨a, ha⟩ := h.integers_weighted hc w he hk hS
  let u := fun i : Fin (n + 2) ↦ ((a * D.integers k S i / z i : ℝ) : ℂ)
  have he' : (a : ℂ) • Q.integerState s n t w k S =
      ∑ i ∈ D.selected w, u i • Q.groundTerm s n t i := by
    unfold integerState
    dsimp only
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (z i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Q.amplitude_pos n t (i := i) (by omega)).ne'
    simp only [u, groundTerm, smul_smul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [show Q.amplitude n t i = z i by rfl, div_mul_cancel₀ _ hp]
  refine ⟨a, he'.symm ▸ ?_⟩
  refine ((Q.ground_expansion s n t).approximate_weighted (D.selected w) u
    (δ := ε / 2) (ε := ε / 2) ?_ ?_).mono (by linarith)
  · simp only [u, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ha
  · have hs := h.selected_tail w hc
    rw [tailBudget_eq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (tail_spec n (half_pos he) hw)
      (Finset.sum_nonneg fun i _ ↦ (h.pos i.val (by omega)).le))

/-- **Approximation with small integers.** Let `0 < ε < 1`, and let `w`, `k`, `S` be at least
`radius n (ε / 2)`, `padding (w + 1) √ε` and `ceiling (w + 1) ε`. The state
`y = Q.integerState s n t w k S` has at most `min(n + 2, 2w + 3)` terms, its coefficients are at
most `S`, the systems solved have together at most `10 √(n + 1) + 6(w + 1 + k)` unknowns, and `y`
is a nonzero vector of the sector with `|⟨y, x⟩|² ≥ (1 - ε) ‖x‖² ‖y‖²` for the zero eigenvector
`x`. A system for one block has at most `3k + 2` unknowns by `extent_bound`. -/
theorem integer_ground (he : 0 < ε) (he' : ε < 1) (hw : radius n (ε / 2) ≤ w)
    (hk : padding (w + 1) (Real.sqrt ε) ≤ k) (hS : ceiling (w + 1) ε ≤ S) :
    let D := Q.ratioData n t
    let x := Q.ground s (n + 1) t
    let y := Q.integerState s n t w k S
    (D.selected w).card ≤ min (n + 2) (2 * w + 3) ∧
      (∀ i ∈ D.selected w, D.integers k S i ≤ S) ∧
      (D.totalWork w k : ℝ) ≤ 10 * Real.sqrt (n + 1) + 6 * (w + 1 + k) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h := Q.amplitude_fits n t
  have hc := Q.curvature n t
  obtain ⟨a, ha⟩ := Q.integerState_error s n t he hw hk hS
  exact ⟨selected_card _ _, fun i hi ↦ h.integers_bound hc ((ceiling_pos _ he).trans_le hS) hi k,
    totalWork_le (h.seek_le hc) w k, Q.integerState_mem _ _ _ _ _ _,
    RelativeApproximation.ray ha (Q.ground_ne_zero _ _ _) he'⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
