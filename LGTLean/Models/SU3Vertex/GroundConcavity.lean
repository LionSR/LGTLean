/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RegularRatios
import LGTLean.Models.SU3Vertex.AlternatingKernel

/-!
# Log-concavity of the coefficients of the zero eigenvector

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

The zero eigenvector of the seventh Casimir operator `C_T` on the sector with `n + 2` kets is
`ψ = Σ_i (-1)^i z_i k_i` with positive integers `z_i`. Here they are regarded as real numbers
(`Q.amplitude n t i`). Write `V(x + i) = (x₀ + i)(x₁ + i)(x₂ + i)` (`volAt x i`).

## Main results

For `0 ≤ i < n`:

* `LGT.SU3Vertex.LoopChart.LoopChain.amplitude_log_concave`: `z_i z_{i+2} < z_{i+1}²`.
* `LGT.SU3Vertex.LoopChart.LoopChain.amplitude_volume`: the stronger inequalities
  `V(x + i + 2) z_i z_{i+2} < V(x + i + 1) z_{i+1}²` and
  `V(y + n - i + 1) z_i z_{i+2} < V(y + n - i) z_{i+1}²`.

They follow from the equations for `z` with the coefficients `Q.ratioData n t` (`amplitude_fits`)
and the regularity of these coefficients (`ratios_regular`). The naive kets are not orthogonal, so
`z_i²` is not a probability; `GroundOverlaps.lean` relates the `z_i` to norms.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- The absolute value `z_i` of the coefficient of the ket `i` in the zero eigenvector `ψ` of the
chain with `n + 2` kets, as a real number. -/
def amplitude (i : ℕ) : ℝ := Q.groundMagnitude (n + 1) t i

/-- `z_i > 0` for `0 ≤ i ≤ n + 1`. -/
theorem amplitude_pos {i : ℕ} (hi : i ≤ n + 1) : 0 < Q.amplitude n t i :=
  Int.cast_pos.mpr (Q.groundMagnitude_pos _ _ hi)

/-- The equation `a z_{i-1} + b z_i = c z_{i+1} + d z_{i+2}` for `0 ≤ i ≤ n`, with the coefficients
`(a, b, c, d)` of `Q.zeroRow n t i`. -/
theorem amplitude_equation {i : ℕ} (hi : i ≤ n) :
    let u := Q.zeroRow n t i (R := ℝ)
    u.a * Q.amplitude n t (i - 1) + u.b * Q.amplitude n t i =
      u.c * Q.amplitude n t (i + 1) + u.d * Q.amplitude n t (i + 2) := by
  have h := congrArg (Int.castRingHom ℝ) (equation (Q.zeroRow n t (R := ℤ)) (n + 1)
    (Q.row_left n t) (Q.row_right n t) (Nat.lt_succ_of_le hi))
  simp only [map_add, map_mul, map_row_a, map_row_b, map_row_c, map_row_d, Int.coe_castRingHom] at h
  exact h

/-- The numbers `z_i` are a positive solution of the equations with the coefficients
`Q.ratioData n t`. -/
theorem amplitude_fits : (Q.ratioData n t).Fits (Q.amplitude n t) where
  pos _ := Q.amplitude_pos n t
  equation i hi := by
    have h := Q.amplitude_equation n t hi
    simp only [zeroRow, innerSlot, outerSlot] at h
    have he : n + 1 - i = n - i + 1 := by omega
    by_cases hz : i = 0
    · simp only [ratioData, volAt, ratioP, ratioQ, ite_eq_left hz, he, rise_succ]
      simpa only [hz, ite_true] using h
    · simp only [ratioData, volAt, ratioP, ratioQ, ite_eq_right hz, he,
        show n + 1 - (i - 1) = n - i + 1 + 1 by omega, rise_succ]
      simpa only [hz, ite_false] using h

/-- **Strong log-concavity.** For `0 ≤ i < n`, `V(x + i + 2) z_i z_{i+2} < V(x + i + 1) z_{i+1}²`
and `V(y + n - i + 1) z_i z_{i+2} < V(y + n - i) z_{i+1}²`. -/
theorem amplitude_volume {i : ℕ} (hi : i < n) :
    volAt Q.x (i + 2) * (Q.amplitude n t i * Q.amplitude n t (i + 2)) <
      volAt Q.x (i + 1) * (Q.amplitude n t (i + 1)) ^ 2 ∧
    volAt Q.y (n - i + 1) * (Q.amplitude n t i * Q.amplitude n t (i + 2)) <
      volAt Q.y (n - i) * (Q.amplitude n t (i + 1)) ^ 2 := by
  simpa only [ratioData, show n + 1 - i = n - i + 1 by omega, Nat.add_sub_add_right]
    using (Q.amplitude_fits n t).log_concave (Q.ratios_regular n t) hi

/-- `z_i z_{i+2} < z_{i+1}²` for `0 ≤ i < n`. -/
theorem amplitude_log_concave {i : ℕ} (hi : i < n) :
    Q.amplitude n t i * Q.amplitude n t (i + 2) < (Q.amplitude n t (i + 1)) ^ 2 := by
  have h : volAt Q.x (i + 1) < volAt Q.x (i + 2) := by
    simp only [volAt, rise_succ]
    exact Ratios.volume_grows _
  apply lt_of_mul_lt_mul_left _ (volAt_pos Q.x (Nat.succ_pos i)).le
  exact (mul_le_mul_of_nonneg_right h.le
    (mul_pos (Q.amplitude_pos _ _ (by omega)) (Q.amplitude_pos _ _ (by omega))).le).trans_lt
    (Q.amplitude_volume n t hi).1

end LGT.SU3Vertex.LoopChart.LoopChain

end
