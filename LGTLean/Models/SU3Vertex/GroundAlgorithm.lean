/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.IntegerPlan
import LGTLean.Models.SU3Vertex.AccuracyPlan
import LGTLean.Models.SU3Vertex.RowConstants

/-!
# Programs for the coefficients of the zero eigenvector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The zero eigenvector of the seventh Casimir operator is `Σ_i (-1)^i z_i k_i` with positive integers
`z_i` (`Q.groundMagnitude n t i`), which solve linear equations with four terms each. The functions
of this file can be evaluated in Lean. Their results are absolute values; the coefficient of the
naive ket `k_i` has the sign `(-1)^i`. They do not depend on the species that carries the excess.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.fullArray`: the array `z_0, …, z_N` for the chain with `N + 1`
  kets, computed by one recurrence from each end.
* `LGT.SU3Vertex.LoopChart.LoopChain.compress`: for the chain with `n + 2` kets and `b` bits of
  fidelity, an array of integers for the kets in an interval, the index of its first entry, the
  centre `D.seek` with `D = Q.ratioData n t`, and the number of entries of all tables that were
  computed.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.fullArray_spec`: the entry `i ≤ N` of the first array is
  `z_i`.
* `LGT.SU3Vertex.LoopChart.LoopChain.compress_values`: the second array contains the integers
  `D.integers k S i`, `D = Q.ratioData n t`, with the parameters of `AccuracyPlan.lean`. By
  `plan_spec` the state with these coefficients has squared fidelity at least `1 - 2⁻ᵇ` with the
  zero eigenvector, for `b ≥ 1`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (Q : LoopChain) (n t b : ℕ)

/-- The equations for the chain with `n + 2` kets, with integer coefficients computed from the
seven integers `Q.compile n t`. -/
def integerChain : IntegerChain n := ⟨(Q.compile n t).row⟩

/-- The coefficients `Q.zeroRow n t i` are those of the system `Q.ratioData n t`. -/
theorem row_eq {i : ℕ} (hi : i ≤ n) :
    Q.zeroRow n t i = (Q.ratioData n t).row i := by
  have he : n + 1 - i = n - i + 1 := by omega
  simp only [RatioData.row, ratioData, volAt, ratioP, ratioQ, he, rise_succ, zeroRow,
    innerSlot, outerSlot]
  by_cases hz : i = 0
  · simp [hz]
  · simp only [ite_eq_right hz, show n + 1 - (i - 1) = n - i + 1 + 1 by omega, rise_succ]

/-- The integer equations are the equations `Q.ratioData n t` over `ℝ`. -/
theorem integerChain_models : (Q.integerChain n t).Models (Q.ratioData n t) := by
  intro i hi
  rw [← Q.row_eq n t hi]
  simp only [integerChain, Q.compile_eq n t hi, Row.map, map_row_a, map_row_b, map_row_c, map_row_d]

/-- **The approximation with `b` bits of fidelity**, as an array of nonnegative integers together
with the index of its first entry, the centre, and the number of table entries computed. The entry
at index `i` is the coefficient of the signed ket `(-1)^i k_i`, for either choice of the
species. -/
def compress :=
  (Q.integerChain n t).run (binaryWidth n b) (binaryMargin n b) (binaryLimit n b)

/-- The array of `Q.compress n t b` has the entry `D.integers k S i` at the indices at distance at
most `w + 1` from the centre, with `D = Q.ratioData n t`, `w = binaryWidth n b`,
`k = binaryMargin n b`, `S = binaryLimit n b`, and zero at all others. -/
theorem compress_values (i : Fin (n + 2)) :
    let D := Q.ratioData n t
    (Q.compress n t b).array.atSite i =
      if i ∈ D.selected (binaryWidth n b) then
        D.integers (binaryMargin n b) (binaryLimit n b) i else 0 :=
  (Q.integerChain_models n t).get _ _ _ ((Q.amplitude_fits n t).seek_le (Q.curvature n t)) i

/-- The integers `z_0, …, z_N` for the chain with `N + 1` kets, computed by one recurrence from
each end. -/
def fullArray (N : ℕ) (t : ℕ) : Array ℤ :=
  table (Q.compile (N - 1) t).row N

/-- The entry `i ≤ N` of `Q.fullArray N t` is the absolute value `z_i` of the coefficient in the
zero eigenvector. -/
theorem fullArray_spec (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    lookup (Q.fullArray N t) i = Q.groundMagnitude N t i := by
  rw [fullArray, lookup_table _ _ hi]
  cases N with
  | zero =>
    rw [show i = 0 by omega]
    simp [coefficient, FourTerm.right, FourTerm.left, FourTerm.cut, groundMagnitude]
  | succ N =>
    exact map_coefficient (RingHom.id ℤ) (w := (Q.compile N t).row) (v := Q.zeroRow N t)
      (fun j hj ↦ by rw [Q.compile_eq N t (by omega)]; rfl) hi

end LGT.SU3Vertex.LoopChart.LoopChain

end
