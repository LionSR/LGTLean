/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.IntegerPlan
import LGTLean.Models.SU3Vertex.AccuracyPlan
import LGTLean.Models.SU3Vertex.RowConstants

/-!
# Executable coefficients in Lean

For dimension n+2 the input consists of the two residual
triples, n, the excess t and the target b in bits. The output
is a short array of magnitudes in increasing ket order plus
its starting index, the chosen center and the work count.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (Q : LoopChain) (n t b : ℕ)

/-- Compile the integer equations once for all the local solves. -/
def integerChain : IntegerChain n := ⟨(Q.compile n t).row⟩

theorem row_eq {i : ℕ} (hi : i ≤ n) :
    Q.zeroRow n t i = (Q.ratioData n t).row i := by
  have he : n + 1 - i = n - i + 1 := by omega
  simp only [RatioData.row, ratioData, volAt, ratioP, ratioQ, he, rise_succ, zeroRow,
    innerSlot, outerSlot]
  by_cases hz : i = 0
  · simp [hz]
  · simp only [ite_eq_right hz, show n + 1 - (i - 1) = n - i + 1 + 1 by omega, rise_succ]

theorem integerChain_models : (Q.integerChain n t).Models (Q.ratioData n t) := by
  intro i hi
  rw [← Q.row_eq n t hi]
  simp only [integerChain, Q.compile_eq n t hi, Row.map, map_row_a, map_row_b, map_row_c, map_row_d]

/-- **Run the integer algorithm.** The approximation uses the signed kets,
so negate the entries at odd global indices for the unsigned ket basis.
The array is valid in either species convention. -/
def compress :=
  (Q.integerChain n t).run (binaryWidth n b) (binaryMargin n b) (binaryLimit n b)

theorem compress_values (i : Fin (n + 2)) :
    let D := Q.ratioData n t
    (Q.compress n t b).array.atSite i =
      if i ∈ D.selected (binaryWidth n b) then
        D.integers (binaryMargin n b) (binaryLimit n b) i else 0 :=
  (Q.integerChain_models n t).get _ _ _ ((Q.amplitude_fits n t).seek_le (Q.curvature n t)) i

/-- The whole exact kernel in increasing order, in two sweeps. -/
def fullArray (N : ℕ) (t : ℕ) : Array ℤ :=
  table (Q.compile (N - 1) t).row N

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
