/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactInputs

/-!
# The six polynomial comparisons in the shooting argument

Let `Q : LoopChain` and the number `t` of unpaired determinants describe a sector of a trivalent
`SU(3)` vertex with `n + 2` naive kets. The nonzero eigenvalues of the seventh Casimir operator
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) on it are those of `A B`, divided by
`Q.totalScale n t > 0`. Here `A = Q.mat false n t` and `B = Q.mat true n t` are real five-diagonal
matrices of order `n + 1` with nonpositive off-diagonal entries.

To prove that the eigenvalues of `A B` are simple one solves the first rows of `A u + σ z = 0`,
`B z + σ u = 0` from positive values at site `0`, with a coupling that grows from `0` to `σ`. A
*contact* at `i` (`ManyBody.InversePositive.Contact`) is a first zero of one of the two
components, at the site `i + 1`. It implies inequalities between the entries of `A` and `B` near
`i`.

Column `i` depends on the triples `X = Q.x + i` and `Y = Q.y + n - i`. After sorting both and, if
necessary, reversing the chain, `X = (i, i + g₁, i + g₁ + g₂)` and `Y = (j, j + g₃, j + g₃ + g₄)`,
`j = n - i`, with gaps `g_k ≥ 0` and `2 g₁ + g₂ ≤ 2 g₃ + g₄`. Three linear images of the orthant
`[0, ∞)⁴`, the chambers `both`, `last`, `first` (`Chamber`), cover this cone of gaps. With `i - 1`,
`j - 2` and `t` one gets seven free nonnegative variables `z : Fin 7 → ℝ`.

Let `W` be the product of upper bounds for the absolute column sums of `A` and `B`, `F` an upper
bound for those from column `i` on, `L` and `U` the lower bounds for the squared coupling at a
contact (`firstBound`, `secondBound`, divided by `16`), and `S = 2 g₁ + g₂ + 2 g₃ + g₄`. In each
chamber the comparison `Checked c s` implies, up to a factor `16`,

  `W a + 5 F² S ≤ L (a + S)`,   `a = 10 n + t`,   for `s = false`,
  `W (a + b) + 10 F² S ≤ L (a + S) + U (b + S)`,   `a = 22 n + 32 t`, `b = 30 t`,   for `s = true`.

Since `L < τ² ≤ W` and `U ≤ τ²` for the coupling `τ` at a contact, this forces `5 F² < τ²`
(`TailThreshold.lean`). For `s = true` the two lower bounds `L` and `U` are combined, as neither
alone gives a bound uniform in `t`.

The inequalities are proved by comparing the coefficients of polynomials. The Lean kernel carries
this out on natural numbers in which the coefficients are packed as digits
(`Net/PolynomialCertificate`).

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.checked` — the comparison holds for all three chambers and
  both factors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

-- A large check at a time. Both factors use the same weights.
set_option Elab.async false
set_option maxRecDepth 4000

/-- The comparison for chamber `both` and the factor `A`. -/
theorem both_false : Checked .both false :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

/-- The comparison for chamber `both` and the factor `B`. -/
theorem both_true : Checked .both true :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

/-- The comparison for chamber `last` and the factor `A`. -/
theorem last_false : Checked .last false :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

/-- The comparison for chamber `last` and the factor `B`. -/
theorem last_true : Checked .last true :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

/-- The comparison for chamber `first` and the factor `A`. -/
theorem first_false : Checked .first false :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

/-- The comparison for chamber `first` and the factor `B`. -/
theorem first_true : Checked .first true :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

/-- For every chamber `c` and factor `s` the coefficients of `upper c s` are at most those of
`lower c s`, and both pass the size tests. -/
theorem checked (c : Chamber) (s : Bool) : Checked c s := by
  cases c <;> cases s
  · exact both_false
  · exact both_true
  · exact last_false
  · exact last_true
  · exact first_false
  · exact first_true

end LGT.SU3Vertex.LoopChart.Shooting

end
