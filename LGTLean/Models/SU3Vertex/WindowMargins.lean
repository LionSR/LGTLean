/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactCoefficients
import LGTLean.Models.SU3Vertex.ShootingMargins

/-!
# Polynomial inequalities for four consecutive columns of the two factors

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`.

Let `A = Q.mat false n t` and `B = Q.mat true n t` be the real five-diagonal matrices of `T_A T_A†`
and `T_B T_B†`, with denominators cleared, in chains of `n + 1` kets with the signs `(-1)^j`, which
have `t` unpaired determinants for `A` and `t + 1` for `B`. Their off-diagonal entries are
nonpositive. In the sector with `n + 2` kets the nonzero eigenvalues of the seventh Casimir operator
`(T_A T_B)† T_A T_B` are those of `A B`, divided by `Q.totalScale n t > 0`.

In column `j` let `X = Q.x + j` and `Y = Q.y + n - j` be the triples of link powers
(`Q.leftCounts n j`, `Q.rightCounts n j`), and `v_j = X₀ X₁ X₂` (`Q.volumeAt n j`). Above the
diagonal `A_{j-1,j} = -v_j p_j` and `A_{j-2,j} = -v_j v_{j-1}` with `p_j = Q.rateAt false n t j`,
and `B` has the same form with `q_j = Q.rateAt true n t j`. Let `T = Q.stepScale n t`. Every
eigenvalue `σ² > 0` of `A B`, `σ > 0`, satisfies `σ ≤ T²`.

To prove that the eigenvalues of `A B` are simple one solves the first rows of `A u + σ z = 0`,
`B z + σ u = 0` from positive values at site `0`, with a coupling that grows from `0` to `σ`. In a
*contact* at `i` one of the two components has its first zero, at the site `i + 1`. The entries of
`A` and `B` near `i` then satisfy the inequalities `ManyBody.InversePositive.Contact`.

For a first zero in the component of the factor `s` (`false` for `A`; for `true` exchange `A` and
`B`) they involve `P = p_{i+2}`, `Q' = q_{i+1}`, `K = p_i`, `R = q_i + v_{i-1}`, `d = A_{ii}`,
`D = B_{ii}`, `E = A_{i-1,i-1}` and `β = B_{i-1,i-1} - ∑ j < i - 1, |B_{j,i-1}|`. These are
polynomials in `X`, `Y` at column `i` and in `t`, called `front`, `opposite`, `edgeValue`,
`siteValue`, `prior`, `remainder` (`ContactCoefficients.lean`).

For sorted triples `X = x + 1`, `Y = y + 2` with `x, y ≥ 0`, and `t ≥ 0`, this file proves

* `P ≤ K`,
* `6 E < K P` (`strength`),
* `c (P + R) < P Q' - D` with `c = P / 6` for `s = false`, `c = 3 P / 8` for `s = true`
  (`separation`),

and deduces `(P + R) E < K (P Q' - D)` (`gap_test`). These are the hypotheses under which a
contact gives lower bounds for the squared coupling.

Each inequality is a polynomial of degree at most six in seven nonnegative variables: the smallest
entry and the gaps of each sorted triple, and `t`. Its coefficients are nonnegative with positive
constant term, which is checked in the Lean kernel (`Net/PolynomialCertificate`).

## Main definitions

* `LGT.SU3Vertex.LoopChart.Shooting.Test`, `LGT.SU3Vertex.LoopChart.Shooting.localMargin` — the
  three inequalities and the polynomials that have to be positive.

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.local_margins` — the three inequalities.
* `LGT.SU3Vertex.LoopChart.Shooting.gap_test` — the consequence `(P + R) E < K (P Q' - D)`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

open ManyBody.InversePositive

/-- The names of the three polynomial inequalities for four consecutive columns. -/
inductive Test
  /-- The inequality `P < K`. -/
  | drop
  /-- The inequality `6 E < K P`. -/
  | strength
  /-- The inequality `c (P + R) < P Q' - D`. -/
  | separate

section Raw

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- The polynomial whose positivity is the given inequality: `K - P`, or `K P - 6 E`, or
`6 u - P (P + R)` for `s = false` and `8 u - 3 P (P + R)` for `s = true`, where `u = P Q' - D`. -/
def localMargin (test : Test) :=
  let p := front s x y t
  let r := edgeValue (!s) x y t + volume (x - 1)
  let u := p * opposite s x y t - siteValue (!s) x y t
  let a : R := 2 + 2 + 2
  match test with
  | .drop => edgeValue s x y t - p
  | .strength => edgePair s x y t - a * prior s x y t
  | .separate => if s then (a + 2) * u - (2 + 1 : R) * p * (p + r)
    else a * u - p * (p + r)

end Raw

variable (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

/-- The polynomial `localMargin` at `X = x + 1`, `Y = y + 2` for sorted `x, y`, as a formal
expression in seven variables: the smallest entry and the two gaps of `x` and of `y`, and `t`. -/
def checkAt (i : Test) : Expr 7 :=
  localMargin s (stages inputX + 1) (stages inputY + 1 + 1) inputT i

/-- The kernel check that each of the polynomials minus `1` has nonnegative coefficients. -/
theorem check_local (i : Test) : short.input (checkAt s i - 1) = true := by
  cases i <;> cases s <;> decide +kernel

private theorem eval_test (i : Test) (a b : Fin 3 → ℝ) (t : ℝ) :
    (checkAt s i).value (inputs a b t) =
      localMargin s (stages a + 1) (stages b + 1 + 1) t i := by
  cases i <;> cases s <;> rfl

/-- For sorted triples `x, y ≥ 0` and `t ≥ 0`, at the link numbers `X = x + 1`, `Y = y + 2`, one
has `P ≤ K`, `6 E < K P`, and `c (P + R) < P Q' - D`, where `c = P / 6` for `s = false` and
`c = 3 P / 8` for `s = true`. -/
theorem local_margins (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ho : InOrder x) (ho' : InOrder y) :
    front s (x + 1) (y + 1 + 1) t ≤ edgeValue s (x + 1) (y + 1 + 1) t ∧
      strength s (x + 1) (y + 1 + 1) t ∧ separation s (x + 1) (y + 1 + 1) t := by
  have hp (i : Test) : 0 < localMargin s (x + 1) (y + 1 + 1) t i := by
    obtain ⟨a, ha, rfl⟩ := ho.exists_stages hx
    obtain ⟨b, hb, rfl⟩ := ho'.exists_stages hy
    rw [← eval_test]
    exact Grid.pos short_good (check_local s i) _ (inputs_nonneg ha hb ht)
  refine ⟨(sub_pos.mp (hp .drop)).le, ?_, ?_⟩
  · have h := hp .strength
    dsimp only [localMargin] at h
    unfold strength
    linarith only [h]
  · have h := hp .separate
    cases s <;>
      simp only [localMargin, separation, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;>
      linarith only [h]

private theorem gap_arithmetic (s : Bool) {P Q K R D E : ℝ}
    (hp : 0 < P) (hk : 0 < K) (hr : 0 ≤ R)
    (he : 6 * E < K * P)
    (hs : (if s then 3 * P / 8 else P / 6) * (P + R) < P * Q - D) :
    (P + R) * E < K * (P * Q - D) := by
  have hm : P / 6 * (P + R) < P * Q - D := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (add_nonneg hp.le hr)) hs
    split <;> linarith only [hp]
  linarith only [mul_lt_mul_of_pos_left hm hk,
    mul_lt_mul_of_pos_right he (add_pos_of_pos_of_nonneg hp hr)]

/-- If `P, K > 0`, `R ≥ 0`, `6 E < K P` and the inequality `separation` holds, then
`(P + R) E < K (P Q' - D)`. -/
theorem gap_test (hp : 0 < front s x y t) (hk : 0 < edgeValue s x y t)
    (hr : 0 ≤ edgeValue (!s) x y t + volume (x - 1))
    (he : strength s x y t) (hs : separation s x y t) :
    (front s x y t + (edgeValue (!s) x y t + volume (x - 1))) * prior s x y t <
    edgeValue s x y t * (front s x y t * opposite s x y t - siteValue (!s) x y t) :=
  gap_arithmetic s hp hk hr he hs

end LGT.SU3Vertex.LoopChart.Shooting

end
