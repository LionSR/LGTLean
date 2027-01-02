/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SecondLevel
import LGTLean.Models.SU3Vertex.LongPath
import LGTLean.Net.InversePositive.ThreeLevels

/-!
# The three smallest positive eigenvalues of the seventh Casimir operator

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`. In the sector with
`n + 2` kets, `Q.lift s n t ξ = ∑ j, ξ_j (e_j - e_{j+1})` maps `ℂ^(n+1)` bijectively onto the
orthogonal complement of the one-dimensional kernel of `C_T`, and
`N • C_T (Q.lift s n t ξ) = Q.lift s n t (A B ξ)`. Here `A = Q.mat false n t` and
`B = Q.mat true n t` are the real five-diagonal matrices of `T_A T_A†` and `T_B T_B†`, with
denominators cleared, in chains of `n + 1` signed kets, which have `t` unpaired determinants for `A`
and `t + 1` for `B`. Their off-diagonal entries are nonpositive, and `N = Q.totalScale n t > 0`.

For a sector of dimension at least four this file proves that the three smallest positive
eigenvalues `a < b < c` of `C_T` are simple, and describes their eigenvectors. There are real
vectors `v, x, y` of length at least three, with `Q.lift` of `v, x, y` eigenvectors for `a, b, c`,
such that

* `v_i > 0` for all `i`;
* the ratios `x_i / v_i` increase strictly with `i`;
* the slopes `(y_{i+1}/v_{i+1} - y_i/v_i) / (x_{i+1}/v_{i+1} - x_i/v_i)` increase strictly with
  `i`. So the points `(x_i / v_i, y_i / v_i)` are the vertices of a strictly convex polygonal
  line.

The proof. The inverse of `A B` has positive entries, so by the Perron–Frobenius theorem the
smallest eigenvalue is simple with a positive eigenvector `v`. Passing to differences of the
ratios to `v` removes this eigenvalue. The reduced problem has the same structure, by an
inequality for three consecutive sites. A second reduction uses the inequality for four
consecutive sites in `LongPath.lean`.

This is a partial result on the conjecture of arXiv:2407.19181v2 before Eq. (76), which is proved
in full in `SeventhSpectrum.lean` by another method. The hypothesis on `PerronFor` is the
Perron–Frobenius theorem for nonnegative matrices, proved as `perronFor`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.Mode` — an eigenvalue that is the next one above a threshold,
  with a generator of its eigenspace.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.three_levels` — the three smallest positive eigenvalues and
  their eigenvectors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- In the sector with `n + 2` kets the number `b > a` is the smallest eigenvalue of the seventh
Casimir operator above `a`, it is simple, and its eigenspace is spanned by
`∑ i, x_i (e_i - e_{i+1})`, where the `e_i` are the signed kets. -/
def Mode (a b : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  IsSimpleLevel (Q.weight (n + 1) t s) a b ∧
  sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (b : ℂ) =
    Submodule.span ℂ {Q.lift s n t (fun i ↦ (x i : ℂ))}

/-- If `b > a ≥ 0` is the smallest eigenvalue of the matrix `A B` above `a`, simple, with
eigenvector `x`, then `b / N` is the smallest eigenvalue of the seventh Casimir operator above
`a / N`, with the eigenvector given by `x`. -/
theorem mode {Q : LoopChain} {n t : ℕ} {a b : ℝ} {x : Fin (n + 1) → ℝ} (ha : 0 ≤ a)
    (h : IsNext (Q.product n t) a b x) :
    Q.Mode s n t (a / Q.totalScale n t) (b / Q.totalScale n t) x :=
  ⟨simpleLevel s ha h, level_eigenspace s ha h⟩

/-- **The three smallest positive eigenvalues.** In a sector with `n + 3 ≥ 4` kets the three
smallest positive eigenvalues `a < b < c` of the seventh Casimir operator are simple. Their
eigenvectors have coordinates `v, x, y` with `v_i > 0`, such that `x_i / v_i` increases strictly
and the polygonal line with vertices `(x_i / v_i, y_i / v_i)` has strictly increasing slopes. -/
theorem three_levels [Nonempty (Fin n)]
    (pf : ∀ k : ℕ, [Nonempty (Fin k)] → PerronFor (Fin k)) :
    ∃ (a b c : ℝ) (v x y : Fin (n + 2) → ℝ),
      Q.Mode s (n + 1) t 0 a v ∧ Q.Mode s (n + 1) t a b x ∧ Q.Mode s (n + 1) t b c y ∧
      (∀ i, 0 < v i) ∧ StrictMono (x / v) ∧ StrictMono (project v y / project v x) := by
  obtain ⟨l, v, h⟩ := Q.bottom (n + 1) t (pf _)
  obtain ⟨r, u, x, y, hx, hy, hm⟩ := (Q.matrix_pair (n + 1) t).three pf h
    (Q.cross false _ _) (Q.cross true _ _) (Q.longCross false _ _) (Q.longCross true _ _)
  change IsNext (Q.product (n + 1) t) l r x at hx
  change IsNext (Q.product (n + 1) t) r u y at hy
  have hv := mode s le_rfl (firstLevel h)
  rw [zero_div] at hv
  exact ⟨_, _, _, v, x, y, hv, mode s h.pos.le hx, mode s (h.pos.trans hx.lt).le hy, h.strict, hm⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
