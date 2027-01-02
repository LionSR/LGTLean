/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirGap
import LGTLean.Models.SU3Vertex.LoopComparison
import LGTLean.Net.InversePositive.Pair

/-!
# The two lowest positive eigenvalues of the seventh Casimir operator

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the sector with `n + 2` kets, the positive eigenvalues of the seventh Casimir operator `C_T` are
those of `M_A M_B / H` with two real five-diagonal matrices `M_A = Q.mat false n t`,
`M_B = Q.mat true n t` of order `n + 1` and a number `H > 0`. An injective linear map
`D = Q.lift s n t` takes the eigenvectors of `M_A M_B` to those of `C_T`.

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.two_levels`: let `n ≥ 1`, so that the sector has dimension at
least three. Then the least positive eigenvalue `a` of `C_T` on the sector and the next one `b`
exist and are simple. The eigenspaces are spanned by `D v` and `D u`, where `v, u ∈ ℝ^{n+1}`, all
`v_i` are positive, and `u_i / v_i` is strictly increasing in `i`.

The theorem takes the Perron–Frobenius theorem for matrices of orders `n + 1` and `n` as arguments,
in the form `ManyBody.InversePositive.PerronFor`, which is proved as
`ManyBody.InversePositive.perronFor`.

The matrices `M_A`, `M_B` have nonpositive off-diagonal entries and positive real eigenvalues, so
that the inverse of `M_A M_B` is positive, which gives `a` and `v`. The same argument for the
differences of consecutive `u_i / v_i` gives `b`; its sign condition is `cross`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The matrices `M_A` and `M_B` are five-diagonal, with nonpositive off-diagonal entries, negative
entries next to the diagonal, and positive real eigenvalues. -/
theorem matrix_pair : Pair (Q.mat false n t) (Q.mat true n t) :=
  ⟨Q.fiveZ _ _ _, Q.fiveZ _ _ _, Q.positiveRoots _ _ _, Q.positiveRoots _ _ _⟩

/-- **The two lowest positive eigenvalues.** Let `n ≥ 1`. On the sector with `n + 2` kets, `C_T`
has a least positive eigenvalue `a` and a next eigenvalue `b > a`, both simple. Their eigenvectors
are `D v` and `D x` with `v_i > 0` and `x_i / v_i` strictly increasing. This is a partial result on
the statement of arXiv:2407.19181v2 before Eq. (76). -/
theorem two_levels [Nonempty (Fin n)] (pf : PerronFor (Fin (n + 1))) (pf' : PerronFor (Fin n)) :
    ∃ (a b : ℝ) (v x : Fin (n + 1) → ℝ), (∀ i, 0 < v i) ∧ StrictMono (x / v) ∧
      IsSimpleGap (Q.weight (n + 1) t s) a ∧ IsSimpleLevel (Q.weight (n + 1) t s) a b ∧
      sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (a : ℂ) =
        Submodule.span ℂ {Q.lift s n t (fun i ↦ (v i : ℂ))} ∧
      sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (b : ℂ) =
        Submodule.span ℂ {Q.lift s n t (fun i ↦ (x i : ℂ))} := by
  obtain ⟨l, v, h⟩ := Q.bottom n t pf
  obtain ⟨r, x, hr, hm⟩ :=
    (Q.matrix_pair n t).second pf pf' h (Q.cross false n t) (Q.cross true n t)
  change IsNext (Q.product n t) l r x at hr
  exact ⟨_, _, v, x, h.strict, hm, simpleGap s h, simpleLevel s h.pos.le hr,
    level_eigenspace s le_rfl (firstLevel h), level_eigenspace s h.pos.le hr⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
