/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralResolution
import LGTLean.Net.Krylov.CyclicObservation

/-!
# A cyclic vector for the integer matrix of the seventh Casimir operator

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`, and consider the sector
with `n + 2` kets. In its basis `e_0 - e_1, …, e_n - e_{n+1}, e_{n+1}` (`Q.assemble s n t`), after a
diagonal change of coordinates (`Q.encode`), the operator `N • C_T`, `N = Q.totalScale n t > 0`, has
an integer matrix `M = Q.completeMat n t` of order `n + 2`, with at most four nonzero diagonals on
each side and the entries `1` on the outermost upper one. We call `z ∈ ℂ` a root if `z - M`
(`Q.fullPencil n t z`) is singular. This is the equation `Q.localDet n t (Int.castRingHom ℂ) z = 0`,
where `localDet` is, up to sign, `z` times a determinant of order at most four. The eigenvalues of
`C_T` in the sector are the numbers `z / N` for the roots `z`.

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). Results:

* The coordinate vector `ε_k` is cyclic for the transpose of `M`: the matrix with the columns
  `ε_k, Mᵀ ε_k, …, (Mᵀ)^(n+1) ε_k` has nonzero determinant.
* The integer polynomial `Q.levelPolynomial n t`, the characteristic polynomial of `M`, is
  separable over `ℚ`.

The index `k` depends only on the two triples of `Q`, not on `t`. The first statement follows
since `M` has `n + 2` distinct eigenvalues, and every eigenvector has nonzero coordinate `k`, so
that the determinant is a Vandermonde determinant up to a nonzero factor.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.cyclic_integer`,
  `LGT.SU3Vertex.LoopChart.LoopChain.level_separable`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Krylov

/-- For the integer matrix `M` of the operator of arXiv:2407.19181v2, Eq. (67), on a sector with
`n + 2` kets, the vectors `(Mᵀ)^j ε_k`, `0 ≤ j ≤ n + 1`, form a matrix with nonzero determinant.
Here `ε_k` is the coordinate vector at `k = Q.sampleEnd n`, which is `0` or `n`. -/
theorem cyclic_integer :
    (powerTable (Q.completeMat n t)ᵀ (Q.sampleEnd n).castSucc).det ≠ 0 := by
  obtain ⟨r, hr⟩ := Q.exists_listing n t
  exact cyclic_of_observed (Int.castRingHom ℂ) (v := fun i ↦ Q.stateVector n t (r i))
    hr.injective (fun i ↦ Q.state_eigen n t (hr.root i))
    (fun i ↦ (Q.stateVector_spec n t (hr.root i)).2)

/-- The integer polynomial `Q.levelPolynomial n t`, the characteristic polynomial of `N • C_T` on
the sector, is separable over `ℚ`. -/
theorem level_separable : ((Q.levelPolynomial n t).map (Int.castRingHom ℚ)).Separable := by
  obtain ⟨_, hr⟩ := Q.exists_listing n t
  rw [← Polynomial.separable_map (Rat.castHom ℂ), Polynomial.map_map]
  exact hr.separable

end LGT.SU3Vertex.LoopChart.LoopChain

end
