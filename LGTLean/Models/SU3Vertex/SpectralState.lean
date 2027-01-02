/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.UniversalEndpoint
import LGTLean.Net.Krylov.NormalizedKernel

/-!
# The eigenvectors of the seventh Casimir operator computed from its eigenvalues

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

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). The first rows of
`(z - M) v = 0` determine `v` from its first `m = min (n + 2) 4` entries. The last `m` rows and
the condition `v_k = 1` form a linear system with an `(m + 1) × m` matrix `S(z)`
(`Q.system n t z`). Results:

* `S(z)ᴴ S(z)` is invertible for every complex `z`.
* If `z` is a root, the least squares solution gives a vector `ψ(z)` (`Q.stateVector n t z`) with
  `M ψ = z ψ` and `ψ_k = 1`, the only one. The corresponding vector `Ψ(z)`
  (`Q.spectralState s n t z`) is nonzero and spans the eigenspace of `C_T` for `z / N` in the
  sector.

The eigenvalue zero is included, and the simplicity of the eigenvalue is a conclusion, not a
hypothesis. Nothing is claimed about the condition number of `S(z)`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.system`, `LGT.SU3Vertex.LoopChart.LoopChain.stateVector`,
  `LGT.SU3Vertex.LoopChart.LoopChain.spectralState`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.system_unit` — the normal matrix is invertible.
* `LGT.SU3Vertex.LoopChart.LoopChain.spectralState_spec` — the eigenspace is spanned by `Ψ(z)`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band
open scoped ComplexOrder

/-- The matrix `S(z)` with `m = min (n + 2) 4` columns and `m + 1` rows: the last `m` equations of
`(z - M) v = 0` as functions of the first `m` entries of `v`, and the coordinate `v_k`. -/
def system (z : ℂ) :=
  augmented (splitLength (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1) (Q.probe n)

/-- The matrix `S(z)ᴴ S(z)` is invertible for every complex number `z`. -/
theorem system_unit (z : ℂ) : IsUnit ((Q.system n t z)ᴴ * Q.system n t z).det :=
  (Q.fullPencil_band n t z).normal_unit (splitLength _ 4) (Q.fullPencil_detect n t z)

/-- The vector `ψ(z)`, normalised by `ψ_k = 1`, obtained from the least squares solution of the
system `S(z)` and the recurrence. -/
def stateVector (z : ℂ) :=
  normalized (splitLength (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1) (Q.probe n)

variable {z : ℂ}

/-- For a root `z` the vector `ψ(z)` satisfies `(z - M) ψ = 0` and `ψ_k = 1`. -/
theorem stateVector_spec (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    Q.fullPencil n t z *ᵥ Q.stateVector n t z = 0 ∧
      Q.stateVector n t z (Q.sampleEnd n).castSucc = 1 :=
  (Q.fullPencil_band n t z).normalized_spec (splitLength _ 4) (Q.fullPencil_detect n t z)
    ((Q.fullPencil_singular n t z).mp h)

/-- Every solution of `(z - M) v = 0` is `v_k` times `ψ(z)`. -/
theorem stateVector_unique (v : Fin (n + 2) → ℂ) (hv : Q.fullPencil n t z *ᵥ v = 0) :
    v (Q.sampleEnd n).castSucc • Q.stateVector n t z = v :=
  (Q.fullPencil_band n t z).normalize (splitLength _ 4) (Q.fullPencil_detect n t z) hv

/-- The vector `Ψ(z)` of the sector with the integer coordinates `ψ(z)`. -/
def spectralState (z : ℂ) :=
  Q.assemble s n t (Q.restore (n + 1) (Q.stateVector n t z))

/-- **Every root gives an eigenspace.** If `z` is a root of `Q.localDet`, then `Ψ(z) ≠ 0` and
`Ψ(z)` spans the eigenspace of the seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), for
the eigenvalue `z / N` in the sector. The root `z = 0` is included. -/
theorem spectralState_spec (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    Q.spectralState s n t z ≠ 0 ∧
      sector (Q.weight (n + 1) t s) ⊓
        Module.End.eigenspace seventhCasimir (z / Q.totalScale n t) =
      Submodule.span ℂ {Q.spectralState s n t z} := by
  obtain ⟨he, hh⟩ := Q.stateVector_spec n t h
  have hn : Q.spectralState s n t z ≠ 0 := by
    intro hz
    have ha := Q.assemble_injective s n t (hz.trans (map_zero _).symm)
    rw [← Q.encode_restore (n + 1) (Q.stateVector n t z), ha, map_zero] at hh
    exact zero_ne_one hh
  refine ⟨hn, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Q.assemble_mem _ _ _ _, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [spectralState, assemble_eigen_iff, ← fullPencil_encode, encode_restore]
    exact he
  · rw [finrank_span_singleton hn]
    exact finrank_sector_inf_seventh_eigenspace_le_one _ _

end LGT.SU3Vertex.LoopChart.LoopChain

end
