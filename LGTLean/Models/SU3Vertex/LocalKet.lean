/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GaugeVectors
import LGTLean.Models.SU3Vertex.SeventhSpectrum
import LGTLean.Models.SU3Vertex.CasimirGap
import LGTLean.Net.Krylov.NormalizedKernel

/-!
# Eigenvectors of the seventh Casimir operator from a linear system of order four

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

Let `g_j = ∏ 1 ≤ i ≤ j, V(Q.x + i)`, with `V` the product of the three entries of a triple, and
let `G` be the diagonal matrix of the `g_j`. The matrices `G A G⁻¹` and `G B G⁻¹` have integer
entries. Let `M' = G A B G⁻¹` (`Q.unitProduct n t`). For a complex number `r` the matrix `r - M'`
is `Q.pencil n t r`.

This matrix has at most four nonzero diagonals on each side and the entries `-1` on the outermost
upper one. Hence the first rows of `(r - M') x = 0` determine `x` from its first `min (n + 1) 4`
entries, and the remaining equations are a linear system of order at most four, with determinant
`Q.localDet n t (Int.castRingHom ℂ) r / r` up to sign.

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). This coordinate is nonzero
on every eigenvector for a positive eigenvalue (`LoopChain.sample_zero`).

Main result: let `r > 0` be a real number with `Q.localDet n t (Int.castRingHom ℂ) r = 0`. Solving
the small system together with the normalisation `x_k = 1` by least squares gives a vector
`x = Q.boundaryVector n t r`, and the corresponding vector of the sector is nonzero and spans the
eigenspace of `C_T` for the eigenvalue `r / N`. The operator is that of arXiv:2407.19181v2, Eq.
(67). No inner products of kets are needed. The eigenvalue zero is treated in
`SpectralState.lean`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.boundaryVector`, `LGT.SU3Vertex.LoopChart.LoopChain.localKet`
  — the coordinates and the eigenvector.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.localKet_spec` — the eigenspace is spanned by `localKet`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band
open scoped ComplexOrder

/-- For real `r > 0`, a solution of `(r - M') v = 0` with `v_k = 0` at `k = Q.sampleEnd n`
vanishes. -/
theorem pencil_zero {r : ℝ} (hr : 0 < r) (v : Fin (n + 1) → ℂ)
    (he : Q.pencil n t r *ᵥ v = 0) (hv : Q.observation n v = 0) : v = 0 := by
  rw [Q.pencil_restore] at he
  have h := Q.sample_zero n t (perronFor _) hr (v := Q.restore n v)
    (by rwa [Q.map_product]) (by rw [restore, show v (Q.sampleEnd n) = 0 from hv, zero_div])
  rw [← Q.encode_restore n v, h, map_zero]

/-- The vector `x` with `x_k = 1` computed for `(r - M') x = 0` by the recurrence and a linear
system of order at most four, in the coordinates in which the matrix `M'` is integral. -/
def boundaryVector (r : ℝ) : Fin (n + 1) → ℂ :=
  normalized (splitLength (n + 1) 4) (Q.pencil n t r) (fun _ _ ↦ -1) (Q.observation n)

/-- If `r > 0` is a root of the determinant `Q.localDet`, then `(r - M') x = 0` and `x_k = 1` for
`x = Q.boundaryVector n t r`. -/
theorem boundaryVector_spec {r : ℝ} (hr : 0 < r)
    (hr' : Q.localDet n t (Int.castRingHom ℂ) r = 0) :
    Q.pencil n t r *ᵥ Q.boundaryVector n t r = 0 ∧
      Q.boundaryVector n t r (Q.sampleEnd n) = 1 :=
  (Q.pencil_band n t r).normalized_spec (splitLength _ 4) (Q.pencil_zero n t hr)
    ((Q.pencil_singular n t (Complex.ofReal_ne_zero.mpr hr.ne')).mp hr')

/-- The vector of the sector with `n + 2` kets given by the coordinates `Q.boundaryVector n t r`. -/
def localKet (r : ℝ) := Q.lift s n t (Q.restore n (Q.boundaryVector n t r))

/-- Let `r > 0` be a root of the determinant `Q.localDet`. Then `Q.localKet s n t r` is not zero
and spans the eigenspace of the seventh Casimir operator for the eigenvalue `r / N` in the sector,
where `N = Q.totalScale n t`. -/
theorem localKet_spec {r : ℝ} (hr : 0 < r)
    (hr' : Q.localDet n t (Int.castRingHom ℂ) r = 0) :
    Q.localKet s n t r ≠ 0 ∧
      sector (Q.weight (n + 1) t s) ⊓
        Module.End.eigenspace seventhCasimir ((r / Q.totalScale n t : ℝ) : ℂ) =
      Submodule.span ℂ {Q.localKet s n t r} := by
  obtain ⟨he, hh⟩ := Q.boundaryVector_spec n t hr hr'
  have hn : Q.localKet s n t r ≠ 0 := by
    intro hz
    have ha := Q.lift_injective s n t (hz.trans (map_zero _).symm)
    rw [← Q.encode_restore n (Q.boundaryVector n t r), ha, map_zero] at hh
    exact zero_ne_one hh
  refine ⟨hn, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Q.lift_mem _ _ _ _, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [localKet, Q.scaled_eigen_iff, mul_div_cancel₀ _ (Q.totalScale_pos n t).ne', Q.map_product]
    exact (Q.pencil_restore n t _ _).mp he
  · rw [finrank_span_singleton hn]
    exact finrank_sector_inf_seventh_eigenspace_le_one _ _

end LGT.SU3Vertex.LoopChart.LoopChain

end
