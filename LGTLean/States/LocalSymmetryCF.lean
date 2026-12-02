/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.MPS.MPDO.Vertical.RepresentativeGroupedMarkedLemmaL

/-!
# A local symmetry of a matter MPS in canonical form acts trivially

Theorem 1 of Kull, Molnár, Zohar and Cirac for a tensor in canonical form: if the matrix
product vectors of a tensor `A = ⊕_{j,q} μ_{j,q} A_j`, given by a basis of normal tensors
`A_j` with nonzero weights, are invariant under an operator `Θ` acting on one site, for every
length, then `Θ` fixes every tensor of the basis: `Σ_{i'} Θ_{i i'} A_j^{i'} = A_j^i`, and hence
`A`. The proof is the source's: apply `lem:BAAAA_CFequ`, here
`MPSTensor.IsLeftCanonicalBNTPresentation.markedTensor_basis_eq_of_trace_agree` of TNLean, to
the tensor with `Θ` applied to the first site.

**Scope restriction (left-canonical basis):** the basis tensors are taken left-canonical, the
presentation of TNLean (`IsLeftCanonicalBNTPresentation`). Every canonical form becomes one
after a gauge transformation of each block, and the conclusion is covariant under such gauge
transformations; that reduction is not formalized. See
`docs/paper-gaps/kmzc17_local_symmetry_normal.tex`.

Source: arXiv:1708.00362v2, `thm:TrivTensorTrans` (line 757, proof at lines 1643–1645),
through `lem:BAAAA_CFequ` (line 1367); the remark at line 1648 notes that `Θ` may be any
operator.

## Main results

* `LGT.MPS.basis_twisted_eq_of_site_invariant`.
-/

namespace LGT

namespace MPS

open MPTensor MPSTensor

variable {d : ℕ} {P : MPSTensor.SectorDecomposition (Fin d)}

/-- **A local symmetry of a matter MPS in canonical form acts trivially on its tensors.** If the
matrix product vectors of `P.toTensor` are invariant under `Θ` acting on the first site, for
every length, then `Σ_{i'} Θ_{i i'} A_k^{i'} = A_k^i` for every normal tensor `A_k` of the
basis. Source: arXiv:1708.00362v2, `thm:TrivTensorTrans`, line 757. -/
theorem basis_twisted_eq_of_site_invariant
    (hCF : MPSTensor.IsLeftCanonicalBNTPresentation P) (Θ : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ (L : ℕ) (σ : Fin (L + 1) → Fin d),
      ∑ j, Θ (σ 0) j * mpv P.toTensor (Function.update σ 0 j) = mpv P.toTensor σ)
    (k : Fin P.basisCount) (i : Fin d) :
    ∑ j, Θ i j • P.basis k j = P.basis k i := by
  have key := hCF.markedTensor_basis_eq_of_trace_agree
    (fun k i ↦ ∑ j, Θ i j • P.basis k j) P.basis (fun L _ s w ↦ ?_) k
  · exact congrFun key i
  rw [SectorDecomposition.trace_markedTensor_mul_evalWord,
    SectorDecomposition.trace_markedTensor_mul_evalWord]
  have hw := h L (Fin.cons s w)
  simp only [SectorDecomposition.mpv_toTensor_eq_sum_coeff] at hw
  simp only [Fin.cons_zero, Fin.update_cons_zero, mpv_eq, coeff_eq, List.ofFn_succ,
    Fin.cons_succ] at hw
  simp only [Kraus.evalWord_cons] at hw
  rw [List.length_ofFn, ← hw]
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  ring

end MPS

end LGT
