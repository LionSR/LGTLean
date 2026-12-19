/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BNTExpansion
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

`LGT.MPS.basis_twisted_eq_of_site_invariant` takes the presentation of TNLean
(`IsLeftCanonicalBNTPresentation`, left-canonical basis tensors and no gauges `V_{j,q}`). The
theorems in the namespace `LGT.MPS.IsBNTExpansion` take a tensor in canonical form as in the
source, `A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}` in a basis of normal tensors
`A_j` in any gauge (`def:BNT`, `eq:BNTexpansion`), and reduce it to that presentation
(`LGT.MPS.IsBNTExpansion.exists_presentation_mpv_eq`): the basis tensors are gauged to
left-canonical form, the gauges `⊕_j ⊕_q V_{j,q}` conjugate the tensor into the presentation,
and the conclusion is covariant under both. The weights are nonzero and there is a basis
tensor, the library's conventions. See `docs/paper-gaps/kmzc17_local_symmetry_normal.tex`.

Source: arXiv:1708.00362v2, `thm:TrivTensorTrans` (line 757, proof at lines 1643–1645),
through `lem:BAAAA_CFequ` (line 1367), `def:BNT` (line 424) and `eq:BNTexpansion`
(line 433); the remark at line 1648 notes that `Θ` may be any operator.

## Main results

* `LGT.MPS.basis_twisted_eq_of_site_invariant` — for TNLean's presentation.
* `LGT.MPS.IsBNTExpansion.basis_twisted_eq_of_site_invariant`,
  `LGT.MPS.IsBNTExpansion.copySum_twisted_eq_of_site_invariant` — Theorem `thm:TrivTensorTrans`
  for a tensor in canonical form: `Θ` fixes every basis tensor and the tensor.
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

namespace IsBNTExpansion

variable {A : (p : Σ j, Fin (P.copies j)) → MPTensor (Fin d) (Fin (P.basisDim p.1))}

/-- **A local symmetry of a matter MPS in canonical form acts trivially on its basis tensors.**
If the matrix product vectors of a tensor in canonical form,
`A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}` in a basis of normal tensors `A_j`, are
invariant under `Θ` acting on the first site, for every length, then
`Σ_{i'} Θ_{i i'} A_k^{i'} = A_k^i` for every basis tensor `A_k`. Source: arXiv:1708.00362v2,
`thm:TrivTensorTrans` (line 757) and `eq:BNTexpansion` (line 433). -/
theorem basis_twisted_eq_of_site_invariant (hE : IsBNTExpansion P A)
    (Θ : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ (L : ℕ) (σ : Fin (L + 1) → Fin d),
      ∑ j, Θ (σ 0) j * mpv (copySum P A) (Function.update σ 0 j) = mpv (copySum P A) σ)
    (k : Fin P.basisCount) (i : Fin d) :
    ∑ j, Θ i j • P.basis k j = P.basis k i := by
  obtain ⟨B', ζ, hζ, hG, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at h
  have hB' := _root_.LGT.MPS.basis_twisted_eq_of_site_invariant
    (P := mulWeights (withBasis P B') ζ hζ) hP Θ h k i
  obtain ⟨G, hGk⟩ := hG k
  change ∑ j, Θ i j • B' k j = B' k i at hB'
  simp only [hGk] at hB'
  exact (sum_smul_gauge_eq_gauge_iff G _ _ _).1 hB'

/-- **Theorem `thm:TrivTensorTrans` for a tensor in canonical form.** If the matrix product
vectors of `A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}`, written in a basis of normal
tensors `A_j`, are invariant under `Θ` acting on the first site, for every length, then `Θ`
fixes the tensor: `Σ_{i'} Θ_{i i'} A^{i'} = A^i`. Source: arXiv:1708.00362v2,
`thm:TrivTensorTrans` (line 757) and `eq:BNTexpansion` (line 433). -/
theorem copySum_twisted_eq_of_site_invariant (hE : IsBNTExpansion P A)
    (Θ : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ (L : ℕ) (σ : Fin (L + 1) → Fin d),
      ∑ j, Θ (σ 0) j * mpv (copySum P A) (Function.update σ 0 j) = mpv (copySum P A) σ)
    (i : Fin d) :
    ∑ j, Θ i j • copySum P A j = copySum P A i := by
  obtain ⟨V, ζ, -, hA⟩ := hE.exists_gauge_phase
  have hcopy : ∀ p i, ∑ j, Θ i j • A p j = A p i * 1 := fun p i ↦ by
    simp only [hA]
    rw [sum_smul_phase_conj_eq_mul Θ _ 1 (V p) (ζ p)
      (fun i ↦ by rw [Matrix.mul_one]; exact hE.basis_twisted_eq_of_site_invariant Θ h p.1 i) i]
    simp
  rw [sum_smul_copySum_eq_mul_copyDiagonal Θ (fun _ ↦ 1) hcopy i, copyDiagonal_one,
    Matrix.mul_one]

end IsBNTExpansion

end MPS

end LGT
