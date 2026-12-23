/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.NormalComponents
import QICLean.Kraus.Blocking

/-!
# Matrix product states of matter with a local symmetry

Theorem 1 of Kull, Molnár, Zohar and Cirac: a translation-invariant matrix product state of matter
alone that is invariant under an operator `Θ` acting on a single site has a tensor that `Θ` fixes,
`Σ_j Θ_{ij} A^j = A^i`. The symmetry acts trivially on the tensor, with no gauge transformation on
the bonds: a local (gauge) symmetry of a state of matter alone is trivial on the support of the
tensor, which is why gauging a state needs a gauge field.

The theorem is proved for a tensor in canonical form as in the source,
`A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}` in a basis of normal tensors `A_j` in any
gauge (`def:BNT`, `eq:BNTexpansion`), by the separation of the basis tensors
(`LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq`), and for a single tensor that becomes
injective after blocking `N` sites, where invariance on the chain of `N + 1` sites suffices. The
weights are nonzero and there is a basis tensor, the library's conventions. See
`docs/paper-gaps/kmzc17_local_symmetry_normal.tex`.

Source: arXiv:1708.00362v2, Theorem `thm:TrivTensorTrans` (line 757, proof at lines 1643–1645),
through Lemma `lem:BAAAA_CFequ` (line 1367), `def:BNT` (line 424) and `eq:BNTexpansion`
(line 433); the remark at line 1648 notes that `Θ` may be any operator.

## Main results

* `LGT.MPS.twisted_eq_of_site_invariant` — a block-injective tensor invariant under a
  single-site operator is fixed by it.
* `LGT.MPS.IsBNTExpansion.basis_twisted_eq_of_site_invariant`,
  `LGT.MPS.IsBNTExpansion.copySum_twisted_eq_of_site_invariant` — Theorem `thm:TrivTensorTrans`
  for a tensor in canonical form: `Θ` fixes every basis tensor and the tensor.
-/

open Matrix

namespace LGT

namespace MPS

open MPTensor MPSTensor

section Normal

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- **A local symmetry of a matrix product state of matter acts trivially on its tensor.** Let
`A` be a tensor whose words of length `N` span all matrices, and let `Θ` be an operator on the
physical space. If `Θ`, acting on one site of the chain of `N + 1` sites, fixes the matrix
product vector of `A`, then `Σ_j Θ_{ij} A^j = A^i` for every `i`.
Source: arXiv:1708.00362v2, `thm:TrivTensorTrans`, line 757; the remark at line 1648 notes that
`Θ` may be any single operator. -/
theorem twisted_eq_of_site_invariant (A : MPTensor α β) {N : ℕ}
    (hA : Kraus.IsNBlkInjective A N) (Θ : Matrix α α ℂ)
    (h : ∀ σ : Fin (N + 1) → α,
      ∑ j, Θ (σ 0) j * mpv A (Function.update σ 0 j) = mpv A σ) (i : α) :
    ∑ j, Θ i j • A j = A i := by
  have hinj : Kraus.IsInjective (Kraus.block A N) := hA
  rw [← sub_eq_zero]
  refine hinj.eq_zero_of_forall_trace_mul_eq_zero fun w ↦ ?_
  have hw := h (Fin.cons i w)
  simp only [mpv_eq, coeff_eq, Fin.update_cons_zero, List.ofFn_succ, Fin.cons_zero,
    Fin.cons_succ, Kraus.evalWord] at hw
  rw [Kraus.block_apply, sub_mul, Finset.sum_mul, Matrix.trace_sub, Matrix.trace_sum,
    sub_eq_zero, ← hw]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end Normal

namespace IsBNTExpansion

variable {α : Type*} [Fintype α] {P : SectorDecomposition α}
  {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}

/-- **A local symmetry of a matter MPS in canonical form acts trivially on its basis tensors.**
If the matrix product vectors of a tensor in canonical form, written in a basis of normal tensors
`A_j`, are invariant under `Θ` acting on the first site, for every length, then
`Σ_{i'} Θ_{i i'} A_k^{i'} = A_k^i` for every basis tensor `A_k`. Source: arXiv:1708.00362v2,
`thm:TrivTensorTrans` (line 757) and `eq:BNTexpansion` (line 433). -/
theorem basis_twisted_eq_of_site_invariant (hE : IsBNTExpansion P A) (Θ : Matrix α α ℂ)
    (h : ∀ (L : ℕ) (σ : Fin (L + 1) → α),
      ∑ j, Θ (σ 0) j * mpv (copySum P A) (Function.update σ 0 j) = mpv (copySum P A) σ)
    (k : Fin P.basisCount) (i : α) :
    ∑ j, Θ i j • P.basis k j = P.basis k i := by
  have key := hE.basis_sum_smul_evalWord_eq (Θ i) (fun j ↦ [j]) (fun _ ↦ rfl) [i] rfl
    (fun n w ↦ by
      simpa only [mpv_eq, coeff_eq, Fin.cons_zero, Fin.update_cons_zero, List.ofFn_cons,
        List.cons_append, List.nil_append] using h n (Fin.cons i w)) k
  simpa only [Kraus.evalWord, Matrix.mul_one] using key

/-- **Theorem `thm:TrivTensorTrans` for a tensor in canonical form.** If the matrix product
vectors of `A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}`, written in a basis of normal
tensors `A_j`, are invariant under `Θ` acting on the first site, for every length, then `Θ`
fixes the tensor: `Σ_{i'} Θ_{i i'} A^{i'} = A^i`. Source: arXiv:1708.00362v2,
`thm:TrivTensorTrans` (line 757) and `eq:BNTexpansion` (line 433). -/
theorem copySum_twisted_eq_of_site_invariant (hE : IsBNTExpansion P A)
    (Θ : Matrix α α ℂ)
    (h : ∀ (L : ℕ) (σ : Fin (L + 1) → α),
      ∑ j, Θ (σ 0) j * mpv (copySum P A) (Function.update σ 0 j) = mpv (copySum P A) σ)
    (i : α) :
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
