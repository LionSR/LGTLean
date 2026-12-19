/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Kraus.Blocking
import TNLean.MPS.Tensor.Defs

/-!
# Matrix product states of matter with a local symmetry

A translation-invariant matrix product state of matter alone that is invariant under an
operator `Θ` acting on a single site has a tensor that `Θ` fixes: `Σ_j Θ_{ij} A^j = A^i`. The
symmetry acts trivially on the tensor, with no gauge transformation on the bonds. In
particular a local (gauge) symmetry of a state of matter alone is trivial on the support of the
tensor, which is why gauging a state needs a gauge field.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Theorem `thm:TrivTensorTrans`
(line 757, proof at lines 1643–1645), through Lemma `lem:BAAAA_CFequ` (line 1367).

**Scope restriction (normal tensors):** the source states the theorem for a tensor in canonical
form, a direct sum of normal tensors with weights. This file proves it for a tensor that
becomes injective after blocking `N` sites, with invariance required on the chain of `N + 1`
sites only; the canonical form is in `LGTLean/States/LocalSymmetryCF.lean`. See
`docs/paper-gaps/kmzc17_local_symmetry_normal.tex`.

## Main results

* `LGT.MPS.twisted_eq_of_site_invariant` — a block-injective tensor invariant under a
  single-site operator is fixed by it.
-/

open Matrix

namespace LGT

namespace MPS

open MPTensor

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

end MPS

end LGT
