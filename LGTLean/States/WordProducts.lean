/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.MPS.Tensor.Defs

/-!
# Coefficients of matrix product vectors as traces of products

For a finite family of square matrices `A_p`, `p ∈ P`, TNLean defines the value of a word
`p_1 … p_k` recursively (`Kraus.evalWord`), and the matrix product vector of length `N` by its
coefficients (`MPTensor.mpv`). This file writes them with Mathlib's product of a list: the value
of a word is `A_{p_1} ⋯ A_{p_k}`, and the coefficient of `σ : {1, …, N} → P` is
`tr(A_{σ_1} ⋯ A_{σ_N})`.

## Main results

* `LGT.MPS.evalWord_eq_prod`, `LGT.MPS.mpv_eq_trace_prod`
-/

namespace LGT

namespace MPS

open MPTensor

variable {β : Type*} [Fintype β] [DecidableEq β] {P : Type*}

/-- A word of a family of matrices evaluates to the product of the list of its letters. -/
theorem evalWord_eq_prod (K : P → Matrix β β ℂ) (w : List P) :
    Kraus.evalWord K w = (w.map K).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Kraus.evalWord_cons, ih, List.map_cons, List.prod_cons]

/-- A coefficient of a matrix product vector is the trace of the ordered product of its letters. -/
theorem mpv_eq_trace_prod {N : ℕ} (A : P → Matrix β β ℂ) (σ : Fin N → P) :
    mpv A σ = (List.ofFn fun i ↦ A (σ i)).prod.trace := by
  rw [mpv_eq, coeff_eq, evalWord_eq_prod, List.map_ofFn]
  rfl

end MPS

end LGT
