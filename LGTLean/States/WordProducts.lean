/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.MPS.Tensor.Defs

/-!
# Words of matrices as ordered products

The evaluation of a word of matrices is the product of the list of its letters, and a coefficient
of a matrix product vector is the trace of such a product. Both statements belong next to
`Kraus.evalWord` in QICLean and `MPSTensor.mpv` in TNLean.

* `LGT.MPS.evalWord_eq_prod`, `LGT.MPS.mpv_eq_trace_prod`.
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
