/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellForm
import QICLean.Algebra.Kronecker.TensorMap

/-!
# Stability of the decoder under an arbitrary reference

The first theorem applies to a mixed logical input. The second checks
preservation of coherences directly on a pair of physical wave functions
entangled with a reference system.

The tensor product arguments belong in QICLean with the cut interface.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

variable [Fintype I] [DecidableEq I] [Nonempty A] {R : Type*}

/-- The decoder corrects erasure on the whole encoded algebra,
including an arbitrary reference register. -/
theorem recover_reference (X : 𝑴 (R × I)) :
    idTensorMap (recover e d) (idTensorMap (discard e) (idTensorMap (encode e d) X)) =
      idTensorMap (encode e d) X := by
  ext ⟨r, x⟩ ⟨s, y⟩
  exact congrArg (fun Z : 𝑴 T ↦ Z x y) (recover_encode e d (bipartiteBlock X r s))

/-- The reference may be entangled with the logical labels. Each
conditional amplitude needs only satisfy the linear form condition. -/
theorem recover_entangled [DecidableEq A] {u v : R × T → ℂ}
    (hu : ∀ r, ∃ f, Form e d (fun x ↦ u (r, x)) f)
    (hv : ∀ r, ∃ f, Form e d (fun x ↦ v (r, x)) f) :
    idTensorMap (recover e d) (idTensorMap (discard e) (vecMulVec u (star v))) =
      vecMulVec u (star v) := by
  ext ⟨r, x⟩ ⟨s, y⟩
  obtain ⟨_, h⟩ := hu r
  obtain ⟨_, k⟩ := hv s
  exact congrArg (fun Z : 𝑴 T ↦ Z x y) (h.recover_transition k)

end ManyBody.BellCut

end
