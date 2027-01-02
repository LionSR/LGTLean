/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellForm
import QICLean.Algebra.Kronecker.TensorMap

/-!
# Recovery in the presence of a reference system

Let the basis labels of a system be triples, `T ≃ A × B` and `B ≃ A × I`. The channel `encode e d`
maps a matrix `X` on `I` to `X ⊗ |Ω⟩⟨Ω|`, where `Ω` is the normalized maximally entangled vector
of the two copies of `A`; `discard e` is the partial trace over the first copy, and `recover e d`
discards the second copy and encodes again. On encoded matrices `recover e d ∘ discard e` is the
identity.

This file shows that the same holds when the system is entangled with a reference system `R` on
which all maps act as the identity (`idTensorMap`). There are two forms of the statement: for the
encoding of an arbitrary matrix on `R × I`, and for `|u⟩⟨v|`, where `u` and `v` are vectors of the
reference and the system such that, for each label `r` of the reference, the component `u (r, ·)`
is a product of an unnormalized maximally entangled pair of the two copies of `A` and a vector on
`I` (`Form e d`).

## Main results

* `ManyBody.BellCut.recover_reference`, `ManyBody.BellCut.recover_entangled`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

variable [Fintype I] [DecidableEq I] [Nonempty A] {R : Type*}

/-- For every matrix `X` on a reference and the register `I`, encoding the register, discarding
the first copy of `A` and applying the recovery map gives back the encoded matrix. -/
theorem recover_reference (X : 𝑴 (R × I)) :
    idTensorMap (recover e d) (idTensorMap (discard e) (idTensorMap (encode e d) X)) =
      idTensorMap (encode e d) X := by
  ext ⟨r, x⟩ ⟨s, y⟩
  exact congrArg (fun Z : 𝑴 T ↦ Z x y) (recover_encode e d (bipartiteBlock X r s))

/-- Let `u` and `v` be vectors of a reference and the system whose components at every label of
the reference are products of a maximally entangled pair of the two copies of `A` and a vector on
`I`. Then the recovery map restores `|u⟩⟨v|` after the loss of the first copy of `A`. -/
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
