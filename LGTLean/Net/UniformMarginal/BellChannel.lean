/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Algebra.Kronecker.MaximallyEntangled

/-!
# Encoding next to a maximally entangled pair, and recovery after a loss

Let a system with basis labels `T ≃ A × B` be given, and let the labels of the second part split
further, `B ≃ A × I`, so that the labels are triples `(a, b, i)` with `a, b ∈ A` and `i ∈ I`. Let
`Ω = |A| ^ (-1/2) ∑ a, |a, a⟩` be the normalized maximally entangled vector of two copies of `A`.

* `encode e d X` is the matrix `X ⊗ |Ω⟩⟨Ω|`, for a matrix `X` on `I`.
* `discard e` is the partial trace over the first part `A`, with values in the matrices on `B`.
* `recover e d` takes a matrix on `B`, discards the second copy of `A`, and encodes the remaining
  matrix on `I` again.

All three are channels, for `A` nonempty in the cases of `encode` and `recover`. This file contains
the definitions and this property; that `recover e d` undoes the loss of the first copy of `A` on
all encoded matrices is proved in `LGTLean.Net.UniformMarginal.BellCorrection`.

## Main definitions

* `ManyBody.BellCut.discard`, `ManyBody.BellCut.encode`, `ManyBody.BellCut.recover`.
* `ManyBody.BellCut.labels`: the identification of `T` with triples, with `A` enumerated.

## Main results

* `ManyBody.BellCut.discard_channel`, `ManyBody.BellCut.encode_channel`,
  `ManyBody.BellCut.recover_channel`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

/-- The partial trace over the first subsystem `A` of a system with labels `T ≃ A × B`. -/
def discard : 𝑴 T →ₗ[ℂ] 𝑴 B :=
  partialTraceRightLM ∘ₗ equivReindexMap (e.trans (Equiv.prodComm A B))

/-- The entry of the partial trace at `b`, `b'` is the sum of `X (a, b) (a, b')` over `a ∈ A`. -/
theorem discard_apply (X : 𝑴 T) (b b' : B) :
    discard e X b b' = ∑ a, X (e.symm (a, b)) (e.symm (a, b')) := rfl

/-- The identification of the labels `T ≃ A × B ≃ A × (A × I)` with triples of a label in `I` and
two elements of an enumeration of `A`. -/
def labels : T ≃ I × 𝒇 × 𝒇 :=
  (e.trans (Equiv.prodCongr (Equiv.refl _) d)).trans
    ((Equiv.prodAssoc A A I).symm.trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Fintype.equivFin _) (Fintype.equivFin _)))))

/-- The label `(a, (b, i))` corresponds to the triple `(i, a, b)`, with `a` and `b` replaced by
their numbers in the enumeration of `A`. -/
theorem labels_apply (a b : A) (i : I) :
    labels e d (e.symm (a, d.symm (b, i))) = (i, Fintype.equivFin _ a, Fintype.equivFin _ b) := by
  simp [labels]

variable [Fintype I] [DecidableEq I]

/-- The map `X ↦ X ⊗ |Ω⟩⟨Ω|` from matrices on `I` to matrices on `T`, where `Ω` is the normalized
maximally entangled vector of the two copies of `A`. -/
def encode : 𝑴 I →ₗ[ℂ] 𝑴 T :=
  equivReindexMap (labels e d).symm ∘ₗ preparationMap (omegaProj (Fintype.card A))

/-- The recovery map from matrices on `B ≃ A × I` to matrices on `T`: discard the remaining copy
of `A`, then adjoin a new maximally entangled pair to the matrix on `I`. -/
def recover : 𝑴 B →ₗ[ℂ] 𝑴 T := encode e d ∘ₗ discard d

variable [Fintype T] [Fintype B]

omit [Fintype I] [DecidableEq I] in
/-- The partial trace over `A` is completely positive and trace preserving. -/
theorem discard_channel : IsChannel (discard e) :=
  isChannel_comp (equivReindexMap_isChannel _) partialTraceRightLM_isChannel

variable [Nonempty A]

omit [Fintype B] in
/-- If `A` is nonempty, the encoding `X ↦ X ⊗ |Ω⟩⟨Ω|` is completely positive and trace preserving.
-/
theorem encode_channel : IsChannel (encode e d) :=
  isChannel_comp (preparationMap_isChannel _ (posSemidef_vecMulVec_self_star _)
    (trace_omegaProj Fintype.card_pos)) (equivReindexMap_isChannel _)

/-- If `A` is nonempty, the recovery map is completely positive and trace preserving. -/
theorem recover_channel : IsChannel (recover e d) :=
  isChannel_comp (discard_channel _) (encode_channel e d)

end ManyBody.BellCut

end
