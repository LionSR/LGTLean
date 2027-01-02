/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Algebra.Kronecker.MaximallyEntangled

/-!
# A reversible readout and a fresh entangled pair

Split the system as `A × B`, lose `A`, then relabel `B` as `A × I`.
The decoder keeps only `I`. Recovery adjoins a maximally entangled
pair on two copies of `A` and undoes both relabellings.

The tensor product arguments belong in QICLean with the cut interface.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

/-- Erase the first subsystem. -/
def discard : 𝑴 T →ₗ[ℂ] 𝑴 B :=
  partialTraceRightLM ∘ₗ equivReindexMap (e.trans (Equiv.prodComm A B))

theorem discard_apply (X : 𝑴 T) (b b' : B) :
    discard e X b b' = ∑ a, X (e.symm (a, b)) (e.symm (a, b')) := rfl

/-- Logical labels first, followed by the two halves of the pair. -/
def labels : T ≃ I × 𝒇 × 𝒇 :=
  (e.trans (Equiv.prodCongr (Equiv.refl _) d)).trans
    ((Equiv.prodAssoc A A I).symm.trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Fintype.equivFin _) (Fintype.equivFin _)))))

theorem labels_apply (a b : A) (i : I) :
    labels e d (e.symm (a, d.symm (b, i))) = (i, Fintype.equivFin _ a, Fintype.equivFin _ b) := by
  simp [labels]

variable [Fintype I] [DecidableEq I]

/-- Encode by adjoining the normalized QICLean Bell projector. -/
def encode : 𝑴 I →ₗ[ℂ] 𝑴 T :=
  equivReindexMap (labels e d).symm ∘ₗ preparationMap (omegaProj (Fintype.card A))

/-- After erasure relabel the remaining system and discard one half of the pair. -/
def recover : 𝑴 B →ₗ[ℂ] 𝑴 T := encode e d ∘ₗ discard d

variable [Fintype T] [Fintype B]

omit [Fintype I] [DecidableEq I] in
theorem discard_channel : IsChannel (discard e) :=
  isChannel_comp (equivReindexMap_isChannel _) partialTraceRightLM_isChannel

variable [Nonempty A]

omit [Fintype B] in
theorem encode_channel : IsChannel (encode e d) :=
  isChannel_comp (preparationMap_isChannel _ (posSemidef_vecMulVec_self_star _)
    (trace_omegaProj Fintype.card_pos)) (equivReindexMap_isChannel _)

theorem recover_channel : IsChannel (recover e d) :=
  isChannel_comp (discard_channel _) (encode_channel e d)

end ManyBody.BellCut

end
