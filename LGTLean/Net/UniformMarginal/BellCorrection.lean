/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellChannel

/-!
# Exact recovery and decoupling identities in matrix coordinates

The identities hold on arbitrary matrices on the logical registers.
In particular they retain the coherences between distinct codewords.

The tensor product arguments belong in QICLean with the cut interface.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

variable [Fintype I] [DecidableEq I] [DecidableEq A] [Nonempty A]

theorem encode_apply (X : 𝑴 I) (a b c g : A) (i j : I) :
    encode e d X (e.symm (a, d.symm (b, i))) (e.symm (c, d.symm (g, j))) =
      if a = b ∧ c = g then X i j / Fintype.card A else 0 := by
  change preparationMap (omegaProj _) X (labels e d (e.symm (a, d.symm (b, i))))
    (labels e d (e.symm (c, d.symm (g, j)))) = _
  rw [labels_apply, labels_apply]
  change X i j * omegaProj _ (_, _) (_, _) = _
  rw [omegaProj_apply, omegaVec_apply, omegaVec_apply]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases h : a = b
  · by_cases k : c = g
    · rw [ite_eq_left h, ite_eq_left k, ite_eq_left ⟨h, k⟩, MaximallyEntangled.omegaCoeff_eq_inv
        Fintype.card_pos, one_div, div_eq_mul_inv]
    simp [k]
  simp [h]

/-- On erasing the first register, the decoded second register is
maximally mixed and independent of the logical matrix. -/
theorem discard_encode_apply (X : 𝑴 I) (b c : A) (i j : I) :
    discard e (encode e d X) (d.symm (b, i)) (d.symm (c, j)) =
      if b = c then X i j / Fintype.card A else 0 := by
  rw [discard_apply, sum_eq_single b]
  · simp only [encode_apply, true_and, eq_self]
  · intro a _ h
    simp [encode_apply, h]
  simp

omit [DecidableEq A] in
theorem extract_encode (X : 𝑴 I) : discard d (discard e (encode e d X)) = X := by
  classical
  ext i j
  rw [discard_apply]
  have h : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  simp only [discard_encode_apply, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ h

omit [DecidableEq A] in
theorem recover_encode (X : 𝑴 I) :
    recover e d (discard e (encode e d X)) = encode e d X := by
  rw [recover, LinearMap.comp_apply, extract_encode]

end ManyBody.BellCut

end
