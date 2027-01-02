/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellCorrection

/-!
# An amplitude criterion for reversible readout

The pair in the amplitude formula is left unnormalized, so the formula
is valid on a linear space without any square roots.

The tensor product arguments belong in QICLean with the cut interface.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

/-- The free label is `i`, while the other two labels are an unnormalized
maximally entangled pair. -/
def Form [DecidableEq A] (u : T → ℂ) (f : I → ℂ) : Prop :=
  ∀ a b i, u (e.symm (a, d.symm (b, i))) = if a = b then f i else 0

variable {e d} [DecidableEq A] {u v : T → ℂ} {f g : I → ℂ}

omit [Fintype A] in
theorem Form.unique (hu : Form e d u f) (hv : Form e d v f) : u = v := by
  funext x
  obtain ⟨⟨a, t⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨b, i⟩, rfl⟩ := d.symm.surjective t
  rw [hu, hv]

variable [Fintype I] [DecidableEq I] [Nonempty A]

theorem Form.transition (hu : Form e d u f) (hv : Form e d v g) :
    encode e d ((Fintype.card A : ℂ) • vecMulVec f (star g)) = vecMulVec u (star v) := by
  have h : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  ext x y
  obtain ⟨⟨a, t⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨b, i⟩, rfl⟩ := d.symm.surjective t
  obtain ⟨⟨c, t⟩, rfl⟩ := e.symm.surjective y
  obtain ⟨⟨k, j⟩, rfl⟩ := d.symm.surjective t
  rw [encode_apply, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ h,
    vecMulVec_apply, vecMulVec_apply, Pi.star_apply, Pi.star_apply, hu, hv]
  split_ifs <;> simp_all

theorem Form.recover_transition (hu : Form e d u f) (hv : Form e d v g) :
    recover e d (discard e (vecMulVec u (star v))) = vecMulVec u (star v) := by
  rw [← hu.transition hv, recover_encode]

variable [Fintype T]

omit [DecidableEq I] in
theorem Form.dot (hu : Form e d u f) (hv : Form e d v g) :
    u ⬝ᵥ star v = Fintype.card A * (f ⬝ᵥ star g) := by
  classical
  rw [← trace_vecMulVec, ← hu.transition hv, (encode_channel e d).tp, trace_smul,
    trace_vecMulVec, smul_eq_mul]

end ManyBody.BellCut

end
