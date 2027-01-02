/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellCorrection

/-!
# Vectors that are a product with a maximally entangled pair

Let the basis labels of a system be triples, `T ≃ A × B` and `B ≃ A × I`. For a vector `u` of the
system and a vector `f` on `I`, `Form e d u f` says that

    u (a, b, i) = f i if a = b, and 0 otherwise,

that is, `u = ∑ a, |a, a⟩ ⊗ f`, with an unnormalized maximally entangled pair of the two copies of
`A`. This condition is linear in `(u, f)`, and `f` determines `u`.

For two such vectors `u` and `v`, with `f` and `g`, the matrix `|u⟩⟨v|` is the encoding
`X ↦ X ⊗ |Ω⟩⟨Ω|` of `|A| • |f⟩⟨g|`, where `Ω` is the normalized maximally entangled vector. So the
channel `recover e d`, which discards the second copy of `A` and adjoins a new maximally entangled
pair, restores `|u⟩⟨v|` from its partial trace over the first copy of `A`, including the coherence
between different vectors. The inner products satisfy `⟪v, u⟫ = |A| ⟪g, f⟫`.

## Main definitions

* `ManyBody.BellCut.Form`: the product form.

## Main results

* `ManyBody.BellCut.Form.transition`: `|u⟩⟨v|` is an encoded matrix.
* `ManyBody.BellCut.Form.recover_transition`: recovery after the loss of one copy of `A`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

/-- The vector `u` is the product `∑ a, |a, a⟩ ⊗ f` of an unnormalized maximally entangled pair of
the two copies of `A` and the vector `f` on `I`. -/
def Form [DecidableEq A] (u : T → ℂ) (f : I → ℂ) : Prop :=
  ∀ a b i, u (e.symm (a, d.symm (b, i))) = if a = b then f i else 0

variable {e d} [DecidableEq A] {u v : T → ℂ} {f g : I → ℂ}

omit [Fintype A] in
/-- The vector `u` is determined by `f`. -/
theorem Form.unique (hu : Form e d u f) (hv : Form e d v f) : u = v := by
  funext x
  obtain ⟨⟨a, t⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨b, i⟩, rfl⟩ := d.symm.surjective t
  rw [hu, hv]

variable [Fintype I] [DecidableEq I] [Nonempty A]

/-- If `u = ∑ a, |a, a⟩ ⊗ f` and `v = ∑ a, |a, a⟩ ⊗ g`, then `|u⟩⟨v|` is the encoding of the
matrix `|A| • |f⟩⟨g|` on `I`. -/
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

/-- If `u` and `v` are products with a maximally entangled pair, then `|u⟩⟨v|` is recovered from
its partial trace over the first copy of `A`. -/
theorem Form.recover_transition (hu : Form e d u f) (hv : Form e d v g) :
    recover e d (discard e (vecMulVec u (star v))) = vecMulVec u (star v) := by
  rw [← hu.transition hv, recover_encode]

variable [Fintype T]

omit [DecidableEq I] in
/-- If `u = ∑ a, |a, a⟩ ⊗ f` and `v = ∑ a, |a, a⟩ ⊗ g`, then
`∑ x, u x * star (v x) = |A| * ∑ i, f i * star (g i)`. -/
theorem Form.dot (hu : Form e d u f) (hv : Form e d v g) :
    u ⬝ᵥ star v = Fintype.card A * (f ⬝ᵥ star g) := by
  classical
  rw [← trace_vecMulVec, ← hu.transition hv, (encode_channel e d).tp, trace_smul,
    trace_vecMulVec, smul_eq_mul]

end ManyBody.BellCut

end
