/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellReference

/-!
# Recovery of matrices whose columns contain a maximally entangled pair

Let the basis labels of a system be triples, `T ≃ A × B` and `B ≃ A × I`. Let `ℱ` be the subspace
of the vectors `∑ a, |a, a⟩ ⊗ f`, products of an unnormalized maximally entangled pair of the two
copies of `A` and a vector `f` on `I`; the proposition `∃ f, Form e d u f` says that `u` lies in
`ℱ`. The map `discard e` is the partial trace over the first copy of `A`, and the channel
`recover e d` discards the second copy and adjoins a new maximally entangled pair.

If the columns of a matrix `X` and the columns of `Xᴴ` lie in `ℱ`, then `X` is the encoding of the
matrix with entries `|A| * X (o, o, i) (o, o, j)`, for any `o ∈ A`, and hence
`recover e d (discard e X) = X`. For a Hermitian matrix on a reference and the system it is enough
that the columns lie in `ℱ` for every label of the reference. Positivity and normalization are not
needed.

## Main results

* `ManyBody.BellCut.recover_block`: recovery of a matrix on the system.
* `ManyBody.BellCut.recover_columns`: recovery of a Hermitian matrix with a reference system.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.BellCut

variable {T A B I : Type*} (e : T ≃ A × B) (d : B ≃ A × I) [Fintype A]

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒇" => Fin (Fintype.card A)

variable [DecidableEq A]

omit [Fintype A] in
/-- If `u` is a product of a maximally entangled pair of the two copies of `A` and a vector on
`I`, then its entry at `(a, b, i)` is zero for `a ≠ b`, and for `a = b` it is the entry at
`(o, o, i)`, for every `o ∈ A`. -/
theorem entry {u : T → ℂ} (h : ∃ f, Form e d u f) (o a b : A) (i : I) :
    u (e.symm (a, d.symm (b, i))) =
      if a = b then u (e.symm (o, d.symm (o, i))) else 0 := by
  obtain ⟨f, hf⟩ := h
  rw [hf, hf, ite_eq_left rfl]

variable [Nonempty A] [Fintype I] [DecidableEq I]

/-- If all columns of `X` and all columns of `Xᴴ` are products of a maximally entangled pair of
the two copies of `A` and a vector on `I`, then the recovery map restores `X` after the loss of
the first copy. -/
theorem recover_block (X : 𝑴 T)
    (hc : ∀ y, ∃ f, Form e d (fun x ↦ X x y) f)
    (hr : ∀ x, ∃ f, Form e d (fun y ↦ star (X x y)) f) :
    recover e d (discard e X) = X := by
  let o := Classical.arbitrary A
  let s := fun i ↦ e.symm (o, d.symm (o, i))
  let Y : 𝑴 I := fun i j ↦ (Fintype.card A : ℂ) * X (s i) (s j)
  have hY : X = encode e d Y := by
    ext x y
    obtain ⟨⟨a, t⟩, rfl⟩ := e.symm.surjective x
    obtain ⟨⟨b, i⟩, rfl⟩ := d.symm.surjective t
    obtain ⟨⟨c, t⟩, rfl⟩ := e.symm.surjective y
    obtain ⟨⟨k, j⟩, rfl⟩ := d.symm.surjective t
    have h := congrArg star (entry _ _ (hr (s i)) o c k j)
    simp only [star_star, apply_ite star, star_zero] at h
    rw [encode_apply, entry _ _ (hc _) o a b i]
    change (if a = b then X (s i) _ else 0) = _
    have hn : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    rw [h, show Y i j = (Fintype.card A : ℂ) * X (s i) (s j) from rfl, mul_div_cancel_left₀ _ hn]
    split_ifs <;> simp_all [s]
  rw [hY, recover_encode]

/-- Let `X` be a Hermitian matrix on a reference and the system, whose columns, for every label of
the reference, are products of a maximally entangled pair of the two copies of `A` and a vector on
`I`. Then the recovery map, acting on the system only, restores `X` after the loss of the first
copy. -/
theorem recover_columns {R : Type*} (X : 𝑴 (R × T)) (hh : X.IsHermitian)
    (hc : ∀ r y, ∃ f, Form e d (fun x ↦ X (r, x) y) f) :
    idTensorMap (recover e d) (idTensorMap (discard e) X) = X := by
  ext ⟨r, x⟩ ⟨s, y⟩
  apply congrArg (fun Z : 𝑴 T ↦ Z x y) (recover_block e d (bipartiteBlock X r s)
    (fun t ↦ hc r (s, t)) ?_)
  intro t
  change ∃ f, Form e d (fun z ↦ star (X (r, t) (s, z))) f
  simp_rw [hh.apply]
  exact hc s (r, t)

end ManyBody.BellCut

end
