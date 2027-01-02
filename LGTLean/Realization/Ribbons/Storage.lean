/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Summand
import LGTLean.Realization.Ribbons.Torus

/-!
# Storing the winding observables of one finite abelian group in another

Let `G` be a finite abelian group and `Double G = G × Ĝ` with the pairing
`((a, χ), (x, ψ)) ↦ χ(x) ψ(a)`. For integers `r, n, d ≥ 0` consider the matrices on `ℂ^(Double G)`
that commute with all operators

    e_x ↦ ⟨r a, x⟩ e_(x + n a),    d a = 0.

They specify the observables of a pair of winding directions on a torus, the first being `(r, -n)`
and `d` the absolute intersection number with the second. On finite groups integers act modulo the
exponent, so nonnegative representatives suffice. All triples are allowed, including those that do
not come from primitive directions.

`Stores G H` says that some isometry `V` from `ℂ^(Double H)` to `ℂ^(Double G)` has the property
that `M ↦ V* M V` maps the matrices with this commutation property for `G` to those for `H`, for
all `r, n, d`. The theorem is

    Stores G H  ↔  H is a direct summand of G,

equivalently, for every prime power `p^(k+1)`, the group `H` has at most as many cyclic factors of
this order as `G`. Necessity uses only `r = 1`, `d = p^(k+1)` and `n = 0` or `n = p^k`. For a
summand, `V` maps basis vectors to basis vectors.

The statement is algebraic, for one finite abelian group on each side. The identification with
strips on a lattice and stability under errors are not proved here.

## Main definitions

* `LGT.Ribbons.doubleMap`, `LGT.Ribbons.basisMap`, `LGT.Ribbons.Stores`.

## Main results

* `LGT.Ribbons.stores_iff_summand`, `LGT.Ribbons.stores_iff_mult_le`.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]
variable {H : Type*} [AddCommGroup H]

/-- For homomorphisms `i : H → G` and `r : G → H`, the homomorphism `(x, χ) ↦ (i x, χ ∘ r)` from
`H × Ĥ` to `G × Ĝ`. -/
def doubleMap (i : H →+ G) (r : G →+ H) : Double H →+ Double G where
  toFun x := (i x.1, x.2.compAddMonoidHom r)
  map_zero' := by
    refine Prod.ext (map_zero i) ?_
    rfl
  map_add' x y := by
    refine Prod.ext (map_add i _ _) ?_
    rfl

/-- If `r` is a left inverse of `i`, the map for `(r, i)` is a left inverse of the map for
`(i, r)`. -/
theorem doubleMap_leftInverse {i : H →+ G} {r : G →+ H} (h : Function.LeftInverse r i) :
    Function.LeftInverse (doubleMap r i) (doubleMap i r) := by
  intro x
  refine Prod.ext (h _) (AddChar.ext _ _ fun y => ?_)
  exact congrArg x.2 (h y)

/-- If `r` is a left inverse of `i`, the map for `(i, r)` preserves the pairing. -/
theorem doubleMap_pairing {i : H →+ G} {r : G →+ H} (h : Function.LeftInverse r i)
    (x y : Double H) : torus G (doubleMap i r x) (doubleMap i r y) = torus H x y := by
  change x.2 (r (i y.1)) * y.2 (r (i x.1)) = x.2 y.1 * y.2 x.1
  rw [h, h]

section Matrix

variable {α β : Type*} [DecidableEq α]

/-- The matrix mapping the basis vector `j` to the basis vector `f j`. -/
def basisMap (f : β → α) : Matrix α β ℂ :=
  Matrix.of fun i j => if i = f j then 1 else 0

variable [Fintype α]

/-- The entry of `B* M B` at `x, y`, for `B = basisMap f`, is `M (f x) (f y)`. -/
theorem basisMap_entry (f : β → α) (M : Matrix α α ℂ) (x y : β) :
    ((basisMap f)ᴴ * M * (basisMap f)) x y = M (f x) (f y) := by
  simp [basisMap, Matrix.mul_apply, mul_ite, ite_mul]

/-- For an injective map `f` of labels, `basisMap f` is an isometry. -/
theorem basisMap_isometry [DecidableEq β] {f : β → α} (h : Function.Injective f) :
    (basisMap f)ᴴ * (basisMap f) = 1 := by
  ext i j
  have he := basisMap_entry f 1 i j
  rw [Matrix.mul_one, Matrix.one_apply] at he
  rw [Matrix.one_apply]
  simpa only [h.eq_iff] using he

end Matrix

section

variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- If a homomorphism `f : H → G` carries the pairing `γ` to `β`, in the form
`β (f a) (f x) = γ a x`, then `basisMap f` respects all pairs `(n, d)`. -/
lemma respects_of_pairing (β : G → AddChar G ℂ) (γ : H → AddChar H ℂ)
    (f : H →+ G) (hf : ∀ a x, β (f a) (f x) = γ a x) (n d : ℕ) :
    Respects β γ n d (basisMap f) := by
  intro M hM
  rw [seen_iff_shift]
  intro a x y
  rw [basisMap_entry, basisMap_entry, map_add, map_add, map_nsmul, ← hf, ← hf]
  exact (seen_iff_shift.mp hM) ⟨f a.val, by rw [← map_nsmul, a.property, map_zero]⟩ (f x) (f y)

end

variable [Fintype G] [Fintype H] [DecidableEq (Double G)] [DecidableEq (Double H)]

/-- There is an isometry `V` from `ℂ^(Double H)` to `ℂ^(Double G)` such that, for all `r, n, d`,
the map `M ↦ V* M V` carries the matrices commuting with the winding operators of `(r, n, d)` for
`G` to those for `H`. -/
def Stores (G H : Type*) [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq (Double G)] [DecidableEq (Double H)] : Prop :=
  ∃ V : Matrix (Double G) (Double H) ℂ, Vᴴ * V = 1 ∧
    ∀ r n d : ℕ, Respects (fun a => r • torus G a) (fun a => r • torus H a) n d V

/-- If `H` is a direct summand of `G`, then `Stores G H`. -/
theorem Summand.stores (h : Summand H G) : Stores G H := by
  obtain ⟨i, r, hi⟩ := h
  refine ⟨basisMap (doubleMap i r), basisMap_isometry (doubleMap_leftInverse hi).injective, ?_⟩
  intro l n d
  apply respects_of_pairing
  intro a x
  rw [AddChar.nsmul_apply, AddChar.nsmul_apply, doubleMap_pairing hi]

/-- If `Stores G H`, then for every prime `p` and every `k` the group `H` has at most as many
cyclic factors of order `p^(k+1)` as `G`. -/
theorem Stores.mult_le (h : Stores G H) (A : Factors G) (B : Factors H)
    (p : ℕ) (hp : Nat.Prime p) (k : ℕ) : B.mult p k ≤ A.mult p k := by
  obtain ⟨V, hi, h⟩ := h
  have hn : V ≠ 0 := by
    rintro rfl
    simp at hi
  have h₁ (n d : ℕ) : Respects (torus G) (torus H) n d V := by
    simpa only [one_smul] using h 1 n d
  exact LGT.Ribbons.mult_le A B hp k hn (h₁ _ _) (h₁ _ _)

/-- **Storage is equivalent to being a direct summand.** For finite abelian groups, `Stores G H`
holds if and only if `H` is a direct summand of `G`. -/
theorem stores_iff_summand : Stores G H ↔ Summand H G := by
  refine ⟨fun h => ?_, Summand.stores⟩
  let A : Factors G := Classical.arbitrary _
  let B : Factors H := Classical.arbitrary _
  exact summand_of_mult_le A B (h.mult_le A B)

/-- For decompositions of `G` and `H` into cyclic groups of prime power order, `Stores G H` holds
if and only if `H` has at most as many factors of each order `p^(k+1)` as `G`. -/
theorem stores_iff_mult_le (A : Factors G) (B : Factors H) :
    Stores G H ↔ ∀ p, Nat.Prime p → ∀ k, B.mult p k ≤ A.mult p k :=
  ⟨fun h => h.mult_le A B, fun h => (summand_of_mult_le A B h).stores⟩

end LGT.Ribbons
