/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Summand
import LGTLean.Realization.Ribbons.Torus

/-!
# Exact comparison by winding observations

Here the observable for a pair of primitive directions is specified by
its commutation test. The first direction is `(r,-n)`, and `d` is the
absolute intersection number with the second direction. The two integers
specifying a direction act by multiplication on finite groups, so
nonnegative representatives suffice. We permit every triple `r,n,d`,
even without a primitivity hypothesis. The same criterion results from
two tests `n = 0` and `n = p^k`, with `r = 1` and `d = p^(k+1)`,
for each elementary divisor of the input.

This is an algebraic comparison for one finite abelian gauge group
on each side. The identification with spatial strips on the lattice
and the stability under errors are outside the statement.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]
variable {H : Type*} [AddCommGroup H]

/-- On a summand, pull characters back along the retraction. -/
def doubleMap (i : H →+ G) (r : G →+ H) : Double H →+ Double G where
  toFun x := (i x.1, x.2.compAddMonoidHom r)
  map_zero' := by
    refine Prod.ext (map_zero i) ?_
    rfl
  map_add' x y := by
    refine Prod.ext (map_add i _ _) ?_
    rfl

theorem doubleMap_leftInverse {i : H →+ G} {r : G →+ H} (h : Function.LeftInverse r i) :
    Function.LeftInverse (doubleMap r i) (doubleMap i r) := by
  intro x
  refine Prod.ext (h _) (AddChar.ext _ _ fun y => ?_)
  exact congrArg x.2 (h y)

theorem doubleMap_pairing {i : H →+ G} {r : G →+ H} (h : Function.LeftInverse r i)
    (x y : Double H) : torus G (doubleMap i r x) (doubleMap i r y) = torus H x y := by
  change x.2 (r (i y.1)) * y.2 (r (i x.1)) = x.2 y.1 * y.2 x.1
  rw [h, h]

section Matrix

variable {α β : Type*} [DecidableEq α]

/-- The basis map associated to a map of labels. -/
def basisMap (f : β → α) : Matrix α β ℂ :=
  Matrix.of fun i j => if i = f j then 1 else 0

variable [Fintype α]

theorem basisMap_entry (f : β → α) (M : Matrix α α ℂ) (x y : β) :
    ((basisMap f)ᴴ * M * (basisMap f)) x y = M (f x) (f y) := by
  simp [basisMap, Matrix.mul_apply, mul_ite, ite_mul]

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

/-- Exact storage for one phase, with the two-direction commutation tests. -/
def Stores (G H : Type*) [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq (Double G)] [DecidableEq (Double H)] : Prop :=
  ∃ V : Matrix (Double G) (Double H) ℂ, Vᴴ * V = 1 ∧
    ∀ r n d : ℕ, Respects (fun a => r • torus G a) (fun a => r • torus H a) n d V

theorem Summand.stores (h : Summand H G) : Stores G H := by
  obtain ⟨i, r, hi⟩ := h
  refine ⟨basisMap (doubleMap i r), basisMap_isometry (doubleMap_leftInverse hi).injective, ?_⟩
  intro l n d
  apply respects_of_pairing
  intro a x
  rw [AddChar.nsmul_apply, AddChar.nsmul_apply, doubleMap_pairing hi]

theorem Stores.mult_le (h : Stores G H) (A : Factors G) (B : Factors H)
    (p : ℕ) (hp : Nat.Prime p) (k : ℕ) : B.mult p k ≤ A.mult p k := by
  obtain ⟨V, hi, h⟩ := h
  have hn : V ≠ 0 := by
    rintro rfl
    simp at hi
  have h₁ (n d : ℕ) : Respects (torus G) (torus H) n d V := by
    simpa only [one_smul] using h 1 n d
  exact LGT.Ribbons.mult_le A B hp k hn (h₁ _ _) (h₁ _ _)

/-- An isometry preserving all the observations exists precisely when
 the input group is a direct summand of the storage group. -/
theorem stores_iff_summand : Stores G H ↔ Summand H G := by
  refine ⟨fun h => ?_, Summand.stores⟩
  let A : Factors G := Classical.arbitrary _
  let B : Factors H := Classical.arbitrary _
  exact summand_of_mult_le A B (h.mult_le A B)

/-- A finite list of cyclic factors gives a purely numerical test. -/
theorem stores_iff_mult_le (A : Factors G) (B : Factors H) :
    Stores G H ↔ ∀ p, Nat.Prime p → ∀ k, B.mult p k ≤ A.mult p k :=
  ⟨fun h => h.mult_le A B, fun h => (summand_of_mult_le A B h).stores⟩

end LGT.Ribbons
