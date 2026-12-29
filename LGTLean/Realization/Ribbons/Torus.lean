/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Compression
import LGTLean.Realization.Ribbons.Elementary

/-!
# The two windings of a finite abelian gauge theory

The horizontal basis is indexed by a holonomy and a character of the
other holonomy. Their canonical pairing is perfect. Readouts on the
pairs with `n = p^k` and `d = p^(k+1)` therefore count two copies of
each cyclic factor of order `p^(k+1)`.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]

/-- Horizontal labels in a Fourier basis for the second holonomy. -/
abbrev Double (G : Type*) [AddCommGroup G] := G × AddChar G ℂ

/-- The symmetric pairing by evaluation between group and dual coordinates. -/
def torus (G : Type*) [AddCommGroup G] : Double G →+ AddChar (Double G) ℂ where
  toFun a := a.2.compAddMonoidHom (AddMonoidHom.fst _ _) +
    (AddChar.doubleDualEmb a.1).compAddMonoidHom (AddMonoidHom.snd _ _)
  map_zero' := by ext; simp
  map_add' a b := by
    ext x
    simp
    ring

@[simp] lemma torus_apply (a x : Double G) : torus G a x = a.2 x.1 * x.2 a.1 := rfl

section

variable [Finite G]

theorem torus_bijective : Function.Bijective (torus G) := by
  let _ := Fintype.ofFinite G
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq, injective_iff_map_eq_zero]
  refine ⟨?_, rfl⟩
  rintro ⟨x, χ⟩ h
  have he (y : G) (ψ : AddChar G ℂ) : χ y * ψ x = 1 :=
    (torus_apply (x, χ) (y, ψ)).symm.trans <| (congrArg (· (y, ψ)) h).trans <|
      AddChar.zero_apply _
  refine Prod.ext (AddChar.forall_apply_eq_zero.mp ?_) (AddChar.ext _ _ ?_)
  · intro ψ
    simpa using he 0 ψ
  · intro y
    simpa using he y 0

namespace Factors

variable (F : Factors G)

omit [Finite G] in
private lemma nonzero (i : F.ι) : NeZero (F.p i ^ (F.k i + 1)) :=
  ⟨pow_ne_zero _ (F.prime i).ne_zero⟩

attribute [local instance] nonzero

omit [Finite G] in
private def fourier : G →+ AddChar G ℂ where
  toFun a :=
    { toFun := fun x => ∏ i, AddChar.zmodAddEquiv (F.form a i) (F.form x i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro x y
        simp only [map_add, Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
  map_zero' := by
    ext x
    simp only [map_zero, Pi.zero_apply, AddChar.zero_apply, Finset.prod_const_one]
    rfl
  map_add' a b := by
    ext x
    simp only [map_add, Pi.add_apply, AddChar.add_apply, Finset.prod_mul_distrib]
    rfl

private lemma fourier_bijective : Function.Bijective F.fourier := by
  classical
  let _ := Fintype.ofFinite G
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq, injective_iff_map_eq_zero]
  refine ⟨?_, rfl⟩
  intro a ha
  apply F.form.injective
  rw [map_zero]
  funext i
  apply AddChar.zmodAddEquiv.injective
  rw [Pi.zero_apply, map_zero]
  ext y
  obtain ⟨x, hx⟩ := F.form.surjective (Pi.single i y)
  have he : (∏ j, AddChar.zmodAddEquiv (F.form a j) (F.form x j)) = 1 :=
    (congrArg (fun χ : AddChar G ℂ => χ x) ha).trans (AddChar.zero_apply x)
  rw [hx, Finset.prod_eq_single i, Pi.single_eq_same] at he
  · exact he
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, AddChar.map_zero_eq_one]
  · simp

end Factors

/-- The readout count for a torus isolates one elementary divisor. -/
theorem torus_count (F : Factors G) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    count (torus G) (p ^ k) (p ^ (k + 1)) = p ^ (2 * F.mult p k) := by
  refine (count_eq_order (AddEquiv.ofBijective (torus G) torus_bijective) _ _).trans ?_
  rw [order_prod, ← order_congr (AddEquiv.ofBijective F.fourier F.fourier_bijective),
    F.order_eq hp, two_mul, pow_add]

end

/-- Each primary multiplicity is an obstruction, even to a nonisometric,
nonzero compression preserving both indicated algebras. -/
theorem mult_le {H : Type*} [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq (Double G)] [DecidableEq (Double H)] (A : Factors G) (B : Factors H)
    {p : ℕ} (hp : Nat.Prime p) (k : ℕ) {V : Matrix (Double G) (Double H) ℂ} (hV : V ≠ 0)
    (h₀ : Respects (torus G) (torus H) 0 (p ^ (k + 1)) V)
    (h : Respects (torus G) (torus H) (p ^ k) (p ^ (k + 1)) V) :
    B.mult p k ≤ A.mult p k := by
  have he := count_le hV h₀ h
  rw [torus_count A hp, torus_count B hp, Nat.pow_le_pow_iff_right hp.one_lt] at he
  omega

end LGT.Ribbons
