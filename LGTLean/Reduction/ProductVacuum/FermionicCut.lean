/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CutExcitationNorm
import LGTLean.Reduction.ProductVacuum.LocalOperators

/-!
# The exchange factor of fermions across a cut

Let the odd sites of a set `A` come before all others in the order of the sites. For configurations
`x`, `y` without a common excited site the exchange factor of fermions is

`σ(x, y) = σ_A(x_A, y_A) σ_B(x_B, y_B) (-1)^{p(x_B) p(y_A)}`, `B = Aᶜ`,

since the odd states of `x` outside `A` are exchanged with those of `y` in `A`. If `x` has even
parity, `p(x_B) = p(x_A)`, and `σ_A(x_A, y_A) (-1)^{p(x_A) p(y_A)}` is the exchange factor for the
**opposite** order of `A`. So `σ` factorizes along the cut on the central configurations
(`LGT.ProductVacuum.factorsAlong_fermionic`), and the trace norm across the cut has the properties
on which the perturbation theory of a product vacuum rests.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, DecidableEq (X e)]
  {o : Config X} {p : ∀ e, X e → ZMod 2} {r : E → E → Prop} [DecidableRel r]

omit [∀ e, DecidableEq (X e)] in
/-- The exponents for an order and for the opposite one add up to the product of the parities. -/
theorem exchangeExponent_add_flip (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r) {x y : Config X}
    (hxy : Apart o x y) : exchangeExponent p r x y + exchangeExponent p (fun e e' ↦ r e' e) x y =
      parity p x * parity p y := by
  rw [exchangeExponent, exchangeExponent, parity, parity, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he : e = e'
  · subst he
    have h0 : p e (x e) * p e (y e) = 0 := by
      rcases hxy e with h | h <;> simp [h, hp]
    simp [h0]
  · exact hr.ite_add_ite he _ _

/-- A central configuration has even parity, or all configurations without a common excited site
have even states only. -/
theorem parity_eq_zero_or_of_isCentral (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r)
    {x : Config X} (hx : (ExchangeFactor.fermionic p r hp).IsCentral x) :
    parity p x = 0 ∨ ∀ y, Apart o x y → ∀ e, p e (y e) = 0 := by
  by_cases h : parity p x = 0
  · exact .inl h
  refine .inr fun y hxy e ↦ ?_
  have hx1 : parity p x = 1 := by
    generalize parity p x = a at h
    revert a
    decide
  set z : Config X := Function.update o e (y e) with hz
  have hxz : Apart o x z := fun e' ↦ by
    by_cases he : e' = e
    · subst he
      rw [hz, Function.update_self]
      exact hxy e'
    · exact .inr (by rw [hz, Function.update_of_ne he])
  have h1 : exchangeExponent p r x z = exchangeExponent p r z x := paritySign_injective (hx z hxz)
  have h2 : exchangeExponent p r z x = exchangeExponent p (fun e e' ↦ r e' e) x z := by
    rw [exchangeExponent, exchangeExponent, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ by rw [mul_comm]
  have h3 := exchangeExponent_add_flip hp hr hxz
  rw [← h2, h1, CharTwo.add_self_eq_zero, hx1, one_mul, parity, Finset.sum_eq_single e] at h3
  · rw [h3, hz, Function.update_self]
  · intro e' _ he
    rw [hz, Function.update_of_ne he, hp]
  · simp

variable (p r) in
/-- **The order of the odd sites has `A` first.** -/
def IsFirst (A : Finset E) : Prop :=
  ∀ e ∈ A, ∀ e' ∉ A, ∀ a a', p e a = 1 → p e' a' = 1 → r e e' ∧ ¬r e' e

variable {A : Finset E}

/-- **The exchange factor of fermions factorizes along the cut** if the odd sites of `A` come
first. On `A` the factor is that of the opposite order. -/
theorem factorsAlong_fermionic (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r)
    (hA : IsFirst p r A) : (ExchangeFactor.fermionic p r hp).FactorsAlong A
      (.fermionic (fun e : {e // e ∈ A} ↦ p e) (fun e e' ↦ r e' e) fun e ↦ hp e)
      (.fermionic (fun e : {e // e ∉ A} ↦ p e) (fun e e' ↦ r e e') fun e ↦ hp e) := by
  intro x hx y hxy
  change paritySign _ = paritySign _ * paritySign _
  rw [← paritySign_add]
  congr 1
  -- the four parts of the exponent
  have hsplit : ∀ f : E → ZMod 2,
      ∑ e, f e = ∑ e : {e // e ∈ A}, f e + ∑ e : {e // e ∉ A}, f e := fun f ↦ by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ A) f]
    congr!
  have hcross : ∀ (e : {e // e ∈ A}) (e' : {e // e ∉ A}) (a : X e) (a' : X e'),
      (if r e' e then p e a * p e' a' else 0) = 0 ∧
        (if r e e' then p e' a' * p e a else 0) = p e' a' * p e a := fun e e' a a' ↦ by
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (p e a) with h | h
    · simp [h]
    rcases h2 (p e' a') with h' | h'
    · simp [h']
    obtain ⟨h3, h4⟩ := hA e e.property e' e'.property a a' h h'
    simp [h3, h4]
  have h1 : exchangeExponent p r x y =
      exchangeExponent (fun e : {e // e ∈ A} ↦ p e) (fun e e' ↦ r e e') (fun e ↦ x e)
        (fun e ↦ y e) +
      parity (fun e : {e // e ∉ A} ↦ p e) (fun e ↦ x e) *
        parity (fun e : {e // e ∈ A} ↦ p e) (fun e ↦ y e) +
      exchangeExponent (fun e : {e // e ∉ A} ↦ p e) (fun e e' ↦ r e e') (fun e ↦ x e)
        (fun e ↦ y e) := by
    rw [exchangeExponent, hsplit]
    simp only [hsplit fun e' ↦ if r e' _ then _ else _, Finset.sum_add_distrib]
    simp only [(hcross _ _ _ _).1, (hcross _ _ _ _).2, Finset.sum_const_zero, add_zero]
    rw [parity, parity, Finset.sum_mul_sum, add_assoc]
    rfl
  have hrA : IsOddOrder (fun e : {e // e ∈ A} ↦ p e) (fun e e' : {e // e ∈ A} ↦ r e e') :=
    fun e e' a a' hne h h' ↦ hr e e' a a' (fun h ↦ hne (Subtype.ext h)) h h'
  have h2 := exchangeExponent_add_flip (o := fun e : {e // e ∈ A} ↦ o e) (fun e ↦ hp e) hrA
    (hxy.restrict (· ∈ A))
  have h3 : parity (fun e : {e // e ∉ A} ↦ p e) (fun e ↦ x e) *
      parity (fun e : {e // e ∈ A} ↦ p e) (fun e ↦ y e) =
        parity (fun e : {e // e ∈ A} ↦ p e) (fun e ↦ x e) *
          parity (fun e : {e // e ∈ A} ↦ p e) (fun e ↦ y e) := by
    rcases parity_eq_zero_or_of_isCentral hp hr hx with h4 | h4
    · rw [parity, hsplit] at h4
      congr 1
      exact (CharTwo.add_eq_zero.1 h4).symm
    · have h5 : parity (fun e : {e // e ∈ A} ↦ p e) (fun e ↦ y e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ h4 y hxy e
      rw [h5, mul_zero, mul_zero]
  rw [h1, h3, ← h2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The exchange factor of fermions between some of the states of every site factorizes along the
same cuts. -/
theorem exists_factorsAlong_restrict_fermionic (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r)
    (hA : IsFirst p r A) (s : ∀ e, Finset (X e)) {o' : Config fun e ↦ s e}
    (ho : incl s o' = o) : ∃ σA σB,
      ((ExchangeFactor.fermionic p r hp).restrict s ho).FactorsAlong A σA σB := by
  have hp' : ∀ e, p e (o' e) = 0 := fun e ↦ by
    rw [← hp e, ← ho]
    rfl
  exact ⟨_, _, factorsAlong_fermionic (X := fun e ↦ s e) (p := fun e a ↦ p e a) hp'
    (fun e e' a a' ↦ hr e e' a a') fun e he e' he' a a' ↦ hA e he e' he' a a'⟩

end ProductVacuum

end LGT

end
