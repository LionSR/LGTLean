/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Commuting involutions and the signs of their pairs

Let `P_e` be pairwise commuting elements of an algebra with `P_e² = 1`, for example Pauli operators
`Z_e` on different sites. For a set `s` of indices let `P(s)` be the product of the `P_e`, `e ∈ s`.
Then `P(s) P(t) = P(s ∆ t)`.

The **controlled sign** of two of them is `CZ(e, e') = (1 + P_e + P_{e'} - P_e P_{e'}) / 2`, which
is `-1` where both are `-1` and `1` otherwise. For a set `s` of unordered pairs, the product
`W(s)` of the controlled signs is an involution. It is the sign `(-1)^{q(p)}` of the quadratic form
`q(p) = Σ_{{e, e'} ∈ s} p_e p_{e'}` of the bits `P_e = (-1)^{p_e}`.

## Main results

* `ManyBody.involutionProd_mul`: `P(s) P(t) = P(s ∆ t)`.
* `ManyBody.pairSign_mul_self`: `W(s)² = 1`.
* `ManyBody.pairSign_mul_of_anticommute`: if `X` anticommutes with `P_e` and commutes with the
  others, `W(s) X = X P(s_e) W(s)`, with `s_e` the partners of `e` in `s`.

* `ManyBody.pairSign_apply_of_eigen`: on a common eigenvector `v` of operators `P_e` with
  `P_e v = s_e v`, `W(s)` is the number `ManyBody.pairSignValue`, which is `±1` if all `s_e` are.

These facts mention no gauge theory. They belong in QICLean and are stated here while their
interface is unsettled.
-/

namespace ManyBody

variable {𝕜 E A : Type*} [CommRing 𝕜] [Invertible (2 : 𝕜)] [Ring A] [Algebra 𝕜 A]
  {P : E → A} (hc : ∀ e e', Commute (P e) (P e'))

/-- The product of the pairwise commuting elements `P_e` over a finite set. -/
def involutionProd (s : Finset E) : A :=
  s.noncommProd P fun _ _ _ _ _ ↦ hc _ _

omit [Invertible (2 : 𝕜)] in
theorem involutionProd_empty : involutionProd hc ∅ = 1 :=
  Finset.noncommProd_empty _ _

theorem involutionProd_singleton (e : E) : involutionProd hc {e} = P e :=
  Finset.noncommProd_singleton _ _

theorem involutionProd_insert [DecidableEq E] {s : Finset E} {e : E} (h : e ∉ s) :
    involutionProd hc (insert e s) = P e * involutionProd hc s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ h

/-- What commutes with the factors commutes with the product. -/
theorem commute_involutionProd {s : Finset E} {X : A} (h : ∀ e ∈ s, Commute X (P e)) :
    Commute X (involutionProd hc s) :=
  Finset.noncommProd_commute _ _ _ _ h

theorem commute_involutionProd_involutionProd (s t : Finset E) :
    Commute (involutionProd hc s) (involutionProd hc t) :=
  commute_involutionProd hc fun _ _ ↦ (commute_involutionProd hc fun _ _ ↦ hc _ _).symm

variable (h2 : ∀ e, P e * P e = 1)

include h2

/-- Multiplication with a factor adds it to the set or removes it. -/
theorem mul_involutionProd [DecidableEq E] (e : E) (s : Finset E) :
    P e * involutionProd hc s = involutionProd hc (symmDiff {e} s) := by
  by_cases h : e ∈ s
  · have h3 : symmDiff {e} s = s.erase e := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = e
      · subst hx; simp [h]
      · simp [hx]
    conv_lhs => rw [← Finset.insert_erase h]
    rw [involutionProd_insert hc (Finset.notMem_erase e s), ← mul_assoc, h2, one_mul, h3]
  · have h3 : symmDiff {e} s = insert e s := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = e
      · subst hx; simp [h]
      · simp [hx]
    rw [h3, involutionProd_insert hc h]

/-- **`P(s) P(t) = P(s ∆ t)`.** -/
theorem involutionProd_mul [DecidableEq E] (s t : Finset E) :
    involutionProd hc s * involutionProd hc t = involutionProd hc (symmDiff s t) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [involutionProd_empty, one_mul]
    congr 1
    exact (bot_symmDiff t).symm
  | insert e s he ih =>
    have h3 : insert e s = symmDiff {e} s := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [involutionProd_insert hc he, mul_assoc, ih, mul_involutionProd hc h2, h3, symmDiff_assoc]

theorem involutionProd_mul_self (s : Finset E) :
    involutionProd hc s * involutionProd hc s = 1 := by
  classical
  rw [involutionProd_mul hc h2, symmDiff_self]
  exact involutionProd_empty hc

omit h2 in
/-- An element that anticommutes with `P_e` and commutes with the others passes `P(s)` up to a
sign. -/
theorem involutionProd_mul_of_anticommute [DecidableEq E] {e : E} {X : A}
    (hX : P e * X = -(X * P e)) (hX' : ∀ e' ≠ e, Commute X (P e')) (s : Finset E) :
    involutionProd hc s * X = if e ∈ s then -(X * involutionProd hc s)
      else X * involutionProd hc s := by
  split_ifs with h
  · have h3 : Commute X (involutionProd hc (s.erase e)) :=
      commute_involutionProd hc fun e' he' ↦ hX' e' (Finset.ne_of_mem_erase he')
    rw [← Finset.insert_erase h, involutionProd_insert hc (Finset.notMem_erase e s), mul_assoc,
      ← h3.eq, ← mul_assoc, hX, neg_mul, mul_assoc]
  · exact (commute_involutionProd hc fun e' he' ↦ hX' e' fun h' ↦ h (h' ▸ he')).eq.symm

/-! ### The controlled sign -/

omit h2

variable (𝕜 P) in
/-- **The controlled sign** `(1 + P_e + P_{e'} - P_e P_{e'}) / 2` of two commuting involutions. -/
def controlledSign (e e' : E) : A :=
  (⅟2 : 𝕜) • (1 + P e + P e' - P e * P e')

include hc in
theorem controlledSign_comm (e e' : E) : controlledSign 𝕜 P e e' = controlledSign 𝕜 P e' e := by
  rw [controlledSign, controlledSign, (hc e e').eq, add_right_comm]

/-- What commutes with the two involutions commutes with their controlled sign. -/
theorem commute_controlledSign {e e' : E} {X : A} (h : Commute X (P e)) (h' : Commute X (P e')) :
    Commute X (controlledSign 𝕜 P e e') :=
  ((((Commute.one_right X).add_right h).add_right h').sub_right (h.mul_right h')).smul_right _

include hc in
theorem commute_controlledSign_controlledSign (a b a' b' : E) :
    Commute (controlledSign 𝕜 P a b) (controlledSign 𝕜 P a' b') :=
  commute_controlledSign (commute_controlledSign (hc _ _) (hc _ _)).symm
    (commute_controlledSign (hc _ _) (hc _ _)).symm

private theorem half_smul_two (X : A) : (⅟2 : 𝕜) • (2 * X) = X := by
  have h3 : (2 : A) * X = (2 : 𝕜) • X := by rw [two_mul, two_smul]
  rw [h3, smul_smul, invOf_mul_self, one_smul]

include hc h2 in
theorem controlledSign_mul_self (e e' : E) :
    controlledSign 𝕜 P e e' * controlledSign 𝕜 P e e' = 1 := by
  have h3 : (1 + P e + P e' - P e * P e') * (1 + P e + P e' - P e * P e') = 2 * (2 * 1) := by
    have e1 : P e' * P e = P e * P e' := (hc e' e).eq
    have e2 : P e' * (P e * P e') = P e := by rw [← mul_assoc, e1, mul_assoc, h2, mul_one]
    have e3 : P e * (P e * P e') = P e' := by rw [← mul_assoc, h2, one_mul]
    have e4 : P e * P e' * P e = P e' := by rw [mul_assoc, e1, e3]
    have e5 : P e * P e' * P e' = P e := by rw [mul_assoc, h2, mul_one]
    have e6 : P e * P e' * (P e * P e') = 1 := by rw [← mul_assoc, e4, h2]
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, h2, e1, e2, e3, e4, e5, e6]
    noncomm_ring
    norm_num
  rw [controlledSign, smul_mul_smul_comm, h3, ← smul_smul, half_smul_two, half_smul_two]

/-- **An element that anticommutes with `P_e` and commutes with `P_{e'}`** gets the factor `P_{e'}`
from the controlled sign. -/
theorem controlledSign_mul_of_anticommute {e e' : E} {X : A} (hc : Commute (P e) (P e'))
    (h2 : P e' * P e' = 1) (hX : P e * X = -(X * P e)) (hX' : Commute X (P e')) :
    controlledSign 𝕜 P e e' * X = X * P e' * controlledSign 𝕜 P e e' := by
  rw [controlledSign, smul_mul_assoc, mul_smul_comm]
  congr 1
  have e1 : P e * P e' * X = -(X * (P e * P e')) := by
    rw [mul_assoc, ← hX'.eq, ← mul_assoc, hX, neg_mul, mul_assoc]
  have e2 : X * P e' * (P e * P e') = X * P e := by
    rw [hc.eq, mul_assoc, ← mul_assoc (P e'), h2, one_mul]
  have e3 : X * P e' * P e = X * (P e * P e') := by rw [mul_assoc, hc.eq]
  have e4 : X * P e' * P e' = X := by rw [mul_assoc, h2, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, hX, e1, e2, e3, e4, ← hX'.eq]
  abel

/-! ### The signs of a set of pairs -/

variable (𝕜)

/-- The controlled sign of an unordered pair. -/
def pairSignFactor (p : Sym2 E) : A :=
  p.lift ⟨controlledSign 𝕜 P, fun e e' ↦ controlledSign_comm hc e e'⟩

@[simp]
theorem pairSignFactor_mk (e e' : E) : pairSignFactor 𝕜 hc s(e, e') = controlledSign 𝕜 P e e' :=
  rfl

theorem commute_pairSignFactor {X : A} {p : Sym2 E} (h : ∀ e ∈ p, Commute X (P e)) :
    Commute X (pairSignFactor 𝕜 hc p) := by
  induction p with
  | _ e e' =>
    exact commute_controlledSign (h e (Sym2.mem_mk_left e e')) (h e' (Sym2.mem_mk_right e e'))

theorem commute_pairSignFactor_pairSignFactor (p q : Sym2 E) :
    Commute (pairSignFactor 𝕜 hc p) (pairSignFactor 𝕜 hc q) :=
  commute_pairSignFactor 𝕜 hc fun _ _ ↦ (commute_pairSignFactor 𝕜 hc fun _ _ ↦ hc _ _).symm

/-- **The sign of a set of pairs**: the product of the controlled signs. -/
def pairSign (s : Finset (Sym2 E)) : A :=
  s.noncommProd (pairSignFactor 𝕜 hc) fun _ _ _ _ _ ↦
    commute_pairSignFactor_pairSignFactor 𝕜 hc _ _

theorem pairSign_empty : pairSign 𝕜 hc ∅ = 1 :=
  Finset.noncommProd_empty _ _

theorem pairSign_insert [DecidableEq E] {s : Finset (Sym2 E)} {p : Sym2 E} (h : p ∉ s) :
    pairSign 𝕜 hc (insert p s) = pairSignFactor 𝕜 hc p * pairSign 𝕜 hc s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ h

theorem pairSign_union [DecidableEq E] {s t : Finset (Sym2 E)} (h : Disjoint s t) :
    pairSign 𝕜 hc (s ∪ t) = pairSign 𝕜 hc s * pairSign 𝕜 hc t :=
  Finset.noncommProd_union_of_disjoint h _ _

/-- What commutes with the involutions of the pairs commutes with their sign. -/
theorem commute_pairSign {s : Finset (Sym2 E)} {X : A} (h : ∀ p ∈ s, ∀ e ∈ p, Commute X (P e)) :
    Commute X (pairSign 𝕜 hc s) :=
  Finset.noncommProd_commute _ _ _ _ fun p hp ↦ commute_pairSignFactor 𝕜 hc (h p hp)

theorem commute_pairSign_involutionProd (s : Finset (Sym2 E)) (t : Finset E) :
    Commute (pairSign 𝕜 hc s) (involutionProd hc t) :=
  commute_involutionProd hc fun _ _ ↦ (commute_pairSign 𝕜 hc fun _ _ _ _ ↦ hc _ _).symm

include h2 in
/-- **`W(s)² = 1`.** -/
theorem pairSign_mul_self (s : Finset (Sym2 E)) : pairSign 𝕜 hc s * pairSign 𝕜 hc s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pairSign_empty, one_mul]
  | insert p s hp ih =>
    have h3 : Commute (pairSign 𝕜 hc s) (pairSignFactor 𝕜 hc p) :=
      commute_pairSignFactor 𝕜 hc fun _ _ ↦ (commute_pairSign 𝕜 hc fun _ _ _ _ ↦ hc _ _).symm
    have h4 : pairSignFactor 𝕜 hc p * pairSignFactor 𝕜 hc p = 1 := by
      induction p with
      | _ e e' => exact controlledSign_mul_self hc h2 e e'
    rw [pairSign_insert 𝕜 hc hp, mul_assoc, ← mul_assoc (pairSign 𝕜 hc s), h3.eq, mul_assoc, ih,
      mul_one, h4]

include h2 in
/-- **The signs dress an element that anticommutes with one of the involutions**: if `X`
anticommutes with `P_e` and commutes with the others, `W(s) X = X P(t) W(s)`, with `t` the partners
of `e` in the set `s` of pairs. -/
theorem pairSign_mul_of_anticommute {e : E} {X : A}
    (hX : P e * X = -(X * P e)) (hX' : ∀ e' ≠ e, Commute X (P e')) (s : Finset (Sym2 E))
    (hs : s(e, e) ∉ s) (t : Finset E) (ht : ∀ e', e' ∈ t ↔ s(e, e') ∈ s) :
    pairSign 𝕜 hc s * X = X * involutionProd hc t * pairSign 𝕜 hc s := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have h3 : t = ∅ := Finset.eq_empty_of_forall_notMem fun e' he' ↦ by simp [ht] at he'
    rw [h3, pairSign_empty, involutionProd_empty, one_mul, mul_one, mul_one]
  | insert p s hp ih =>
    have hs' : s(e, e) ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
    have hpe : s(e, e) ≠ p := fun h ↦ hs (h ▸ Finset.mem_insert_self _ _)
    rw [pairSign_insert 𝕜 hc hp, mul_assoc]
    by_cases h : e ∈ p
    · obtain ⟨e', rfl⟩ := Sym2.mem_iff_exists.1 h
      have hne : e' ≠ e := fun h' ↦ hpe (by rw [h'])
      have he' : e' ∈ t := (ht e').2 (Finset.mem_insert_self _ _)
      rw [ih hs' (t.erase e') fun x ↦ ?_]
      · have h4 : Commute (controlledSign 𝕜 P e e') (involutionProd hc (t.erase e')) :=
          commute_involutionProd hc fun _ _ ↦ (commute_controlledSign (hc _ _) (hc _ _)).symm
        conv_rhs => rw [← Finset.insert_erase he']
        rw [involutionProd_insert hc (Finset.notMem_erase e' t), pairSignFactor_mk, ← mul_assoc,
          ← mul_assoc, controlledSign_mul_of_anticommute (hc e e') (h2 e') hX (hX' e' hne),
          mul_assoc _ _ (involutionProd hc _), h4.eq]
        simp only [mul_assoc]
      · rw [Finset.mem_erase, ht, Finset.mem_insert]
        constructor
        · rintro ⟨h5, h6 | h6⟩
          · exact absurd (Sym2.congr_right.1 h6) h5
          · exact h6
        · exact fun h5 ↦ ⟨fun h6 ↦ hp (h6 ▸ h5), .inr h5⟩
    · have h3 : ∀ e' ∈ p, Commute X (P e') := fun e' he' ↦ hX' e' fun h' ↦ h (h' ▸ he')
      rw [ih hs' t fun x ↦ ?_]
      · have h4 : Commute (involutionProd hc t) (pairSignFactor 𝕜 hc p) :=
          commute_pairSignFactor 𝕜 hc fun _ _ ↦ (commute_involutionProd hc fun _ _ ↦ hc _ _).symm
        rw [← mul_assoc, ((commute_pairSignFactor 𝕜 hc h3).mul_left h4).eq.symm, mul_assoc]
      · rw [ht, Finset.mem_insert, or_iff_right]
        exact fun h5 ↦ h (h5 ▸ Sym2.mem_mk_left _ _)

/-! ### Common eigenvectors -/

section Eigen

variable {𝕜} {M : Type*} [AddCommGroup M] [Module 𝕜 M] {Q : E → Module.End 𝕜 M}
  (hQ : ∀ e e', Commute (Q e) (Q e'))

/-- The controlled sign of the numbers `s_e`, on an unordered pair. -/
def controlledValue (s : E → 𝕜) (p : Sym2 E) : 𝕜 :=
  p.lift ⟨fun e e' ↦ ⅟2 * (1 + s e + s e' - s e * s e'), fun e e' ↦ by ring⟩

@[simp]
theorem controlledValue_mk (s : E → 𝕜) (e e' : E) :
    controlledValue s s(e, e') = ⅟2 * (1 + s e + s e' - s e * s e') :=
  rfl

/-- The value on a pair depends on the numbers of its elements only. -/
theorem controlledValue_congr {s s' : E → 𝕜} {p : Sym2 E} (h : ∀ e ∈ p, s e = s' e) :
    controlledValue s p = controlledValue s' p := by
  induction p with
  | _ e e' =>
    rw [controlledValue_mk, controlledValue_mk, h e (Sym2.mem_mk_left e e'),
      h e' (Sym2.mem_mk_right e e')]

/-- The product of the controlled signs of the numbers `s_e` over a set of pairs. -/
def pairSignValue (S : Finset (Sym2 E)) (s : E → 𝕜) : 𝕜 :=
  ∏ p ∈ S, controlledValue s p

theorem controlledValue_mul_self {s : E → 𝕜} (hs : ∀ e, s e * s e = 1) (p : Sym2 E) :
    controlledValue s p * controlledValue s p = 1 := by
  induction p with
  | _ e e' =>
    rw [controlledValue_mk]
    have h2 : (⅟2 : 𝕜) * 2 = 1 := invOf_mul_self 2
    linear_combination (⅟2 * ⅟2 * (1 - s e' - s e' + s e' * s e')) * hs e +
      (⅟2 * ⅟2 * (2 - 2 * s e)) * hs e' + (⅟2 * 2 + 1) * h2

theorem pairSignValue_mul_self (S : Finset (Sym2 E)) {s : E → 𝕜} (hs : ∀ e, s e * s e = 1) :
    pairSignValue S s * pairSignValue S s = 1 := by
  rw [pairSignValue, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun p _ ↦ controlledValue_mul_self hs p

/-- The sign of a symmetric difference is the product of the signs. -/
theorem pairSignValue_mul [DecidableEq E] {s : E → 𝕜} (hs : ∀ e, s e * s e = 1)
    (S S' : Finset (Sym2 E)) :
    pairSignValue S s * pairSignValue S' s = pairSignValue (symmDiff S S') s := by
  have h1 : pairSignValue S s = pairSignValue (S \ S') s * pairSignValue (S ∩ S') s := by
    simp only [pairSignValue]
    rw [mul_comm, Finset.prod_inter_mul_prod_sdiff]
  have h2 : pairSignValue S' s = pairSignValue (S' \ S) s * pairSignValue (S ∩ S') s := by
    simp only [pairSignValue]
    rw [mul_comm, Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]
  have h3 : pairSignValue (symmDiff S S') s =
      pairSignValue (S \ S') s * pairSignValue (S' \ S) s :=
    Finset.prod_union disjoint_sdiff_sdiff
  rw [h1, h2, h3, mul_mul_mul_comm, pairSignValue_mul_self _ hs, mul_one]

/-- **The sign on a common eigenvector.** -/
theorem pairSign_apply_of_eigen (S : Finset (Sym2 E)) {s : E → 𝕜} {v : M}
    (h : ∀ e, Q e v = s e • v) : pairSign 𝕜 hQ S v = pairSignValue S s • v := by
  classical
  have h1 : ∀ p, pairSignFactor 𝕜 hQ p v = controlledValue s p • v := fun p ↦ by
    induction p with
    | _ e e' =>
      rw [pairSignFactor_mk, controlledValue_mk, controlledSign]
      have h2 : (Q e * Q e') v = (s e * s e') • v := by
        rw [mul_apply_eq_comp, h, map_smul, h, smul_smul, mul_comm]
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, h2,
        h, h, one_apply_eq_self]
      module
  induction S using Finset.induction_on with
  | empty => simp [pairSign_empty, pairSignValue]
  | insert p S hp ih =>
    rw [pairSign_insert 𝕜 hQ hp, mul_apply_eq_comp, ih, map_smul, h1, smul_smul,
      pairSignValue, pairSignValue, Finset.prod_insert hp, mul_comm]

end Eigen

end ManyBody
