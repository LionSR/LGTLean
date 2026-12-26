/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sign of a configuration of fluxes

Fermions on the vertices of a lattice, in an order of the vertices, hop with signs that depend on
the numbers of fermions on all the vertices before the ends of the link. In a `U(1)` gauge theory
Gauss' law makes these numbers divergences of the flux, up to static charges, so that the sign is
`(-1)` to the power

`Σ_{w < u} (div δ)_u (div x)_w`   (`LGT.Lattice.orderForm`),

where `x` is the flux and `δ` its change. This module writes this bilinear form as the change of a
quadratic form `q` (`LGT.Lattice.signForm`) plus a linear function of the fluxes near the links of
`δ` (`LGT.Lattice.signShift`):

`q(x + δ) ≡ q(x) + q(δ) + Σ_{w < u} (div δ)_u (div x)_w + λ_δ(x)   (mod 2)`

(`LGT.Lattice.even_signForm_add`). Hence the signs `(-1)^{q(x)}` of the basis states turn the signs
of the hops into local ones. The quadratic form is that of an order `r` of the links,
`q(x) = Σ_{r(e) < r(f)} x_e x_f Σ_{w < u} (div 1_e)_u (div 1_f)_w`, and
`λ_δ(x)` contains `x_f` only if `δ_f ≠ 0` or if `f` has a vertex in common with a link of `δ`
(`LGT.Lattice.signShift_congr`).

That a lattice gauge theory with fermions is equivalent to one without fermions and with local
interactions, where the signs depend on the electric fluxes near a link, is due to Zohar and Cirac,
arXiv:1805.05347. The quadratic form is the library's own way to this statement in the basis of
fluxes, on an arbitrary finite graph.

## Main definitions

* `LGT.Lattice.orderForm`, `LGT.Lattice.signForm`, `LGT.Lattice.signShift`.

## Main results

* `LGT.Lattice.orderForm_add_swap` — the bilinear form is antisymmetric up to a local one.
* `LGT.Lattice.even_signForm_add` — **the change of the sign of a configuration**.
* `LGT.Lattice.signShift_congr` — the correction is local.
-/

open Finset

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E) [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]

/-- The bilinear form `Σ_{w < u} (div x)_u (div y)_w` of two fluxes. -/
def orderForm (x y : E → ℤ) : ℤ :=
  ∑ u, ∑ w, if w < u then Λ.divergence x u * Λ.divergence y w else 0


/-- **The quadratic form of the signs**: `Σ_{r(e) < r(f)} x_e x_f ω(1_e, 1_f)`, `ω` the bilinear
form `LGT.Lattice.orderForm`, for an order `r` of the links. -/
def signForm (r : E → ℕ) (x : E → ℤ) : ℤ :=
  ∑ e, ∑ f, if r e < r f then
    x e * x f * Λ.orderForm (Pi.single e 1) (Pi.single f 1) else 0

/-- The coefficient of the flux of the link `f` in `LGT.Lattice.signShift`. -/
def signCoeff (r : E → ℕ) (δ : E → ℤ) (f : E) : ℤ :=
  -(δ f * Λ.orderForm (Pi.single f 1) (Pi.single f 1)) +
    ∑ e, if r f < r e then
      δ e * ∑ v, Λ.divergence (Pi.single e 1) v * Λ.divergence (Pi.single f 1) v else 0

/-- **The local part of the change of the quadratic form** under a change `δ` of the fluxes. -/
def signShift (r : E → ℕ) (δ x : E → ℤ) : ℤ := ∑ f, x f * Λ.signCoeff r δ f

variable {Λ}

omit [LinearOrder V] [Fintype V] in
/-- The divergence as a sum over the links. -/
theorem divergence_eq_sum_single [DecidableEq V] (x : E → ℤ) (v : V) :
    Λ.divergence x v = ∑ e, x e * Λ.divergence (Pi.single e 1) v := by
  conv_lhs => rw [show x = ∑ e, x e • (Pi.single e 1 : E → ℤ) by
    ext f
    simp [Finset.sum_apply, Pi.single_apply]]
  rw [divergence_sum]
  exact sum_congr rfl fun e _ ↦ by rw [divergence_zsmul, smul_eq_mul]

/-- The bilinear form as a sum over pairs of links. -/
theorem orderForm_eq_sum (x y : E → ℤ) :
    Λ.orderForm x y = ∑ e, ∑ f, x e * y f * Λ.orderForm (Pi.single e 1) (Pi.single f 1) := by
  have h1 : ∀ u w, (if w < u then Λ.divergence x u * Λ.divergence y w else 0) =
      ∑ e, ∑ f, x e * y f * (if w < u then
        Λ.divergence (Pi.single e 1) u * Λ.divergence (Pi.single f 1) w else 0) := fun u w ↦ by
    by_cases h : w < u
    · simp only [h, ite_true]
      rw [divergence_eq_sum_single x, divergence_eq_sum_single y, sum_mul_sum]
      exact sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ by ring
    · simp [h]
  simp only [orderForm, h1, mul_sum]
  calc _ = ∑ u, ∑ e, ∑ w, ∑ f, x e * y f * (if w < u then
        Λ.divergence (Pi.single e 1) u * Λ.divergence (Pi.single f 1) w else 0) :=
        sum_congr rfl fun u _ ↦ sum_comm
    _ = ∑ u, ∑ e, ∑ f, ∑ w, x e * y f * (if w < u then
        Λ.divergence (Pi.single e 1) u * Λ.divergence (Pi.single f 1) w else 0) :=
        sum_congr rfl fun u _ ↦ sum_congr rfl fun e _ ↦ sum_comm
    _ = ∑ e, ∑ u, ∑ f, ∑ w, x e * y f * (if w < u then
        Λ.divergence (Pi.single e 1) u * Λ.divergence (Pi.single f 1) w else 0) := sum_comm
    _ = _ := sum_congr rfl fun e _ ↦ sum_comm

omit [DecidableEq E] in
/-- **The bilinear form is antisymmetric up to a local one**, since the divergences add up to
zero. -/
theorem orderForm_add_swap (x y : E → ℤ) :
    Λ.orderForm x y + Λ.orderForm y x = -∑ v, Λ.divergence x v * Λ.divergence y v := by
  have h1 : (∑ u, ∑ w, Λ.divergence x u * Λ.divergence y w) = 0 := by
    rw [← sum_mul_sum, sum_divergence, zero_mul]
  have h2 : Λ.orderForm y x =
      ∑ u, ∑ w, if u < w then Λ.divergence x u * Λ.divergence y w else 0 := by
    rw [orderForm, sum_comm]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ by rw [mul_comm]
  have h3 : ∑ v, Λ.divergence x v * Λ.divergence y v =
      ∑ u, ∑ w, if u = w then Λ.divergence x u * Λ.divergence y w else 0 := by simp
  have h4 : Λ.orderForm x y + Λ.orderForm y x + ∑ v, Λ.divergence x v * Λ.divergence y v = 0 := by
    rw [← h1, h2, h3, orderForm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    rcases lt_trichotomy u w with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  linarith

/-- **The change of the sign of a configuration**:
`q(x + δ) ≡ q(x) + q(δ) + Σ_{w < u} (div δ)_u (div x)_w + λ_δ(x)` modulo two. -/
theorem even_signForm_add {r : E → ℕ} (hr : Function.Injective r) (x δ : E → ℤ) :
    Even (Λ.signForm r (x + δ) - (Λ.signForm r x + Λ.signForm r δ + Λ.orderForm δ x +
      Λ.signShift r δ x)) := by
  set ω : E → E → ℤ := fun e f ↦ Λ.orderForm (Pi.single e 1) (Pi.single f 1) with hω
  set c : E → E → ℤ := fun e f ↦
    ∑ v, Λ.divergence (Pi.single e 1) v * Λ.divergence (Pi.single f 1) v with hc
  have hωc : ∀ e f, ω e f + ω f e = -c e f := fun e f ↦ orderForm_add_swap _ _
  have h1 : Λ.signShift r δ x = ∑ e, ∑ f, ((if e = f then -(x f * δ e * ω e f) else 0) +
      if r f < r e then x f * (δ e * c e f) else 0) := by
    simp only [signShift, signCoeff, mul_add, sum_add_distrib, mul_sum]
    congr 1
    · simp only [sum_ite_eq, mem_univ, ite_true]
      exact sum_congr rfl fun f _ ↦ by rw [mul_neg, mul_assoc]
    · rw [sum_comm]
      exact sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ by rw [← mul_sum, mul_ite, mul_zero]
  have h2 : (∑ e, ∑ f, if r e < r f then x e * δ f * ω e f else 0) =
      ∑ e, ∑ f, if r f < r e then x f * δ e * ω f e else 0 := sum_comm
  have h3 : Λ.signForm r (x + δ) = Λ.signForm r x + Λ.signForm r δ +
      (∑ e, ∑ f, if r e < r f then δ e * x f * ω e f else 0) +
        ∑ e, ∑ f, if r e < r f then x e * δ f * ω e f else 0 := by
    simp only [signForm, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ ?_
    split_ifs
    · rw [Pi.add_apply, Pi.add_apply]
      ring
    · ring
  rw [h3, h2, h1, orderForm_eq_sum]
  refine ⟨∑ e, ∑ f, if r f < r e then -(x f * δ e * (ω e f + c e f)) else 0, ?_⟩
  have h4 : ∀ A B C D F G : ℤ, C + D = F + G + (A + A) →
      B + C + D - (B + F + G) = A + A := fun A B C D F G h ↦ by linarith
  refine h4 _ _ _ _ _ _ ?_
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ ?_
  change _ = δ e * x f * ω e f + _ + _
  rcases lt_trichotomy (r e) (r f) with h | h | h
  · have hef : e ≠ f := fun h' ↦ h.ne (congrArg r h')
    simp [h, h.not_gt, hef]
  · obtain rfl := hr h
    simp only [lt_self_iff_false, ite_false, ite_true]
    ring
  · have hef : e ≠ f := fun h' ↦ h.ne' (congrArg r h')
    simp only [h, h.not_gt, hef, ite_false, ite_true]
    linear_combination x f * δ e * hωc e f

omit [LinearOrder V] [Fintype V] in
/-- The divergence of a link vanishes off its ends. -/
theorem divergence_single_eq_zero [DecidableEq V] {e : E} {v : V} (h1 : Λ.src e ≠ v)
    (h2 : Λ.dst e ≠ v) (a : ℤ) : Λ.divergence (Pi.single e a) v = 0 := by
  rw [divergence_single, ite_eq_right h1, ite_eq_right h2, sub_zero]

variable (Λ) in
/-- Two links have a vertex in common. -/
def Touch (e f : E) : Prop :=
  Λ.src e = Λ.src f ∨ Λ.src e = Λ.dst f ∨ Λ.dst e = Λ.src f ∨ Λ.dst e = Λ.dst f

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
instance [DecidableEq V] (e f : E) : Decidable (Λ.Touch e f) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem touch_self (e : E) : Λ.Touch e e := Or.inl rfl

/-- The coefficients of the correction vanish off the links that meet a link of `δ`. -/
theorem signCoeff_eq_zero {r : E → ℕ} {δ : E → ℤ} {f : E}
    (h : ∀ e, δ e ≠ 0 → ¬Λ.Touch e f) : Λ.signCoeff r δ f = 0 := by
  have h1 : δ f = 0 := by_contra fun h2 ↦ h f h2 (touch_self f)
  rw [signCoeff, h1, zero_mul, neg_zero, zero_add]
  refine sum_eq_zero fun e _ ↦ ?_
  split_ifs
  · by_cases h2 : δ e = 0
    · rw [h2, zero_mul]
    · have h3 := h e h2
      simp only [Touch, not_or] at h3
      refine mul_eq_zero_of_right _ (sum_eq_zero fun v _ ↦ ?_)
      by_cases h4 : Λ.src e = v ∨ Λ.dst e = v
      · refine mul_eq_zero_of_right _ (divergence_single_eq_zero ?_ ?_ _) <;>
          rcases h4 with rfl | rfl <;> tauto
      · rw [not_or] at h4
        exact mul_eq_zero_of_left (divergence_single_eq_zero h4.1 h4.2 _) _
  · rfl

/-- **The correction is local**: it depends on the fluxes of the links that have a vertex in common
with a link of `δ`. -/
theorem signShift_congr {r : E → ℕ} {δ x y : E → ℤ}
    (h : ∀ f, (∃ e, δ e ≠ 0 ∧ Λ.Touch e f) → x f = y f) :
    Λ.signShift r δ x = Λ.signShift r δ y := by
  refine sum_congr rfl fun f _ ↦ ?_
  by_cases h1 : ∃ e, δ e ≠ 0 ∧ Λ.Touch e f
  · rw [h f h1]
  · push Not at h1
    rw [signCoeff_eq_zero h1, mul_zero, mul_zero]

omit [DecidableEq E] in
/-- The bilinear form vanishes for a change without divergence. -/
theorem orderForm_eq_zero {δ : E → ℤ} (h : ∀ v, Λ.divergence δ v = 0) (x : E → ℤ) :
    Λ.orderForm δ x = 0 := by
  simp [orderForm, h]

/-- The bilinear form for a change of the flux of one link. -/
theorem orderForm_single (e : E) (a : ℤ) (x : E → ℤ) :
    Λ.orderForm (Pi.single e a) x = a * (∑ w with w < Λ.src e, Λ.divergence x w) -
      a * ∑ w with w < Λ.dst e, Λ.divergence x w := by
  simp only [orderForm, divergence_single, sub_mul, ite_mul, zero_mul]
  have h1 : ∀ y : V, (∑ u, ∑ w, if w < u then (if y = u then a * Λ.divergence x w else 0) else 0) =
      a * ∑ w with w < y, Λ.divergence x w := fun y ↦ by
    rw [sum_eq_single y (fun u _ hu ↦ by simp [hu.symm]) (by simp), sum_filter, mul_sum]
    exact sum_congr rfl fun w _ ↦ by simp
  rw [← h1, ← h1, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun w _ ↦ by split_ifs <;> simp

end Lattice

end LGT
