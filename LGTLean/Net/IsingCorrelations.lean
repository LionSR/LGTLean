/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inequalities of Griffiths for the Ising model on a finite graph

Spins `σ_v = ±1` at the vertices of a finite graph with links `e` from `src e` to `dst e`, and the
weight `Π_e (1 + t_e σ_{src e} σ_{dst e})`, `0 ≤ t_e ≤ 1`; for `t_e = tanh K_e` this is the Ising
model with the ferromagnetic couplings `K_e`, up to a constant. Let `f` and `g` be combinations of
the products `σ_A = Π_{v ∈ A} σ_v` with nonnegative coefficients (`LGT.Ising.IsPositive`).

* `Σ_σ f(σ) w(σ) ≥ 0` (`LGT.Ising.sum_mul_weight_nonneg`), the first inequality.
* `⟨f g⟩ ≥ ⟨f⟩ ⟨g⟩` (`LGT.Ising.sum_mul_sum_le`), the second inequality.
* `⟨f⟩` increases with every `t_e` (`LGT.Ising.mean_mono`).

*Proof.* The second inequality by Ginibre's duplicate variables: with `τ = σ η`,
`(1 + t σ_e)(1 + t σ_e η_e) = 1 + t² η_e + t (1 + η_e) σ_e` has nonnegative coefficients in `σ` for
every fixed `η`. For the third, `1 + t' x` is a positive multiple of `(1 + t x)(1 + r x)`,
`r = (t' - t)/(1 - t t')`, for `x = ±1`. No derivative is used.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset
open scoped symmDiff

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The product of the spins in `A`. -/
def spin (A : Finset V) (σ : V → ℤˣ) : ℝ := ∏ v ∈ A, ((σ v : ℤ) : ℝ)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem spin_empty (σ : V → ℤˣ) : spin ∅ σ = 1 := prod_empty

theorem unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem unit_eq (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [Fintype V] in
theorem spin_mul_spin (A B : Finset V) (σ : V → ℤˣ) : spin A σ * spin B σ = spin (A ∆ B) σ := by
  have h1 : spin A σ = spin (A \ B) σ * spin (A ∩ B) σ := by
    rw [spin, spin, spin, mul_comm, prod_inter_mul_prod_sdiff]
  have h2 : spin B σ = spin (B \ A) σ * spin (A ∩ B) σ := by
    rw [spin, spin, spin, mul_comm, inter_comm, prod_inter_mul_prod_sdiff]
  have h3 : spin (A ∩ B) σ * spin (A ∩ B) σ = 1 := by
    rw [spin, ← prod_mul_distrib]
    exact prod_eq_one fun v _ ↦ unit_sq _
  have h4 : spin (A ∆ B) σ = spin (A \ B) σ * spin (B \ A) σ :=
    prod_union (disjoint_sdiff_sdiff)
  rw [h1, h2, h4]
  linear_combination (spin (A \ B) σ * spin (B \ A) σ) * h3

omit [Fintype V] [DecidableEq V] in
theorem spin_mul (A : Finset V) (σ η : V → ℤˣ) : spin A (σ * η) = spin A σ * spin A η := by
  rw [spin, spin, spin, ← prod_mul_distrib]
  exact prod_congr rfl fun v _ ↦ by simp

omit [Fintype V] [DecidableEq V] in
theorem abs_spin (A : Finset V) (σ : V → ℤˣ) : |spin A σ| = 1 := by
  rw [spin, abs_prod]
  exact prod_eq_one fun v _ ↦ by rcases unit_eq (σ v) with h | h <;> simp [h]

theorem sum_spin_nonneg (A : Finset V) : 0 ≤ ∑ σ : V → ℤˣ, spin A σ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  · refine le_of_eq (Eq.symm ?_)
    set η : V → ℤˣ := Pi.mulSingle v (-1) with hη
    have h1 : spin A η = -1 := by
      rw [spin, prod_eq_single v]
      · simp [hη]
      · exact fun w _ hw ↦ by simp [hη, Pi.mulSingle_eq_of_ne hw]
      · exact fun h ↦ (h hv).elim
    have h2 : ∑ σ : V → ℤˣ, spin A σ = ∑ σ : V → ℤˣ, spin A (σ * η) :=
      (Equiv.sum_comp (Equiv.mulRight η) _).symm
    simp only [spin_mul, h1, mul_neg, mul_one, sum_neg_distrib] at h2
    linarith

/-- Combinations of the products of spins with nonnegative coefficients. -/
def IsPositive (f : (V → ℤˣ) → ℝ) : Prop :=
  ∃ c : Finset V → ℝ, (∀ A, 0 ≤ c A) ∧ ∀ σ, f σ = ∑ A, c A * spin A σ

theorem isPositive_spin (A : Finset V) : IsPositive (spin A) :=
  ⟨fun B ↦ if B = A then 1 else 0, fun B ↦ by dsimp only; split_ifs <;> norm_num,
    fun σ ↦ by simp⟩

namespace IsPositive

variable {f g : (V → ℤˣ) → ℝ}

theorem const {r : ℝ} (hr : 0 ≤ r) : IsPositive fun _ : V → ℤˣ ↦ r :=
  ⟨fun B ↦ if B = ∅ then r else 0, fun B ↦ by dsimp only; split_ifs <;> simp [hr],
    fun σ ↦ by simp⟩

theorem add (hf : IsPositive f) (hg : IsPositive g) : IsPositive fun σ ↦ f σ + g σ := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨c', hc', h'⟩ := hg
  exact ⟨fun A ↦ c A + c' A, fun A ↦ add_nonneg (hc A) (hc' A), fun σ ↦ by
    simp only [h, h', add_mul, sum_add_distrib]⟩

theorem smul (hf : IsPositive f) {r : ℝ} (hr : 0 ≤ r) : IsPositive fun σ ↦ r * f σ := by
  obtain ⟨c, hc, h⟩ := hf
  exact ⟨fun A ↦ r * c A, fun A ↦ mul_nonneg hr (hc A), fun σ ↦ by
    simp only [h, mul_sum, mul_assoc]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (V → ℤˣ) → ℝ} (hf : ∀ i ∈ s, IsPositive (f i)) :
    IsPositive fun σ ↦ ∑ i ∈ s, f i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const le_rfl
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

theorem mul (hf : IsPositive f) (hg : IsPositive g) : IsPositive fun σ ↦ f σ * g σ := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨c', hc', h'⟩ := hg
  have h1 : (fun σ ↦ f σ * g σ) = fun σ ↦ ∑ A, ∑ B, c A * c' B * spin (A ∆ B) σ := funext fun σ ↦ by
    rw [h, h', sum_mul_sum]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    rw [← spin_mul_spin]
    ring
  rw [h1]
  exact sum _ fun A _ ↦ sum _ fun B _ ↦ (isPositive_spin _).smul (mul_nonneg (hc A) (hc' B))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → (V → ℤˣ) → ℝ} (hf : ∀ i ∈ s, IsPositive (f i)) :
    IsPositive fun σ ↦ ∏ i ∈ s, f i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const zero_le_one
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self i s)).mul (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

theorem sum_nonneg (hf : IsPositive f) : 0 ≤ ∑ σ, f σ := by
  obtain ⟨c, hc, h⟩ := hf
  simp only [h]
  rw [sum_comm]
  simp only [← mul_sum]
  exact Finset.sum_nonneg fun A _ ↦ mul_nonneg (hc A) (sum_spin_nonneg A)

end IsPositive

/-! ### The Ising model -/

variable (src dst : E → V)

/-- The product of the two spins of a link. -/
def bond (e : E) (σ : V → ℤˣ) : ℝ := ((σ (src e) : ℤ) : ℝ) * ((σ (dst e) : ℤ) : ℝ)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem bond_eq (e : E) (σ : V → ℤˣ) : bond src dst e σ = 1 ∨ bond src dst e σ = -1 := by
  unfold bond
  rcases unit_eq (σ (src e)) with h | h <;> rcases unit_eq (σ (dst e)) with h' | h' <;>
    simp [h, h']

omit [Fintype E] in
theorem isPositive_bond (e : E) : IsPositive (bond src dst e) := by
  have h1 := (isPositive_spin {src e}).mul (isPositive_spin {dst e})
  have h2 : bond src dst e = fun σ ↦ spin {src e} σ * spin {dst e} σ :=
    funext fun σ ↦ by simp only [spin, prod_singleton, bond]
  rwa [h2]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem bond_mul (e : E) (σ η : V → ℤˣ) :
    bond src dst e (σ * η) = bond src dst e σ * bond src dst e η := by
  simp only [bond, Pi.mul_apply, Units.val_mul, Int.cast_mul]
  ring

/-- **The weight of the Ising model**, `Π_e (1 + t_e σ_{src e} σ_{dst e})`. -/
def weight (t : E → ℝ) (σ : V → ℤˣ) : ℝ := ∏ e, (1 + t e * bond src dst e σ)

/-- The mean of a function of the spins. -/
def mean (t : E → ℝ) (f : (V → ℤˣ) → ℝ) : ℝ :=
  (∑ σ, f σ * weight src dst t σ) / ∑ σ, weight src dst t σ

variable {src dst} {t t' : E → ℝ} {f g : (V → ℤˣ) → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem weight_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (σ : V → ℤˣ) :
    0 ≤ weight src dst t σ := prod_nonneg fun e _ ↦ by
  rcases bond_eq src dst e σ with h | h <;> rw [h] <;> linarith [ht e, ht1 e]

theorem isPositive_weight (ht : ∀ e, 0 ≤ t e) : IsPositive (weight src dst t) :=
  IsPositive.prod _ fun e _ ↦ (IsPositive.const zero_le_one).add
    ((isPositive_bond src dst e).smul (ht e))

theorem sum_weight_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    0 < ∑ σ, weight src dst t σ := by
  refine sum_pos' (fun σ _ ↦ weight_nonneg ht ht1 σ) ⟨1, mem_univ _, ?_⟩
  exact prod_pos fun e _ ↦ by simp only [bond]; simp; linarith [ht e]

/-- **The first inequality of Griffiths.** -/
theorem sum_mul_weight_nonneg (ht : ∀ e, 0 ≤ t e) (hf : IsPositive f) :
    0 ≤ ∑ σ, f σ * weight src dst t σ := (hf.mul (isPositive_weight ht)).sum_nonneg

theorem mean_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f) :
    0 ≤ mean src dst t f :=
  div_nonneg (sum_mul_weight_nonneg ht hf) (sum_weight_pos ht ht1).le

/-- **The second inequality of Griffiths**, for two products of spins. -/
theorem sum_spin_mul_sum_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (A B : Finset V) :
    (∑ σ, spin A σ * weight src dst t σ) * ∑ σ, spin B σ * weight src dst t σ ≤
      (∑ σ, spin A σ * spin B σ * weight src dst t σ) * ∑ σ, weight src dst t σ := by
  set w := weight src dst t with hw
  have key : (∑ σ, spin A σ * spin B σ * w σ) * ∑ σ, w σ -
      (∑ σ, spin A σ * w σ) * ∑ σ, spin B σ * w σ =
        ∑ η : V → ℤˣ, (1 - spin B η) * ∑ σ, spin A σ * spin B σ * (w σ * w (σ * η)) := by
    have h1 : (∑ σ, spin A σ * spin B σ * w σ) * ∑ σ, w σ -
        (∑ σ, spin A σ * w σ) * ∑ σ, spin B σ * w σ =
          ∑ σ, ∑ τ, spin A σ * (spin B σ - spin B τ) * (w σ * w τ) := by
      rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun τ _ ↦ by ring
    rw [h1]
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (V → ℤˣ))) (t := univ) (f := fun η σ ↦
      (1 - spin B η) * (spin A σ * spin B σ * (w σ * w (σ * η))))]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [Equiv.coe_mulLeft, spin_mul]
    ring
  have h0 : 0 ≤ ∑ η : V → ℤˣ, (1 - spin B η) *
      ∑ σ, spin A σ * spin B σ * (w σ * w (σ * η)) := by
    refine Finset.sum_nonneg fun η _ ↦ mul_nonneg ?_ ?_
    · linarith [(abs_le.1 (abs_spin B η).le).2]
    · refine IsPositive.sum_nonneg (((isPositive_spin A).mul (isPositive_spin B)).mul ?_)
      have h2 : (fun σ ↦ w σ * w (σ * η)) = fun σ ↦ ∏ e, ((1 + t e ^ 2 * bond src dst e η) +
          t e * (1 + bond src dst e η) * bond src dst e σ) := funext fun σ ↦ by
        rw [hw, weight, weight, ← prod_mul_distrib]
        refine prod_congr rfl fun e _ ↦ ?_
        rw [bond_mul]
        have h3 : bond src dst e σ * bond src dst e σ = 1 := by
          rcases bond_eq src dst e σ with h | h <;> rw [h] <;> norm_num
        linear_combination (t e ^ 2 * bond src dst e η) * h3
      rw [h2]
      refine IsPositive.prod _ fun e _ ↦ (IsPositive.const ?_).add
        ((isPositive_bond src dst e).smul ?_)
      · have h4 := ht e
        have h5 := ht1 e
        rcases bond_eq src dst e η with h | h <;> rw [h] <;> nlinarith
      · refine mul_nonneg (ht e) ?_
        rcases bond_eq src dst e η with h | h <;> rw [h] <;> norm_num
  linarith

/-- **The second inequality of Griffiths**, `⟨f⟩ ⟨g⟩ ≤ ⟨f g⟩`. -/
theorem sum_mul_sum_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f)
    (hg : IsPositive g) :
    (∑ σ, f σ * weight src dst t σ) * ∑ σ, g σ * weight src dst t σ ≤
      (∑ σ, f σ * g σ * weight src dst t σ) * ∑ σ, weight src dst t σ := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨c', hc', h'⟩ := hg
  set w := weight src dst t with hw
  have e1 : ∀ c : Finset V → ℝ, ∑ σ, (∑ A, c A * spin A σ) * w σ =
      ∑ A, c A * ∑ σ, spin A σ * w σ := fun c ↦ by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun A _ ↦ sum_congr rfl fun σ _ ↦ by ring
  have e2 : ∑ σ, (∑ A, c A * spin A σ) * (∑ B, c' B * spin B σ) * w σ =
      ∑ A, ∑ B, c A * c' B * ∑ σ, spin A σ * spin B σ * w σ := by
    have h1 : ∀ σ, (∑ A, c A * spin A σ) * (∑ B, c' B * spin B σ) * w σ =
        ∑ A, ∑ B, c A * c' B * (spin A σ * spin B σ * w σ) := fun σ ↦ by
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun A _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun B _ ↦ by ring
    simp only [h1]
    rw [sum_comm]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun B _ ↦ (mul_sum _ _ _).symm
  simp only [h, h']
  rw [e1, e1, e2, sum_mul_sum, sum_mul]
  refine sum_le_sum fun A _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun B _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (sum_spin_mul_sum_le (src := src) (dst := dst) ht ht1 A B)
    (mul_nonneg (hc A) (hc' B))
  calc _ = c A * c' B * ((∑ σ, spin A σ * w σ) * ∑ σ, spin B σ * w σ) := by ring
    _ ≤ _ := h1
    _ = _ := by ring

theorem mean_mul_mean_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f)
    (hg : IsPositive g) :
    mean src dst t f * mean src dst t g ≤ mean src dst t fun σ ↦ f σ * g σ := by
  have hZ := sum_weight_pos (src := src) (dst := dst) ht ht1
  rw [mean, mean, mean, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have h1 := mul_le_mul_of_nonneg_right
    (sum_mul_sum_le (src := src) (dst := dst) ht ht1 hf hg) hZ.le
  linarith

/-- **The means increase with the couplings.** -/
theorem mean_mono (ht : ∀ e, 0 ≤ t e) (htt : ∀ e, t e ≤ t' e) (ht1 : ∀ e, t' e < 1)
    (hf : IsPositive f) : mean src dst t f ≤ mean src dst t' f := by
  have ht' : ∀ e, 0 ≤ t' e := fun e ↦ (ht e).trans (htt e)
  have htl : ∀ e, t e < 1 := fun e ↦ (htt e).trans_lt (ht1 e)
  have hd : ∀ e, 0 < 1 - t e * t' e := fun e ↦ by nlinarith [ht e, ht' e, ht1 e, htl e]
  set r : E → ℝ := fun e ↦ (t' e - t e) / (1 - t e * t' e) with hr
  have hr0 : ∀ e, 0 ≤ r e := fun e ↦ div_nonneg (sub_nonneg.2 (htt e)) (hd e).le
  set α : ℝ := ∏ e, (1 - t e * t' e) / (1 - t e ^ 2) with hα
  have hq : ∀ e, 0 < 1 - t e ^ 2 := fun e ↦ by nlinarith [ht e, htl e]
  have hα0 : 0 < α := prod_pos fun e _ ↦ div_pos (hd e) (hq e)
  have hw : ∀ σ, weight src dst t' σ = α * (weight src dst r σ * weight src dst t σ) := fun σ ↦ by
    rw [hα, weight, weight, weight, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    have h1 := (hd e).ne'
    have h2 := (hq e).ne'
    rw [hr]
    dsimp only
    have h3 : bond src dst e σ * bond src dst e σ = 1 := by
      rcases bond_eq src dst e σ with h | h <;> rw [h] <;> norm_num
    set x := bond src dst e σ
    have h4 : (1 - t e * t' e) * (1 + (t' e - t e) / (1 - t e * t' e) * x) =
        1 - t e * t' e + (t' e - t e) * x := by
      field_simp
    rw [div_mul_eq_mul_div, eq_div_iff h2, ← mul_assoc, h4]
    linear_combination (-(t' e - t e) * t e) * h3
  have hZ := sum_weight_pos (src := src) (dst := dst) ht fun e ↦ (htl e).le
  have hZ' := sum_weight_pos (src := src) (dst := dst) ht' fun e ↦ (ht1 e).le
  have h1 := sum_mul_sum_le (src := src) (dst := dst) ht (fun e ↦ (htl e).le) hf
    (isPositive_weight (src := src) (dst := dst) hr0)
  rw [mean, mean, div_le_div_iff₀ hZ hZ']
  have e1 : ∑ σ, weight src dst t' σ = α * ∑ σ, weight src dst r σ * weight src dst t σ := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ ↦ hw σ
  have e2 : ∑ σ, f σ * weight src dst t' σ =
      α * ∑ σ, f σ * weight src dst r σ * weight src dst t σ := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ ↦ by rw [hw]; ring
  rw [e1, e2]
  have h2 := mul_le_mul_of_nonneg_left h1 hα0.le
  linarith

end LGT.Ising

end
