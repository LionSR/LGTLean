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
# The inequalities of Griffiths for products of spins on a finite set

Spins `σ_v = ±1`, `v ∈ V`, finite sets `S_e ⊆ V`, `e ∈ E`, and the weight
`Π_e (1 + t_e Π_{v ∈ S_e} σ_v)`, `0 ≤ t_e ≤ 1` (`LGT.Ising.coupledWeight`); for `t_e = tanh K_e`
this is `exp Σ_e K_e Π_{v ∈ S_e} σ_v` with couplings `K_e ≥ 0`, up to a constant. Let `f` and `g` be
combinations of the products `σ_A = Π_{v ∈ A} σ_v` with nonnegative coefficients
(`LGT.Ising.IsPositive`).

* `Σ_σ f(σ) w(σ) ≥ 0` (`LGT.Ising.sum_mul_coupledWeight_nonneg`), the first inequality.
* `⟨f g⟩ ≥ ⟨f⟩ ⟨g⟩` (`LGT.Ising.sum_mul_sum_coupledWeight_le`), the second inequality.
* `⟨f⟩` increases with every `t_e` (`LGT.Ising.coupledMean_mono`).

**The Ising model** on a finite graph with links `e` from `src e` to `dst e` is the case
`Π_e (1 + t_e σ_{src e} σ_{dst e})` (`LGT.Ising.weight`, `LGT.Ising.mean`).

*Proof.* The second inequality by Ginibre's duplicate variables: with `τ = σ η`,
`(1 + t σ_S)(1 + t σ_S η_S) = 1 + t² η_S + t (1 + η_S) σ_S` has nonnegative coefficients in `σ` for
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

/-- A sign as a real number. -/
def sgnR (j : ℤˣ) : ℝ := ((j : ℤ) : ℝ)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The product of the spins in `A`. -/
def spin (A : Finset V) (σ : V → ℤˣ) : ℝ := ∏ v ∈ A, ((σ v : ℤ) : ℝ)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem spin_empty (σ : V → ℤˣ) : spin ∅ σ = 1 := prod_empty

theorem unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem unit_eq (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem sgnR_eq (j : ℤˣ) : sgnR j = 1 ∨ sgnR j = -1 := unit_eq j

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

omit [Fintype V] [DecidableEq V] in
theorem spin_eq (A : Finset V) (σ : V → ℤˣ) : spin A σ = 1 ∨ spin A σ = -1 :=
  (abs_eq zero_le_one).1 (abs_spin A σ)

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

/-! ### Products of spins with couplings -/

variable (S : E → Finset V)

/-- **The weight of ferromagnetic couplings** of the products of the spins in the sets `S e`,
`Π_e (1 + t_e σ_{S e})`. -/
def coupledWeight (t : E → ℝ) (σ : V → ℤˣ) : ℝ := ∏ e, (1 + t e * spin (S e) σ)

/-- The mean of a function of the spins with the weight `Π_e (1 + t_e σ_{S e})`. -/
def coupledMean (t : E → ℝ) (f : (V → ℤˣ) → ℝ) : ℝ :=
  (∑ σ, f σ * coupledWeight S t σ) / ∑ σ, coupledWeight S t σ

variable {S} {t t' : E → ℝ} {f g : (V → ℤˣ) → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem coupledWeight_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (σ : V → ℤˣ) :
    0 ≤ coupledWeight S t σ := prod_nonneg fun e _ ↦ by
  rcases spin_eq (S e) σ with h | h <;> rw [h] <;> linarith [ht e, ht1 e]

theorem isPositive_coupledWeight (ht : ∀ e, 0 ≤ t e) : IsPositive (coupledWeight S t) :=
  IsPositive.prod _ fun e _ ↦ (IsPositive.const zero_le_one).add
    ((isPositive_spin (S e)).smul (ht e))

theorem sum_coupledWeight_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    0 < ∑ σ, coupledWeight S t σ := by
  refine sum_pos' (fun σ _ ↦ coupledWeight_nonneg ht ht1 σ) ⟨1, mem_univ _, ?_⟩
  exact prod_pos fun e _ ↦ by simp only [spin]; simp; linarith [ht e]

/-- **The first inequality of Griffiths.** -/
theorem sum_mul_coupledWeight_nonneg (ht : ∀ e, 0 ≤ t e) (hf : IsPositive f) :
    0 ≤ ∑ σ, f σ * coupledWeight S t σ := (hf.mul (isPositive_coupledWeight ht)).sum_nonneg

theorem coupledMean_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f) :
    0 ≤ coupledMean S t f :=
  div_nonneg (sum_mul_coupledWeight_nonneg ht hf) (sum_coupledWeight_pos ht ht1).le

/-- **The second inequality of Griffiths**, for two products of spins. -/
theorem sum_spin_mul_sum_coupledWeight_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1)
    (A B : Finset V) :
    (∑ σ, spin A σ * coupledWeight S t σ) * ∑ σ, spin B σ * coupledWeight S t σ ≤
      (∑ σ, spin A σ * spin B σ * coupledWeight S t σ) * ∑ σ, coupledWeight S t σ := by
  set w := coupledWeight S t with hw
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
      have h2 : (fun σ ↦ w σ * w (σ * η)) = fun σ ↦ ∏ e, ((1 + t e ^ 2 * spin (S e) η) +
          t e * (1 + spin (S e) η) * spin (S e) σ) := funext fun σ ↦ by
        rw [hw, coupledWeight, coupledWeight, ← prod_mul_distrib]
        refine prod_congr rfl fun e _ ↦ ?_
        rw [spin_mul]
        have h3 : spin (S e) σ * spin (S e) σ = 1 := by
          rcases spin_eq (S e) σ with h | h <;> rw [h] <;> norm_num
        linear_combination (t e ^ 2 * spin (S e) η) * h3
      rw [h2]
      refine IsPositive.prod _ fun e _ ↦ (IsPositive.const ?_).add
        ((isPositive_spin (S e)).smul ?_)
      · have h4 := ht e
        have h5 := ht1 e
        rcases spin_eq (S e) η with h | h <;> rw [h] <;> nlinarith
      · refine mul_nonneg (ht e) ?_
        rcases spin_eq (S e) η with h | h <;> rw [h] <;> norm_num
  linarith

/-- **The second inequality of Griffiths**, `⟨f⟩ ⟨g⟩ ≤ ⟨f g⟩`. -/
theorem sum_mul_sum_coupledWeight_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f)
    (hg : IsPositive g) :
    (∑ σ, f σ * coupledWeight S t σ) * ∑ σ, g σ * coupledWeight S t σ ≤
      (∑ σ, f σ * g σ * coupledWeight S t σ) * ∑ σ, coupledWeight S t σ := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨c', hc', h'⟩ := hg
  set w := coupledWeight S t with hw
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
  have h1 := mul_le_mul_of_nonneg_left (sum_spin_mul_sum_coupledWeight_le (S := S) ht ht1 A B)
    (mul_nonneg (hc A) (hc' B))
  calc _ = c A * c' B * ((∑ σ, spin A σ * w σ) * ∑ σ, spin B σ * w σ) := by ring
    _ ≤ _ := h1
    _ = _ := by ring

theorem coupledMean_mul_coupledMean_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f)
    (hg : IsPositive g) :
    coupledMean S t f * coupledMean S t g ≤ coupledMean S t fun σ ↦ f σ * g σ := by
  have hZ := sum_coupledWeight_pos (S := S) ht ht1
  rw [coupledMean, coupledMean, coupledMean, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have h1 := mul_le_mul_of_nonneg_right
    (sum_mul_sum_coupledWeight_le (S := S) ht ht1 hf hg) hZ.le
  linarith

/-- **The means increase with the couplings.** -/
theorem coupledMean_mono (ht : ∀ e, 0 ≤ t e) (htt : ∀ e, t e ≤ t' e) (ht1 : ∀ e, t' e < 1)
    (hf : IsPositive f) : coupledMean S t f ≤ coupledMean S t' f := by
  have ht' : ∀ e, 0 ≤ t' e := fun e ↦ (ht e).trans (htt e)
  have htl : ∀ e, t e < 1 := fun e ↦ (htt e).trans_lt (ht1 e)
  have hd : ∀ e, 0 < 1 - t e * t' e := fun e ↦ by nlinarith [ht e, ht' e, ht1 e, htl e]
  set r : E → ℝ := fun e ↦ (t' e - t e) / (1 - t e * t' e) with hr
  have hr0 : ∀ e, 0 ≤ r e := fun e ↦ div_nonneg (sub_nonneg.2 (htt e)) (hd e).le
  set α : ℝ := ∏ e, (1 - t e * t' e) / (1 - t e ^ 2) with hα
  have hq : ∀ e, 0 < 1 - t e ^ 2 := fun e ↦ by nlinarith [ht e, htl e]
  have hα0 : 0 < α := prod_pos fun e _ ↦ div_pos (hd e) (hq e)
  have hw : ∀ σ, coupledWeight S t' σ = α * (coupledWeight S r σ * coupledWeight S t σ) :=
      fun σ ↦ by
    rw [hα, coupledWeight, coupledWeight, coupledWeight, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    have h1 := (hd e).ne'
    have h2 := (hq e).ne'
    rw [hr]
    dsimp only
    have h3 : spin (S e) σ * spin (S e) σ = 1 := by
      rcases spin_eq (S e) σ with h | h <;> rw [h] <;> norm_num
    set x := spin (S e) σ
    have h4 : (1 - t e * t' e) * (1 + (t' e - t e) / (1 - t e * t' e) * x) =
        1 - t e * t' e + (t' e - t e) * x := by
      field_simp
    rw [div_mul_eq_mul_div, eq_div_iff h2, ← mul_assoc, h4]
    linear_combination (-(t' e - t e) * t e) * h3
  have hZ := sum_coupledWeight_pos (S := S) ht fun e ↦ (htl e).le
  have hZ' := sum_coupledWeight_pos (S := S) ht' fun e ↦ (ht1 e).le
  have h1 := sum_mul_sum_coupledWeight_le (S := S) ht (fun e ↦ (htl e).le) hf
    (isPositive_coupledWeight (S := S) hr0)
  rw [coupledMean, coupledMean, div_le_div_iff₀ hZ hZ']
  have e1 : ∑ σ, coupledWeight S t' σ = α * ∑ σ, coupledWeight S r σ * coupledWeight S t σ := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ ↦ hw σ
  have e2 : ∑ σ, f σ * coupledWeight S t' σ =
      α * ∑ σ, f σ * coupledWeight S r σ * coupledWeight S t σ := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ ↦ by rw [hw]; ring
  rw [e1, e2]
  have h2 := mul_le_mul_of_nonneg_left h1 hα0.le
  linarith

/-! ### The Ising model -/

variable (src dst : E → V)

/-- The product of the two spins of a link. -/
def bond (e : E) : (V → ℤˣ) → ℝ := spin ({src e} ∆ {dst e})

/-- **The weight of the Ising model**, `Π_e (1 + t_e σ_{src e} σ_{dst e})`. -/
def weight (t : E → ℝ) : (V → ℤˣ) → ℝ := coupledWeight (fun e ↦ {src e} ∆ {dst e}) t

/-- The mean of a function of the spins. -/
def mean (t : E → ℝ) (f : (V → ℤˣ) → ℝ) : ℝ := coupledMean (fun e ↦ {src e} ∆ {dst e}) t f

omit [Fintype V] [Fintype E] in
theorem bond_apply (e : E) (σ : V → ℤˣ) :
    bond src dst e σ = ((σ (src e) : ℤ) : ℝ) * ((σ (dst e) : ℤ) : ℝ) := by
  rw [bond, ← spin_mul_spin]
  simp only [spin, prod_singleton]

omit [Fintype V] in
theorem weight_apply (t : E → ℝ) (σ : V → ℤˣ) :
    weight src dst t σ = ∏ e, (1 + t e * bond src dst e σ) := rfl

theorem mean_eq (t : E → ℝ) (f : (V → ℤˣ) → ℝ) :
    mean src dst t f = (∑ σ, f σ * weight src dst t σ) / ∑ σ, weight src dst t σ := rfl

variable {src dst} {t t' : E → ℝ} {f g : (V → ℤˣ) → ℝ}

omit [Fintype V] in
theorem weight_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (σ : V → ℤˣ) :
    0 ≤ weight src dst t σ := coupledWeight_nonneg ht ht1 σ

theorem sum_weight_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    0 < ∑ σ, weight src dst t σ := sum_coupledWeight_pos ht ht1

theorem mean_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f) :
    0 ≤ mean src dst t f := coupledMean_nonneg ht ht1 hf

/-- **The second inequality of Griffiths** for the Ising model, `⟨f⟩ ⟨g⟩ ≤ ⟨f g⟩`. -/
theorem sum_mul_sum_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (hf : IsPositive f)
    (hg : IsPositive g) :
    (∑ σ, f σ * weight src dst t σ) * ∑ σ, g σ * weight src dst t σ ≤
      (∑ σ, f σ * g σ * weight src dst t σ) * ∑ σ, weight src dst t σ :=
  sum_mul_sum_coupledWeight_le ht ht1 hf hg

/-- **The means of the Ising model increase with the couplings.** -/
theorem mean_mono (ht : ∀ e, 0 ≤ t e) (htt : ∀ e, t e ≤ t' e) (ht1 : ∀ e, t' e < 1)
    (hf : IsPositive f) : mean src dst t f ≤ mean src dst t' f := coupledMean_mono ht htt ht1 hf

end LGT.Ising

end
