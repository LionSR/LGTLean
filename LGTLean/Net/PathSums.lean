/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Sums over paths and over sequential updates

* `LGT.sum_paths_le`: a sum over the paths `g 0, …, g R` of a product of factors `K t`, where `K t`
  depends on the path up to the time `t + 1`, and its sum over the last value is at most `B t`, is
  at most `|Y| ∏ B t`.
* `LGT.sum_updates_le`: the links `e ∈ A` of a configuration get new values one after the other.
  If for every link at most `k` values are *special*, given the values of the links before it, the
  sum over the new values with a factor `z` for every special one is at most `(|X| + k z) ^ |A|`.

The statements mention no gauge theory; the file belongs in QICLean.
-/

open Finset Function

namespace LGT

section Paths

variable {Y : Type*} {R : ℕ}

/-- A path on the times `0, …, R`, constant after `R`. -/
def stopped (g : Fin (R + 1) → Y) (t : ℕ) : Y := g ⟨min t R, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem stopped_of_le (g : Fin (R + 1) → Y) {t : ℕ} (h : t ≤ R) :
    stopped g t = g ⟨t, Nat.lt_succ_of_le h⟩ := by
  rw [stopped]
  congr 2
  exact min_eq_left h

theorem stopped_snoc_of_le (g : Fin (R + 1) → Y) (y : Y) {t : ℕ} (h : t ≤ R) :
    stopped (Fin.snoc (α := fun _ ↦ Y) g y) t = stopped g t := by
  rw [stopped_of_le _ (h.trans R.le_succ), stopped_of_le _ h]
  exact Fin.snoc_castSucc (α := fun _ ↦ Y) y g ⟨t, Nat.lt_succ_of_le h⟩

theorem stopped_snoc_last (g : Fin (R + 1) → Y) (y : Y) :
    stopped (Fin.snoc (α := fun _ ↦ Y) g y) (R + 1) = y := by
  rw [stopped_of_le _ le_rfl]
  exact Fin.snoc_last (α := fun _ ↦ Y) y g

/-- **Sums over paths**, one time after the other. -/
theorem sum_paths_le [Fintype Y] {K : ℕ → (ℕ → Y) → ℝ} (hK : ∀ t g, 0 ≤ K t g)
    (hloc : ∀ t g g', (∀ k ≤ t + 1, g k = g' k) → K t g = K t g') {B : ℕ → ℝ}
    (hB0 : ∀ t, 0 ≤ B t) (hB : ∀ t g, ∑ y, K t (update g (t + 1) y) ≤ B t) (R : ℕ) :
    ∑ g : Fin (R + 1) → Y, ∏ t ∈ range R, K t (stopped g) ≤
      Fintype.card Y * ∏ t ∈ range R, B t := by
  classical
  induction R with
  | zero => simp
  | succ R ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (R + 1 + 1) ↦ Y).sum_comp, Fintype.sum_prod_type_right]
    have h1 : ∀ (g : Fin (R + 1) → Y) (y : Y),
        ∏ t ∈ range (R + 1), K t (stopped (Fin.snocEquiv (fun _ : Fin (R + 1 + 1) ↦ Y) (y, g))) =
          (∏ t ∈ range R, K t (stopped g)) * K R (update (stopped g) (R + 1) y) := fun g y ↦ by
      change ∏ t ∈ range (R + 1), K t (stopped (Fin.snoc (α := fun _ ↦ Y) g y)) = _
      rw [prod_range_succ]
      congr 1
      · refine prod_congr rfl fun t ht ↦ hloc t _ _ fun k hk ↦ stopped_snoc_of_le g y ?_
        have := mem_range.1 ht
        omega
      · refine hloc R _ _ fun k hk ↦ ?_
        rcases hk.lt_or_eq with h | rfl
        · rw [update_of_ne h.ne, stopped_snoc_of_le g y (Nat.lt_succ_iff.1 h)]
        · rw [update_self, stopped_snoc_last]
    simp only [h1, ← mul_sum]
    calc _ ≤ ∑ g : Fin (R + 1) → Y, (∏ t ∈ range R, K t (stopped g)) * B R :=
          sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hB R _) (prod_nonneg fun t _ ↦ hK t _)
      _ = (∑ g : Fin (R + 1) → Y, ∏ t ∈ range R, K t (stopped g)) * B R := (sum_mul _ _ _).symm
      _ ≤ (Fintype.card Y * ∏ t ∈ range R, B t) * B R := mul_le_mul_of_nonneg_right ih (hB0 R)
      _ = _ := by rw [prod_range_succ, mul_assoc]

end Paths

section Updates

variable {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]

open scoped Classical in
/-- **Sums over sequential updates.** -/
theorem sum_updates_le (ord : E ↪ ℕ) {sp : E → (E → X) → Prop} {k : ℕ} {z : ℝ} (hz : 1 ≤ z)
    (hloc : ∀ e y y', (∀ f, ord f ≤ ord e → y f = y' f) → sp e y → sp e y')
    (hk : ∀ e y, #(univ.filter fun x ↦ sp e (update y e x)) ≤ k) (y₀ : E → X) (A : Finset E) :
    ∑ y : E → X, ∏ e, (if e ∈ A then (if sp e y then z else 1) else if y e = y₀ e then 1 else 0) ≤
      (Fintype.card X + k * z) ^ #A := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  set F : Finset E → (E → X) → E → ℝ := fun A y e ↦
    if e ∈ A then (if sp e y then z else 1) else if y e = y₀ e then 1 else 0 with hF
  have hF0 : ∀ A y e, 0 ≤ F A y e := fun A y e ↦ by
    simp only [hF]
    split_ifs <;> linarith
  have hb : (0 : ℝ) ≤ Fintype.card X + k * z := by positivity
  induction A using Finset.induction_on_max_value ord with
  | empty =>
    simp only [notMem_empty, ite_false, card_empty, pow_zero, prod_boole, mem_univ, true_imp_iff]
    rw [sum_eq_single y₀]
    · simp
    · exact fun y _ hy ↦ ite_eq_right fun h ↦ hy (funext h)
    · simp
  | insert a A ha hmax ih =>
    -- the last update
    set G : (E → X) × X → ℝ := fun q ↦ (∏ e, F A q.1 e) * if sp a (update q.1 a q.2) then z else 1
      with hG
    have hG0 : ∀ q, 0 ≤ G q := fun q ↦ mul_nonneg (prod_nonneg fun e _ ↦ hF0 A _ e) (by
      split_ifs <;> linarith)
    set φ : (E → X) → (E → X) × X := fun y ↦ (update y a (y₀ a), y a) with hφ
    have hinj : Injective φ := fun y y' h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 := congrArg (fun w ↦ update w a (y a)) h1
      simp only [update_idem, update_eq_self] at h3
      rw [h3, h2, update_eq_self]
    have h1 : ∀ y, ∏ e, F (insert a A) y e = G (φ y) := fun y ↦ by
      simp only [hG, hφ, update_idem, update_eq_self]
      rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ (F A _) (mem_univ a)]
      have h2 : F (insert a A) y a = if sp a y then z else 1 := ite_eq_left (mem_insert_self a A)
      have h3 : F A (update y a (y₀ a)) a = 1 := by simp [hF, ha]
      rw [h2, h3, one_mul, mul_comm]
      congr 1
      refine prod_congr rfl fun e he ↦ ?_
      have hea := ne_of_mem_erase he
      by_cases heA : e ∈ A
      · have h4 : ∀ f, ord f ≤ ord e → y f = update y a (y₀ a) f := fun f hf ↦ by
          refine (update_of_ne (fun h ↦ ?_) _ _).symm
          subst h
          exact hea (ord.injective (le_antisymm (hmax e heA) hf))
        have h5 : sp e y ↔ sp e (update y a (y₀ a)) :=
          ⟨hloc e _ _ h4, hloc e _ _ fun f hf ↦ (h4 f hf).symm⟩
        simp only [hF, mem_insert_of_mem heA, heA, ite_true, h5]
      · simp only [hF, mem_insert, hea, heA, or_self, ite_false, update_of_ne hea]
    calc ∑ y, ∏ e, F (insert a A) y e = ∑ q ∈ univ.image φ, G q := by
          rw [sum_image fun y _ y' _ h ↦ hinj h]
          exact sum_congr rfl fun y _ ↦ h1 y
      _ ≤ ∑ q, G q := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ ↦ hG0 q
      _ = ∑ y, (∏ e, F A y e) * ∑ x, if sp a (update y a x) then z else 1 := by
          rw [Fintype.sum_prod_type]
          exact sum_congr rfl fun y _ ↦ by simp only [hG, mul_sum]
      _ ≤ ∑ y, (∏ e, F A y e) * (Fintype.card X + k * z) := by
          refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
            (prod_nonneg fun e _ ↦ hF0 A _ e)
          calc _ ≤ ∑ x, ((1 : ℝ) + if sp a (update y a x) then z else 0) :=
                sum_le_sum fun x _ ↦ by split_ifs <;> linarith
            _ = Fintype.card X + #(univ.filter fun x ↦ sp a (update y a x)) * z := by
                rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_filter,
                  sum_const, nsmul_eq_mul]
            _ ≤ _ := by
                have : (#(univ.filter fun x ↦ sp a (update y a x)) : ℝ) ≤ k := by
                  exact_mod_cast hk a y
                gcongr
      _ = (∑ y, ∏ e, F A y e) * (Fintype.card X + k * z) := (sum_mul _ _ _).symm
      _ ≤ (Fintype.card X + k * z) ^ #A * (Fintype.card X + k * z) :=
          mul_le_mul_of_nonneg_right ih hb
      _ = _ := by rw [card_insert_of_notMem ha, pow_succ]

end Updates

end LGT
