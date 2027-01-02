/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EventHistory
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Independent copies of a history, and the exchange of two of them

The weight of a history (`LGT.EventHistory.History`) is a product of one factor for each place of an
event, and zero if the history is not valid (`LGT.EventHistory.weight`). Take independent copies
`x_a`, and a function `F₀ F₁`, where `F₀` depends on the values at the beginning and changes its
sign if two copies are exchanged, and `F₁` depends on the values at the end.

A *rule* chooses for some families of copies two of them and flags for the events
(`LGT.EventHistory.IsRule`), such that the exchange of the two copies with these flags gives valid
histories, exchanges the values at the beginning, keeps the values at the end, and the rule chooses
the same copies and flags afterwards.

* `LGT.EventHistory.sum_rule_eq_zero`: **the families for which the rule makes a choice contribute
  nothing to the mean of `F₀ F₁`.**
* `LGT.EventHistory.abs_sum_le`: **so the mean is at most `sup |F₀ F₁|` times the weight of the
  families for which the rule makes no choice.**
* `LGT.EventHistory.Fits.val_end`: for the conditions `LGT.EventHistory.Fits` the values at the end
  are kept, if the last step is outside of the clean part and its flags are false.

For `n` phases and `n + 1` copies two copies are in the same phase on a surface between the
beginning and the end, and the rule is to exchange these two before the surface. With
`LGT.CopyLevels.card_levels_le_of_antisymmetric` this bounds the number of the low levels.
-/

open Finset

noncomputable section

namespace LGT.EventHistory

variable {E V C G K : Type*} {n : ℕ}

/-- A history as a tuple. -/
def toTuple (h : History E V C G K n) : (E → G) × (V → Fin n → Option K) ×
    (E → Fin n → Option G) × (C → Fin n → Bool) := (h.start, h.turn, h.new, h.mark)

theorem toTuple_injective : Function.Injective (toTuple (E := E) (V := V) (C := C) (G := G)
    (K := K) (n := n)) := fun h k H ↦ by
  simp only [toTuple, Prod.mk.injEq] at H
  exact History.ext H.1 H.2.1 H.2.2.1 H.2.2.2

variable [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K]

instance : Fintype (History E V C G K n) := by
  classical
  exact Fintype.ofInjective toTuple toTuple_injective

variable (E V C G K n) in
/-- **The factors of the weight**, one for each place of an event. -/
structure Factors where
  /-- The factor of a value at the beginning. -/
  start : E → G → ℝ
  /-- The factor of a move, or of no move. -/
  turn : V → Fin n → Option K → ℝ
  /-- The factor of a renewal, or of no renewal. -/
  new : E → Fin n → Option G → ℝ
  /-- The factor of a mark, or of no mark. -/
  mark : C → Fin n → Bool → ℝ

/-- The product of the factors. -/
def Factors.prod (w : Factors E V C G K n) (h : History E V C G K n) : ℝ :=
  (∏ e, w.start e (h.start e)) * (∏ v, ∏ T, w.turn v T (h.turn v T)) *
    ((∏ e, ∏ T, w.new e T (h.new e T)) * ∏ c, ∏ T, w.mark c T (h.mark c T))

/-- A factor of two histories together does not change in the exchange. -/
theorem mul_bif_eq {A : Type*} (φ : A → ℝ) (b : Bool) (x y : A) :
    φ (bif b then y else x) * φ (bif b then x else y) = φ x * φ y := by
  cases b
  exacts [rfl, mul_comm _ _]

/-- **The exchange keeps the product** of the weights of two histories. -/
theorem Factors.prod_exchange (w : Factors E V C G K n) (f : Flags E V C n)
    (h k : History E V C G K n) :
    w.prod (exchange f h k) * w.prod (exchange f k h) = w.prod h * w.prod k := by
  have hs : (∏ e, w.start e ((exchange f h k).start e)) *
      ∏ e, w.start e ((exchange f k h).start e) =
        (∏ e, w.start e (h.start e)) * ∏ e, w.start e (k.start e) := by
    simp only [← prod_mul_distrib, exchange, mul_bif_eq]
  have ht : (∏ v, ∏ T, w.turn v T ((exchange f h k).turn v T)) *
      ∏ v, ∏ T, w.turn v T ((exchange f k h).turn v T) =
        (∏ v, ∏ T, w.turn v T (h.turn v T)) * ∏ v, ∏ T, w.turn v T (k.turn v T) := by
    simp only [← prod_mul_distrib, exchange, mul_bif_eq]
  have hn : (∏ e, ∏ T, w.new e T ((exchange f h k).new e T)) *
      ∏ e, ∏ T, w.new e T ((exchange f k h).new e T) =
        (∏ e, ∏ T, w.new e T (h.new e T)) * ∏ e, ∏ T, w.new e T (k.new e T) := by
    simp only [← prod_mul_distrib, exchange, mul_bif_eq]
  have hm : (∏ c, ∏ T, w.mark c T ((exchange f h k).mark c T)) *
      ∏ c, ∏ T, w.mark c T ((exchange f k h).mark c T) =
        (∏ c, ∏ T, w.mark c T (h.mark c T)) * ∏ c, ∏ T, w.mark c T (k.mark c T) := by
    simp only [← prod_mul_distrib, exchange, mul_bif_eq]
  unfold Factors.prod
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ e, w.start e _), hs, ht,
    mul_mul_mul_comm (∏ e, ∏ T, w.new e T _), hn, hm]
  ring

open scoped Classical in
/-- **The weight of a history**: the product of the factors, and zero if it is not valid. -/
def weight (𝓛 : Lines E V G K) (sat : C → (E → G) → Prop) (w : Factors E V C G K n)
    (h : History E V C G K n) : ℝ := if Valid 𝓛 sat h then w.prod h else 0

/-! ### Copies -/

section Copies

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The copies `i` and `j` are exchanged with the flags `f`. -/
def exchangeCopies (i j : κ) (f : Flags E V C n) (x : κ → History E V C G K n) :
    κ → History E V C G K n := fun a ↦
  if a = i then exchange f (x i) (x j) else if a = j then exchange f (x j) (x i) else x a

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [Fintype κ] in
theorem exchangeCopies_left {i j : κ} (f : Flags E V C n) (x : κ → History E V C G K n) :
    exchangeCopies i j f x i = exchange f (x i) (x j) := ite_eq_left rfl

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [Fintype κ] in
theorem exchangeCopies_right {i j : κ} (hij : i ≠ j) (f : Flags E V C n)
    (x : κ → History E V C G K n) :
    exchangeCopies i j f x j = exchange f (x j) (x i) :=
  (ite_eq_right hij.symm).trans (ite_eq_left rfl)

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [Fintype κ] in
theorem exchangeCopies_of_ne {i j a : κ} (hi : a ≠ i) (hj : a ≠ j) (f : Flags E V C n)
    (x : κ → History E V C G K n) : exchangeCopies i j f x a = x a :=
  (ite_eq_right hi).trans (ite_eq_right hj)

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [Fintype κ] in
/-- The exchange of two copies is an involution. -/
theorem exchangeCopies_exchangeCopies {i j : κ} (hij : i ≠ j) (f : Flags E V C n)
    (x : κ → History E V C G K n) : exchangeCopies i j f (exchangeCopies i j f x) = x := by
  funext a
  by_cases hi : a = i
  · subst hi
    rw [exchangeCopies_left, exchangeCopies_left, exchangeCopies_right hij, exchange_exchange]
  by_cases hj : a = j
  · subst hj
    rw [exchangeCopies_right hij, exchangeCopies_left, exchangeCopies_right hij,
      exchange_exchange]
  rw [exchangeCopies_of_ne hi hj, exchangeCopies_of_ne hi hj]

/-- The product of the weights of all copies is the same after the exchange of two of them. -/
theorem prod_exchangeCopies {i j : κ} (hij : i ≠ j) (f : Flags E V C n)
    (x : κ → History E V C G K n) (φ : History E V C G K n → ℝ)
    (h : φ (exchange f (x i) (x j)) * φ (exchange f (x j) (x i)) = φ (x i) * φ (x j)) :
    ∏ a, φ (exchangeCopies i j f x a) = ∏ a, φ (x a) := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hj, ← mul_assoc, ← mul_assoc,
    exchangeCopies_left, exchangeCopies_right hij, h]
  congr 1
  refine prod_congr rfl fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := mem_erase.1 ha
  rw [exchangeCopies_of_ne (mem_erase.1 h2).1 h1]

/-- **A rule for the exchange**: for some families of valid histories two copies and flags, such
that the exchange gives valid histories with the same values at the end and with the values at the
beginning exchanged, and the rule makes the same choice afterwards. -/
def IsRule (𝓛 : Lines E V G K) (sat : C → (E → G) → Prop)
    (r : (κ → History E V C G K n) → Option (κ × κ × Flags E V C n)) : Prop :=
  ∀ x i j f, (∀ a, Valid 𝓛 sat (x a)) → r x = some (i, j, f) → i ≠ j ∧ (∀ e, f.start e = true) ∧
    (Valid 𝓛 sat (exchange f (x i) (x j)) ∧ Valid 𝓛 sat (exchange f (x j) (x i))) ∧
    ((fun e ↦ val 𝓛 (exchange f (x i) (x j)) e n) = (fun e ↦ val 𝓛 (x i) e n) ∧
      (fun e ↦ val 𝓛 (exchange f (x j) (x i)) e n) = fun e ↦ val 𝓛 (x j) e n) ∧
    r (exchangeCopies i j f x) = some (i, j, f)

/-- The family after the exchange that the rule chooses. -/
def applyRule (r : (κ → History E V C G K n) → Option (κ × κ × Flags E V C n))
    (x : κ → History E V C G K n) : κ → History E V C G K n :=
  match r x with
  | none => x
  | some (i, j, f) => exchangeCopies i j f x

variable {𝓛 : Lines E V G K} {sat : C → (E → G) → Prop} {w : Factors E V C G K n}
  {r : (κ → History E V C G K n) → Option (κ × κ × Flags E V C n)}

/-- The mean of `F₀ F₁` changes its sign under the exchange. -/
theorem IsRule.term_eq (hr : IsRule 𝓛 sat r) {F₀ F₁ : (κ → E → G) → ℝ}
    (hF : ∀ i j, i ≠ j → ∀ g, F₀ (g ∘ Equiv.swap i j) = -F₀ g) {x : κ → History E V C G K n}
    (hx : ∀ a, Valid 𝓛 sat (x a)) {i j : κ} {f : Flags E V C n} (h : r x = some (i, j, f)) :
    (∏ a, weight 𝓛 sat w (exchangeCopies i j f x a)) *
      (F₀ (fun a ↦ (exchangeCopies i j f x a).start) *
        F₁ fun a e ↦ val 𝓛 (exchangeCopies i j f x a) e n) =
      -((∏ a, weight 𝓛 sat w (x a)) *
        (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e n)) := by
  obtain ⟨hij, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, -⟩ := hr x i j f hx h
  have e1 : (fun a ↦ (exchangeCopies i j f x a).start) =
      (fun a ↦ (x a).start) ∘ Equiv.swap i j := funext fun a ↦ by
    by_cases hi : a = i
    · subst hi
      rw [exchangeCopies_left, Function.comp_apply, Equiv.swap_apply_left]
      funext e
      simp [exchange, h1]
    by_cases hj : a = j
    · subst hj
      rw [exchangeCopies_right hij, Function.comp_apply, Equiv.swap_apply_right]
      funext e
      simp [exchange, h1]
    rw [exchangeCopies_of_ne hi hj, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
  have e2 : (fun a e ↦ val 𝓛 (exchangeCopies i j f x a) e n) = fun a e ↦ val 𝓛 (x a) e n :=
    funext fun a ↦ by
      by_cases hi : a = i
      · subst hi
        rw [exchangeCopies_left, h4]
      by_cases hj : a = j
      · subst hj
        rw [exchangeCopies_right hij, h5]
      rw [exchangeCopies_of_ne hi hj]
  have e3 := prod_exchangeCopies hij f x (weight 𝓛 sat w) (by
    simp only [weight, ite_eq_left h2, ite_eq_left h3, ite_eq_left (hx _), w.prod_exchange])
  rw [e1, e2, e3, hF i j hij]
  ring

/-- **The families for which the rule makes a choice contribute nothing.** -/
theorem sum_rule_eq_zero (hr : IsRule 𝓛 sat r) {F₀ F₁ : (κ → E → G) → ℝ}
    (hF : ∀ i j, i ≠ j → ∀ g, F₀ (g ∘ Equiv.swap i j) = -F₀ g) :
    ∑ x : κ → History E V C G K n with (r x).isSome, (∏ a, weight 𝓛 sat w (x a)) *
      (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e n) = 0 := by
  classical
  set Φ : (κ → History E V C G K n) → ℝ := fun x ↦ (∏ a, weight 𝓛 sat w (x a)) *
    (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e n) with hΦ
  have hzero : ∀ x, ¬ (∀ a, Valid 𝓛 sat (x a)) → Φ x = 0 := fun x hx ↦ by
    push Not at hx
    obtain ⟨a, ha⟩ := hx
    simp only [hΦ]
    rw [prod_eq_zero (mem_univ a) (ite_eq_right ha), zero_mul]
  have hsub : ∑ x : κ → History E V C G K n with (r x).isSome, Φ x =
      ∑ x : κ → History E V C G K n with (r x).isSome ∧ ∀ a, Valid 𝓛 sat (x a), Φ x := by
    rw [← filter_filter]
    refine (sum_filter_of_ne fun x _ hx ↦ ?_).symm
    by_contra h
    exact hx (hzero x h)
  rw [hsub]
  have key : ∀ x ∈ univ.filter fun x : κ → History E V C G K n ↦
      (r x).isSome ∧ ∀ a, Valid 𝓛 sat (x a), ∃ i j f, r x = some (i, j, f) ∧
        applyRule r x = exchangeCopies i j f x := fun x hx ↦ by
    obtain ⟨⟨i, j, f⟩, h⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hx).2.1
    exact ⟨i, j, f, h, by simp only [applyRule, h]⟩
  have hneg : ∀ x ∈ univ.filter fun x : κ → History E V C G K n ↦
      (r x).isSome ∧ ∀ a, Valid 𝓛 sat (x a), Φ (applyRule r x) = -Φ x := fun x hx ↦ by
    obtain ⟨i, j, f, h, h1⟩ := key x hx
    rw [h1]
    exact hr.term_eq hF (mem_filter.1 hx).2.2 h
  refine sum_involution (fun x _ ↦ applyRule r x) (fun x hx ↦ by rw [hneg x hx, add_neg_cancel])
    (fun x hx h0 h1 ↦ h0 ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h2 := hneg x hx
    rw [h1] at h2
    linarith
  · obtain ⟨i, j, f, h, h1⟩ := key x hx
    obtain ⟨hij, -, ⟨h2, h3⟩, -, h4⟩ := hr x i j f (mem_filter.1 hx).2.2 h
    refine mem_filter.2 ⟨mem_univ _, by rw [h1, h4]; rfl, fun a ↦ ?_⟩
    rw [h1]
    by_cases hi : a = i
    · rwa [hi, exchangeCopies_left]
    by_cases hj : a = j
    · rwa [hj, exchangeCopies_right hij]
    rw [exchangeCopies_of_ne hi hj]
    exact (mem_filter.1 hx).2.2 a
  · obtain ⟨i, j, f, h, h1⟩ := key x hx
    obtain ⟨hij, -, -, -, h4⟩ := hr x i j f (mem_filter.1 hx).2.2 h
    have h5 : applyRule r (exchangeCopies i j f x) =
        exchangeCopies i j f (exchangeCopies i j f x) := by simp only [applyRule, h4]
    rw [h1, h5, exchangeCopies_exchangeCopies hij]

/-- **The mean of `F₀ F₁`** is at most its largest value times the weight of the families for which
the rule makes no choice. -/
theorem abs_sum_le (hr : IsRule 𝓛 sat r) (hw : ∀ h : History E V C G K n, 0 ≤ weight 𝓛 sat w h)
    {F₀ F₁ : (κ → E → G) → ℝ} (hF : ∀ i j, i ≠ j → ∀ g, F₀ (g ∘ Equiv.swap i j) = -F₀ g)
    {M : ℝ} (hM : ∀ g g', |F₀ g * F₁ g'| ≤ M) :
    |∑ x : κ → History E V C G K n, (∏ a, weight 𝓛 sat w (x a)) *
      (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e n)| ≤
      M * ∑ x : κ → History E V C G K n with ¬ (r x).isSome, ∏ a, weight 𝓛 sat w (x a) := by
  rw [← sum_filter_add_sum_filter_not univ fun x ↦ (r x).isSome, sum_rule_eq_zero hr hF, zero_add,
    mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  have h1 : 0 ≤ ∏ a, weight 𝓛 sat w (x a) := prod_nonneg fun a _ ↦ hw (x a)
  rw [abs_mul, abs_of_nonneg h1, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ _) h1

end Copies

/-! ### The values at the end -/

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] in
/-- The values at the end are kept, if the last step is outside of the clean part and its flags are
false. -/
theorem Fits.val_end {𝓛 : Lines E V G K} {supp : C → Set E} {o : G} {m : ℕ}
    {f : Flags E V C (m + 1)} {clean fixed : E → Fin (m + 1) → Prop}
    {h k : History E V C G K (m + 1)} (H : Fits 𝓛 supp o f clean fixed h k)
    (h1 : ∀ e, ¬ clean e (Fin.last m)) (h2 : ∀ e, f.new e (Fin.last m) = false) :
    (fun e ↦ val 𝓛 (exchange f h k) e (m + 1)) = fun e ↦ val 𝓛 h e (m + 1) := funext fun e ↦ by
  have h3 := H.val_exchange e (Fin.last m) (h1 e)
  rwa [h2] at h3

end LGT.EventHistory

end
