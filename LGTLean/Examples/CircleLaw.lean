/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryPressure
import LGTLean.Net.VariableRates

/-!
# Closed histories of variables with any positive weight

`V` is a finite set of variables with values in a finite set `X`. A closed history gives to each of
them a value at each of the times `ℤ/(L r)`, `L = 2 ℓ`. Its weight `LGT.CircleLaw.law` is the
product over the steps of `∏_e (z e + 1{the value of e does not change})` and a positive function
`W` of the configuration.

* `LGT.CircleLaw.sum_event_two_le`: the correlation of an event at two times decreases with their
  distance, up to a slab of `r` steps.
* `LGT.CircleLaw.event_not_le_two`: so if for a family of events the pair "one happens at a time
  and another one does not at another time" has at most the weight `K` at the beginnings of slabs,
  it has at most `2 K` at all times.
* `LGT.CircleLaw.sum_density_le`: then the density `y` of the events in space and time satisfies
  `Σ law · y (1 - y) ≤ 2 K`.
* `LGT.CircleLaw.eventually_log_sum`: for short steps the logarithm of the total weight is `L l`, up
  to an error that does not depend on `r`, with `l` the eigenvalue of
  `Σ_e a e P_e + U` that has a positive eigenvector (`LGT.VariableRates.op`).

For links with one rate and the weight of the flat plaquettes these are the statements of
`LGTLean/Examples/HistoryTwoTimes.lean` and `LGTLean/Examples/HistoryPressure.lean`, which are
older.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.CircleLaw

open HistoryCells

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  [DecidableEq X]

/-- The configuration at a time. -/
def conf (g : V × ZMod (2 * ℓ * r) → X) (t : ZMod (2 * ℓ * r)) (e : V) : X := g (e, t)

/-- **The weight of a closed history.** -/
def law (z : V → ℝ) (W : (V → X) → ℝ) (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  ∏ t, ((∏ e, (z e + if conf g (t + 1) e = conf g t e then 1 else 0)) * W (conf g t))

/-! ### The matrix of a step -/

/-- The factor of the variables for one step. -/
def rateMatrix (X : Type*) [DecidableEq X] (z : V → ℝ) : Matrix (V → X) (V → X) ℝ :=
  .of fun h h' ↦ ∏ e, (z e + if h' e = h e then 1 else 0)

theorem rateMatrix_mul (z z' : V → ℝ) : rateMatrix X z * rateMatrix X z' =
    rateMatrix X fun e ↦ z e + z' e + Fintype.card X * z e * z' e := by
  ext h h'
  rw [Matrix.mul_apply]
  simp only [rateMatrix, Matrix.of_apply, ← prod_mul_distrib]
  have h1 := (prod_univ_sum (fun _ : V ↦ (univ : Finset X))
    fun e a ↦ (z e + if a = h e then 1 else 0) * (z' e + if h' e = a then 1 else 0)).symm
  rw [Fintype.piFinset_univ] at h1
  rw [h1]
  refine prod_congr rfl fun e _ ↦ ?_
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq', sum_ite_eq, sum_const, card_univ, nsmul_eq_mul, mem_univ, ite_true]
  ring

theorem rateMatrix_isHermitian (z : V → ℝ) : (rateMatrix X z).IsHermitian := by
  ext h h'
  rw [Matrix.conjTranspose_apply, star_trivial]
  exact prod_congr rfl fun e _ ↦ by simp only [@eq_comm X (h e)]

theorem rateMatrix_posSemidef [Nonempty X] {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) :
    (rateMatrix X z).PosSemidef := by
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set y : V → ℝ := fun e ↦ (√(1 + q * z e) - 1) / q with hy
  have h1 : (fun e ↦ y e + y e + q * y e * y e) = z := by
    funext e
    have h2 : √(1 + q * z e) ^ 2 = 1 + q * z e := Real.sq_sqrt (by have := hz e; positivity)
    rw [hy]
    field_simp
    linear_combination h2
  rw [← h1, ← rateMatrix_mul]
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (rateMatrix X y)
  rwa [(rateMatrix_isHermitian y).eq] at h2

/-- The matrix of a step. -/
def stepMatrix (z : V → ℝ) (W : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  Matrix.diagonal W * rateMatrix X z

/-- The symmetric matrix of a step. -/
def symStep (z : V → ℝ) (W : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  Matrix.diagonal (fun h ↦ √(W h)) * rateMatrix X z * Matrix.diagonal fun h ↦ √(W h)

theorem symStep_posSemidef [Nonempty X] {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) (W : (V → X) → ℝ) :
    (symStep z W).PosSemidef := by
  have h1 := (rateMatrix_posSemidef (X := X) hz).mul_mul_conjTranspose_same
    (Matrix.diagonal fun h ↦ √(W h))
  rwa [Matrix.diagonal_conjTranspose, star_trivial] at h1

theorem symStep_nonneg {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) (W : (V → X) → ℝ) (h h' : V → X) :
    0 ≤ symStep z W h h' := by
  rw [symStep, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun e _ ↦ ?_))
    (Real.sqrt_nonneg _)
  have := hz e
  split_ifs <;> linarith

variable {z : V → ℝ} {W : (V → X) → ℝ}

theorem stepMatrix_pow_mul (hW : ∀ h, 0 < W h) (z : V → ℝ) (m : ℕ) :
    stepMatrix z W ^ m * Matrix.diagonal (fun h ↦ √(W h)) =
      Matrix.diagonal (fun h ↦ √(W h)) * symStep z W ^ m := by
  set β : Matrix (V → X) (V → X) ℝ := Matrix.diagonal fun h ↦ √(W h) with hβ
  have h1 : stepMatrix z W * β = β * symStep z W := by
    have h2 : Matrix.diagonal W = β * β := by
      rw [hβ, Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      exact (Real.mul_self_sqrt (hW h).le).symm
    simp only [stepMatrix, symStep, h2, ← hβ, Matrix.mul_assoc]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
      ← pow_succ']

/-- The trace with two diagonal matrices, by the symmetric matrix. -/
theorem trace_stepMatrix_eq (hW : ∀ h, 0 < W h) (z : V → ℝ) (f f' : (V → X) → ℝ) (m k : ℕ) :
    (Matrix.diagonal f * stepMatrix z W ^ m * Matrix.diagonal f' * stepMatrix z W ^ k).trace =
    (Matrix.diagonal f * symStep z W ^ m * Matrix.diagonal f' * symStep z W ^ k).trace := by
  set β : Matrix (V → X) (V → X) ℝ := Matrix.diagonal fun h ↦ √(W h) with hβ
  set γ : Matrix (V → X) (V → X) ℝ := Matrix.diagonal fun h ↦ (√(W h))⁻¹ with hγ
  have hs : ∀ h, √(W h) ≠ 0 := fun h ↦ (Real.sqrt_pos.2 (hW h)).ne'
  have h1 : β * γ = 1 := by
    rw [hβ, hγ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext h
    exact mul_inv_cancel₀ (hs h)
  have h2 : γ * β = 1 := by
    rw [hβ, hγ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext h
    exact inv_mul_cancel₀ (hs h)
  have h3 : ∀ m, stepMatrix z W ^ m = β * symStep z W ^ m * γ := fun m ↦ by
    rw [← stepMatrix_pow_mul hW, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h4 : ∀ f : (V → X) → ℝ, γ * Matrix.diagonal f * β = Matrix.diagonal f := fun f ↦ by
    have h5 : γ * Matrix.diagonal f = Matrix.diagonal f * γ := by
      rw [hγ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      exact mul_comm _ _
    rw [h5, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [h3, h3]
  calc _ = (Matrix.diagonal f * β * symStep z W ^ m * (γ * Matrix.diagonal f' * β) *
        symStep z W ^ k * γ).trace := by simp only [Matrix.mul_assoc]
    _ = ((γ * Matrix.diagonal f * β) * symStep z W ^ m * Matrix.diagonal f' *
        symStep z W ^ k).trace := by
        rw [h4, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]

/-! ### Histories as paths of configurations -/

/-- The histories as closed paths of configurations. -/
def pathEquiv : (V × ZMod (2 * ℓ * r) → X) ≃ (ZMod (2 * ℓ * r) → V → X) where
  toFun g t := conf g t
  invFun h i := h i.2 i.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem law_eq_prod (z : V → ℝ) (W : (V → X) → ℝ) (g : V × ZMod (2 * ℓ * r) → X) :
    law z W g = ∏ t, stepMatrix z W (conf g t) (conf g (t + 1)) := by
  rw [law]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [stepMatrix, Matrix.diagonal_mul, mul_comm]
  rfl

theorem law_nonneg (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) (g : V × ZMod (2 * ℓ * r) → X) :
    0 ≤ law z W g := prod_nonneg fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ by
  have := hz e
  split_ifs <;> linarith) (hW _).le

/-- **The correlation of two functions at two times.** -/
theorem sum_law_two (hW : ∀ h, 0 < W h) (z : V → ℝ) (f f' : (V → X) → ℝ) {m : ℕ}
    (hm0 : 0 < m) (hm : m < 2 * ℓ * r) :
    ∑ g : V × ZMod (2 * ℓ * r) → X,
        law z W g * (f (conf g 0) * f' (conf g (m : ZMod (2 * ℓ * r)))) =
      (Matrix.diagonal f * symStep z W ^ m * Matrix.diagonal f' *
        symStep z W ^ (2 * ℓ * r - m)).trace := by
  rw [← trace_stepMatrix_eq hW, ← TwoTimes.sum_circle_eq_trace _ _ _ hm0 hm]
  refine Fintype.sum_equiv pathEquiv _ _ fun g ↦ ?_
  rw [law_eq_prod, mul_comm]
  rfl

open scoped Classical in
/-- **The correlation of one event at two times decreases with the time.** -/
theorem sum_event_two_le [Nonempty X] (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) (Q : (V → X) → Prop)
    {m : ℕ} (hm : m ≤ r) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (if Q (conf g 0) ∧
        Q (conf g (r : ZMod (2 * ℓ * r))) then 1 else 0) ≤
      ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (if Q (conf g 0) ∧
        Q (conf g (m : ZMod (2 * ℓ * r))) then 1 else 0) := by
  set f : (V → X) → ℝ := fun h ↦ if Q h then 1 else 0 with hf
  have hff : ∀ h h' : V → X, (if Q h ∧ Q h' then (1 : ℝ) else 0) = f h * f h' :=
    fun h h' ↦ by
      by_cases h1 : Q h <;> by_cases h2 : Q h' <;> simp [hf, h1, h2]
  have hr0 : 0 < r := NeZero.pos r
  have hrR := r_lt (ℓ := ℓ) (r := r)
  have hR := two_r_le (ℓ := ℓ) (r := r)
  simp only [hff]
  have hQ : (Matrix.diagonal f).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose, star_trivial]
  have h1 := TwoTimes.trace_le (symStep_posSemidef hz W) hQ hm (R := 2 * ℓ * r) (by omega)
  rw [sum_law_two hW z f f hr0 hrR]
  refine h1.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- the same time
    have h2 := sum_law_two (ℓ := ℓ) (r := r) hW z f (fun _ ↦ 1) (m := 1) one_pos (by omega)
    have h3 : (Matrix.diagonal fun _ : V → X ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    have h4 : Matrix.diagonal f * Matrix.diagonal f = Matrix.diagonal f := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      simp only [hf]
      split_ifs <;> simp
    rw [pow_zero, Matrix.mul_one, h4, Nat.sub_zero]
    rw [h3, Matrix.mul_one, Matrix.mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)] at h2
    rw [← h2]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Nat.cast_zero]
    congr 1
    simp only [hf]
    split_ifs <;> simp
  · exact (sum_law_two hW z f f hm0 (hm.trans_lt hrR)).symm

/-- The histories shifted in time. -/
def shift (s : ZMod (2 * ℓ * r)) : (V × ZMod (2 * ℓ * r) → X) ≃ (V × ZMod (2 * ℓ * r) → X) where
  toFun g i := g (i.1, i.2 + s)
  invFun g i := g (i.1, i.2 - s)
  left_inv g := by simp
  right_inv g := by simp

theorem conf_shift (s t : ZMod (2 * ℓ * r)) (g : V × ZMod (2 * ℓ * r) → X) :
    conf (shift s g) t = conf g (t + s) := rfl

theorem law_shift (z : V → ℝ) (W : (V → X) → ℝ) (s : ZMod (2 * ℓ * r))
    (g : V × ZMod (2 * ℓ * r) → X) : law z W (shift s g) = law z W g := by
  rw [law_eq_prod, law_eq_prod]
  refine Fintype.prod_equiv (Equiv.addRight s) _ _ fun t ↦ ?_
  rw [conf_shift, conf_shift, add_right_comm]
  rfl

/-- **The law is invariant under shifts of the time.** -/
theorem eventWeight_shift (z : V → ℝ) (W : (V → X) → ℝ) (Q : (V → X) → (V → X) → Prop)
    (s t : ZMod (2 * ℓ * r)) :
    eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X | Q (conf g s) (conf g t)} =
      eventWeight (law z W) {g | Q (conf g 0) (conf g (t - s))} := by
  classical
  rw [eventWeight, eventWeight]
  refine Fintype.sum_equiv (shift s) _ _ fun g ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, conf_shift, law_shift, zero_add,
    sub_add_cancel]

/-- One event at two times. -/
theorem eventWeight_and_not (z : V → ℝ) (W : (V → X) → ℝ) (Q : (V → X) → Prop)
    (t : ZMod (2 * ℓ * r)) :
    eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X | Q (conf g 0) ∧ ¬ Q (conf g t)} =
      eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X | Q (conf g 0)} -
        eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X | Q (conf g 0) ∧ Q (conf g t)} := by
  classical
  rw [eventWeight, eventWeight, eventWeight, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : Q (conf g 0) <;> by_cases h2 : Q (conf g t) <;> simp [h1, h2]

/-- **From the beginnings of the slabs to all times**, for a family of events. -/
theorem event_not_le_two [Nonempty X] {ι : Type*} {K : ℝ} (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h)
    (Q : ι → (V → X) → Prop)
    (h : ∀ (i i' : ι) (n n' : ZMod (2 * ℓ)),
      eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X |
        Q i (conf g (slabStart ℓ r n)) ∧ ¬ Q i' (conf g (slabStart ℓ r n'))} ≤ K)
    (i i' : ι) (s s' : ZMod (2 * ℓ * r)) :
    eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X |
      Q i (conf g s) ∧ ¬ Q i' (conf g s')} ≤ 2 * K := by
  classical
  have hρ : ∀ g : V × ZMod (2 * ℓ * r) → X, 0 ≤ law z W g := law_nonneg hz hW
  rw [eventWeight_shift z W (fun h h' ↦ Q i h ∧ ¬ Q i' h') s s']
  obtain ⟨n, j, hj, hn⟩ := exists_slab (s' - s)
  rw [hn]
  have h1 := h i i' 0 n
  simp only [map_zero] at h1
  -- one event within a slab
  have h2 : eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X |
      Q i' (conf g (slabStart ℓ r n)) ∧ ¬ Q i' (conf g (slabStart ℓ r n + (j : ℕ)))} ≤ K := by
    rw [eventWeight_shift z W (fun h h' ↦ Q i' h ∧ ¬ Q i' h'), add_sub_cancel_left,
      eventWeight_and_not]
    have h3 := h i' i' 0 1
    simp only [map_zero, slabStart_one] at h3
    rw [eventWeight_and_not] at h3
    have h4 := sum_event_two_le (ℓ := ℓ) (r := r) hz hW (Q i') hj.le
    have h5 : ∀ t : ZMod (2 * ℓ * r), eventWeight (law z W)
        {g : V × ZMod (2 * ℓ * r) → X | Q i' (conf g 0) ∧ Q i' (conf g t)} =
          ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g *
            (if Q i' (conf g 0) ∧ Q i' (conf g t) then 1 else 0) := fun t ↦ by
      rw [eventWeight]
      refine sum_congr rfl fun g _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rw [h5] at h3 ⊢
    linarith
  calc _ ≤ eventWeight (law z W)
        ({g : V × ZMod (2 * ℓ * r) → X | Q i (conf g 0) ∧ ¬ Q i' (conf g (slabStart ℓ r n))} ∪
          {g | Q i' (conf g (slabStart ℓ r n)) ∧
            ¬ Q i' (conf g (slabStart ℓ r n + (j : ℕ)))}) := by
        refine eventWeight_mono hρ fun g hg ↦ ?_
        by_cases h3 : Q i' (conf g (slabStart ℓ r n))
        · exact .inr ⟨h3, hg.2⟩
        · exact .inl ⟨hg.1, h3⟩
    _ ≤ _ := (eventWeight_union_le hρ _ _).trans (by linarith)

/-! ### The density -/

section Density

variable {ι : Type*} [Fintype ι] (Q : ι → (V → X) → Prop)

open scoped Classical in
/-- The density of the events in space and time. -/
def density (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  (∑ b : ZMod (2 * ℓ * r) × ι, if Q b.2 (conf g b.1) then 1 else 0) /
    Fintype.card (ZMod (2 * ℓ * r) × ι)

theorem density_mem (g : V × ZMod (2 * ℓ * r) → X) : density Q g ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  refine (sum_le_sum fun b _ ↦ (by split_ifs <;> norm_num :
    (if Q b.2 (conf g b.1) then (1 : ℝ) else 0) ≤ 1)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- **The density is nearly zero or nearly one.** -/
theorem sum_density_le [Nonempty ι] {K : ℝ}
    (h : ∀ (i i' : ι) (s s' : ZMod (2 * ℓ * r)),
      eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X |
        Q i (conf g s) ∧ ¬ Q i' (conf g s')} ≤ K) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (density Q g * (1 - density Q g)) ≤ K := by
  classical
  set B := ZMod (2 * ℓ * r) × ι with hB
  set n : ℝ := (Fintype.card B : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set f : (V × ZMod (2 * ℓ * r) → X) → B → ℝ := fun g b ↦ if Q b.2 (conf g b.1) then 1 else 0
    with hf
  have h1 : ∀ g, density Q g = (∑ b, f g b) / n := fun g ↦ by
    unfold density
    congr!
  have h2 : ∀ g, 1 - density Q g = (∑ b, (1 - f g b)) / n := fun g ↦ by
    rw [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hn, sub_div,
      div_self hn0.ne']
  have h3 : ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (density Q g * (1 - density Q g)) =
      (∑ b, ∑ b', ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (f g b * (1 - f g b'))) /
        n ^ 2 := by
    rw [eq_div_iff (by positivity), sum_mul]
    have h4 : ∀ g : V × ZMod (2 * ℓ * r) → X, law z W g * (density Q g * (1 - density Q g)) *
        n ^ 2 = ∑ b, ∑ b', law z W g * (f g b * (1 - f g b')) := fun g ↦ by
      rw [h2, h1]
      simp only [← mul_sum, ← sum_mul]
      field_simp
    rw [sum_congr rfl fun g _ ↦ h4 g, sum_comm]
    exact sum_congr rfl fun b _ ↦ sum_comm
  rw [h3, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _b : B, ∑ _b' : B, K := by
        refine sum_le_sum fun b _ ↦ sum_le_sum fun b' _ ↦ le_trans (le_of_eq ?_)
          (h b.2 b'.2 b.1 b'.1)
        rw [eventWeight]
        refine sum_congr rfl fun g _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hf]
        by_cases h5 : Q b.2 (conf g b.1) <;> by_cases h6 : Q b'.2 (conf g b'.1) <;>
          simp [h5, h6]
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← hn]
        ring

end Density

/-! ### The rate of the total weight -/

/-- The total weight of the histories as a trace. -/
theorem sum_law_eq_trace (hW : ∀ h, 0 < W h) (z : V → ℝ) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g = (symStep z W ^ (2 * ℓ * r)).trace := by
  have hR : 1 < 2 * ℓ * r := by
    have h1 := NeZero.pos ℓ
    have h2 := NeZero.pos r
    nlinarith
  have h1 := sum_law_two (ℓ := ℓ) (r := r) hW z (fun _ ↦ 1) (fun _ ↦ 1) one_pos hR
  have h3 : (Matrix.diagonal fun _ : V → X ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  rw [h3, Matrix.one_mul, Matrix.mul_one, ← pow_add, Nat.add_sub_cancel' hR.le] at h1
  rw [← h1]
  simp

/-- The matrix of a step is a step of the operator `Σ_e a e P_e + U`. -/
theorem symStep_mulVec {a : V → ℝ} {U : (V → X) → ℝ} {s : ℝ} (φ : (V → X) → ℝ) (h : V → X) :
    (symStep (fun e ↦ s * (a e / Fintype.card X)) fun h ↦ Real.exp (s * U h)).mulVec
      (fun h' ↦ (√(Real.exp (s * U h')))⁻¹ * φ h') h =
        (√(Real.exp (s * U h)))⁻¹ * VariableRates.step a U s φ h := by
  have hs : ∀ h, √(Real.exp (s * U h)) ≠ 0 := fun h ↦ (Real.sqrt_pos.2 (Real.exp_pos _)).ne'
  have h1 : Real.exp (s * U h) = √(Real.exp (s * U h)) * √(Real.exp (s * U h)) :=
    (Real.mul_self_sqrt (Real.exp_pos _).le).symm
  have h3 : ∀ y, (√(Real.exp (s * U h)))⁻¹ * (Real.exp (s * U h) * y) =
      √(Real.exp (s * U h)) * y := fun y ↦ by
    rw [← mul_assoc, (inv_mul_eq_iff_eq_mul₀ (hs h)).2 h1]
  rw [VariableRates.step, h3, Matrix.mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun h' _ ↦ ?_
  rw [symStep, Matrix.mul_diagonal, Matrix.diagonal_mul, rateMatrix, Matrix.of_apply]
  have h2 := hs h'
  field_simp

/-- **The rate of the total weight at a fixed size**, for short steps. -/
theorem eventually_log_sum [Nonempty X] {a : V → ℝ} (ha : ∀ e, 0 ≤ a e) {U : (V → X) → ℝ}
    {l ε : ℝ} {φ : (V → X) → ℝ} (hφ : VariableRates.IsTop a U l φ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], |Real.log (∑ g : V × ZMod (2 * ℓ * r) → X,
      law (fun e ↦ (r : ℝ)⁻¹ * (a e / Fintype.card X)) (fun h ↦ Real.exp ((r : ℝ)⁻¹ * U h)) g) -
        2 * ℓ * l| ≤ ε + Real.log (Fintype.card (V → X)) := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
  set ε' := ε / (2 * ℓ) with hε'
  have h0 : 0 < ε' := by positivity
  have h1 := (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (VariableRates.eventually_step hφ h0)
  filter_upwards [h1, eventually_gt_atTop 0] with r h2 hr _
  simp only [comp_apply] at h2
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set s := (r : ℝ)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hr0
  have hz : ∀ e, 0 ≤ s * (a e / Fintype.card X) := fun e ↦ by have := ha e; positivity
  have hW : ∀ h, 0 < Real.exp (s * U h) := fun h ↦ Real.exp_pos _
  rw [sum_law_eq_trace hW]
  set S := symStep (fun e ↦ s * (a e / Fintype.card X)) fun h ↦ Real.exp (s * U h) with hS
  set Φ : (V → X) → ℝ := fun h' ↦ (√(Real.exp (s * U h')))⁻¹ * φ h' with hΦ
  have hsq : ∀ h, 0 < (√(Real.exp (s * U h)))⁻¹ := fun h ↦ inv_pos.2 (Real.sqrt_pos.2 (hW h))
  have hΦ0 : ∀ h, 0 < Φ h := fun h ↦ mul_pos (hsq h) (hφ.pos h)
  have hc : (0 : ℝ) < Fintype.card (V → X) := Nat.cast_pos.2 Fintype.card_pos
  have hexp : ∀ y : ℝ, Real.exp (s * y) ^ (2 * ℓ * r) = Real.exp (2 * ℓ * y) := fun y ↦ by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    rw [hs]
    field_simp
  have h3 := PositiveEigenvector.trace_pow_le (S := S) (Φ := Φ)
    (ρ := Real.exp (s * (l + ε'))) (symStep_nonneg hz _) hΦ0 (Real.exp_pos _).le
    (fun h ↦ by
      rw [hΦ, hS, symStep_mulVec, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 h).2 (hsq h).le) (2 * ℓ * r)
  have h4 := PositiveEigenvector.le_trace_pow (S := S) (Φ := Φ)
    (ρ := Real.exp (s * (l - ε'))) (symStep_nonneg hz _) (symStep_posSemidef hz _)
    hΦ0 (Real.exp_pos _).le
    (fun h ↦ by
      rw [hΦ, hS, symStep_mulVec, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 h).1 (hsq h).le) (2 * ℓ * r)
  rw [hexp] at h3 h4
  have ht : 0 < (S ^ (2 * ℓ * r)).trace :=
    (mul_pos_iff_of_pos_left hc).1 ((Real.exp_pos _).trans_le h4)
  have h5 := Real.log_le_log ht h3
  have h6 := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  rw [Real.log_mul hc.ne' ht.ne', Real.log_exp] at h6
  have h7 : 2 * ℓ * ε' = ε := by rw [hε']; field_simp
  rw [abs_le]
  constructor <;> nlinarith

end LGT.CircleLaw

end
