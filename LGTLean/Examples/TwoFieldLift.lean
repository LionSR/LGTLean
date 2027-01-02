/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterTwoKinds
import LGTLean.Examples.UnitaryGauge
import LGTLean.Models.PureGauge.TwoFieldHistory
import LGTLean.Net.HistoryPaths

/-!
# The histories of the theory in two fields, with matter variables

For a finite group `G` on the `L × L` torus, `L = 2 ℓ`, a history of events
(`LGT.EventHistory.History`, `LGT.GroupElement.twoFieldRates`) consists of renewals of the links,
gauge transformations at the vertices, and marks. Write the links as `u_e = φ_x⁻¹ g_e φ_y`
(`LGT.MatterCells.dress`), with `φ = 1` at the beginning. A gauge transformation at a vertex changes
`φ` there, and a renewal changes `g_e`. So the history gives a path of the links `g` and the matter
variables `φ` in which every variable changes alone (`LGT.MatterCells.liftStep`,
`LGT.MatterCells.eventPath`).

* `LGT.MatterCells.sum_step`: the weights of the steps from one configuration to another one add up
  to the product of the factors of the variables and of the constraints.
* `LGT.MatterCells.sum_weight_le_closed`: **the sum of the weights of the histories with `n` steps,
  with a nonnegative function `Φ` of the path, is at most `c⁻¹` times the sum over the closed
  histories with `k` more steps**, with `c` the product over the variables of `k` times the rate.
  If `k` is proportional to the number of the steps in a slab, then `c` does not depend on the
  length of the steps.
-/

open Finset Function Matrix

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard EventHistory

/-! ### A sum over families -/

/-- A sum over the families of arguments of functions `T i`, as a sum over the families of their
values. -/
theorem sum_family {I O Y : Type*} [Fintype I] [DecidableEq I] [Fintype O] [Fintype Y]
    [DecidableEq Y] (T : I → O → Y) (w : I → O → ℝ) (H : (I → Y) → ℝ) :
    ∑ n : I → O, (∏ i, w i (n i)) * H (fun i ↦ T i (n i)) =
      ∑ y : I → Y, (∏ i, ∑ o, if T i o = y i then w i o else 0) * H y := by
  classical
  have h1 : ∀ y : I → Y, (∏ i, ∑ o, if T i o = y i then w i o else 0) =
      ∑ n : I → O, ∏ i, if T i (n i) = y i then w i (n i) else 0 := fun y ↦ by
    have h2 := prod_univ_sum (fun _ : I ↦ (univ : Finset O)) fun i o ↦
      if T i o = y i then w i o else 0
    rwa [Fintype.piFinset_univ] at h2
  simp only [h1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_eq_single (fun i ↦ T i (n i)) (fun y _ hy ↦ ?_) fun h ↦ (h (mem_univ _)).elim]
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi.symm), zero_mul]

/-! ### The steps with matter variables -/

section Step

variable {G : Type*} [Group G] {L : ℕ}

/-- The matter variables after the gauge transformations of a step. -/
def liftVertex (o : Option G) (φ : G) : G := φ * (o.getD 1)⁻¹

/-- The link `g_e` after a step, `a` and `b` the matter variables at its ends after the step. -/
def liftLink (o : Option G) (g a b : G) : G := o.elim g fun y ↦ a * y * b⁻¹

/-- **The configuration of links and matter variables after a step.** -/
def liftStep (s : Step ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G) (U : Var L → G) :
    Var L → G :=
  Sum.elim (fun e ↦ liftLink (s.2.1 e) (U (.inl e)) (liftVertex (s.1 e.1) (U (.inr e.1)))
    (liftVertex (s.1 (target e)) (U (.inr (target e))))) fun v ↦ liftVertex (s.1 v) (U (.inr v))

theorem gaugeLines_move (e : (ZMod L × ZMod L) × Bool) (r : ZMod L × ZMod L → Option G) (x : G) :
    (gaugeLines G (squareTorus L)).move e r x =
      (r e.1).getD 1 * x * ((r (target e)).getD 1)⁻¹ := by
  rw [← dst_eq]
  rfl

/-- The dressed links after a step. -/
theorem dress_liftStep (s : Step ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G)
    (U : Var L → G) : dress (liftStep s U) = s.next (gaugeLines G (squareTorus L)) (dress U) := by
  funext e
  rw [dress_apply, Step.next, dress_apply, gaugeLines_move]
  simp only [liftStep, Sum.elim_inl, Sum.elim_inr]
  cases s.2.1 e with
  | none => simp only [liftLink, Option.elim_none, liftVertex, Option.getD_none]; group
  | some y => simp only [liftLink, Option.elim_some, Option.getD_some]; group

/-- **The path of the links and the matter variables** of a history of events. -/
abbrev eventPath {n : ℕ}
    (h : History ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G n) :
    ℕ → Var L → G := EventHistory.path bare liftStep h

theorem sat_iff_dress (c : Con L) (U : Var L → G) :
    Sat c U ↔ twoFieldSat (squareTorus L) (squareTorusPlaquettes L) c (dress U) := by
  rcases c with p | e
  · exact flatAt_iff p U
  · exact aligned_iff e U

variable [Fintype G] [DecidableEq G]

theorem sum_liftVertex (y : ℝ) (φ φ' : G) :
    (∑ o : Option G, if liftVertex o φ = φ' then o.elim 1 (fun _ ↦ y) else 0) =
      y + if φ' = φ then 1 else 0 := by
  rw [Fintype.sum_option, add_comm]
  congr 1
  · have h1 : ∀ k : G, liftVertex (some k) φ = φ' ↔ k = φ'⁻¹ * φ := fun k ↦ by
      simp only [liftVertex, Option.getD_some]
      constructor
      · rintro rfl
        group
      · rintro rfl
        group
    simp [h1]
  · simp [liftVertex, eq_comm]

theorem sum_liftLink (x : ℝ) (g g' a b : G) :
    (∑ o : Option G, if liftLink o g a b = g' then o.elim 1 (fun _ ↦ x) else 0) =
      x + if g' = g then 1 else 0 := by
  rw [Fintype.sum_option, add_comm]
  congr 1
  · have h1 : ∀ k : G, liftLink (some k) g a b = g' ↔ k = a⁻¹ * g' * b := fun k ↦ by
      simp only [liftLink, Option.elim_some]
      constructor
      · rintro rfl
        group
      · rintro rfl
        group
    simp [h1]
  · exact ite_congr (propext eq_comm) (fun _ ↦ rfl) fun _ ↦ rfl

variable [NeZero L]

open scoped Classical in
/-- The sum of the weights of the steps between two configurations, for steps of the length `δ`. -/
def eventKernel (δ a b J h : ℝ) (U U' : Var L → G) : ℝ :=
  (∏ x, (rate (δ * (a * (Fintype.card G : ℝ)⁻¹)) (δ * (J * (Fintype.card G : ℝ)⁻¹)) x +
    if U' x = U x then 1 else 0)) *
      ∏ c : Con L, if Sat c U' then 1 + δ * Sum.elim (fun _ ↦ b) (fun _ ↦ h) c else 1

open scoped Classical in
/-- **The sum over the steps.** -/
theorem sum_step (δ a b J h : ℝ) (U : Var L → G) (f : (Var L → G) → ℝ) :
    (∑ s : Step ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G,
      if s.Valid (gaugeLines G (squareTorus L))
          (twoFieldSat (squareTorus L) (squareTorusPlaquettes L)) (dress U) then
        ((twoFieldRates G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) a b J
          h).factors δ).prod s * f (liftStep s U) else 0) =
      ∑ U', eventKernel δ a b J h U U' * f U' := by
  set ρ := (twoFieldRates G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) a b J
    h).factors δ with hρ
  set μ : Con L → ℝ := Sum.elim (fun _ ↦ b) (fun _ ↦ h) with hμ
  set x := δ * (a * (Fintype.card G : ℝ)⁻¹) with hx
  set y := δ * (J * (Fintype.card G : ℝ)⁻¹) with hy
  -- the marks
  have h1 : ∀ U' : Var L → G, (∑ k : Con L → Bool, if ∀ c, k c = true → Sat c U' then
      ∏ c, ρ.mark c (k c) else 0) = ∏ c, if Sat c U' then 1 + δ * μ c else 1 := fun U' ↦ by
    have h2 := prod_univ_sum (fun _ : Con L ↦ (univ : Finset Bool)) fun c k ↦
      if k = true → Sat c U' then ρ.mark c k else 0
    rw [Fintype.piFinset_univ] at h2
    have h3 : ∀ c, (∑ k : Bool, if k = true → Sat c U' then ρ.mark c k else 0) =
        if Sat c U' then 1 + δ * μ c else 1 := fun c ↦ by
      have h4 : ρ.mark c true = δ * μ c := rfl
      have h5 : ρ.mark c false = 1 := rfl
      rw [Fintype.sum_bool, h4, h5]
      by_cases h6 : Sat c U' <;> simp [h6, add_comm]
    simp only [h3] at h2
    rw [h2]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases h6 : ∀ c, k c = true → Sat c U'
    · rw [ite_eq_left h6]
      exact prod_congr rfl fun c _ ↦ (ite_eq_left (h6 c)).symm
    · rw [ite_eq_right h6]
      push Not at h6
      obtain ⟨c, h7, h8⟩ := h6
      exact (prod_eq_zero (mem_univ c) (ite_eq_right fun h9 ↦ h8 (h9 h7))).symm
  set F : (Var L → G) → ℝ := fun U' ↦ (∏ c, if Sat c U' then 1 + δ * μ c else 1) * f U' with hF
  -- the links for given matter variables
  have h2 : ∀ r : (ZMod L × ZMod L) → Option G, ∑ n : (ZMod L × ZMod L) × Bool → Option G,
      (∏ e, (n e).elim 1 fun _ ↦ x) * F (liftStep (r, n, fun _ ↦ false) U) =
      ∑ g' : (ZMod L × ZMod L) × Bool → G, (∏ e, (x + if g' e = U (.inl e) then 1 else 0)) *
        F (Sum.elim g' fun v ↦ liftVertex (r v) (U (.inr v))) := fun r ↦ by
    have h3 := sum_family (fun (e : (ZMod L × ZMod L) × Bool) (o : Option G) ↦ liftLink o
      (U (.inl e)) (liftVertex (r e.1) (U (.inr e.1)))
        (liftVertex (r (target e)) (U (.inr (target e))))) (fun _ o ↦ o.elim 1 fun _ ↦ x)
          fun g' ↦ F (Sum.elim g' fun v ↦ liftVertex (r v) (U (.inr v)))
    simp only [sum_liftLink] at h3
    exact h3
  have h4 := sum_family (fun (v : ZMod L × ZMod L) (o : Option G) ↦ liftVertex o (U (.inr v)))
    (fun _ o ↦ o.elim 1 fun _ ↦ y) fun φ' ↦ ∑ g' : (ZMod L × ZMod L) × Bool → G,
      (∏ e, (x + if g' e = U (.inl e) then 1 else 0)) * F (Sum.elim g' φ')
  simp only [sum_liftVertex] at h4
  calc _ = ∑ r : (ZMod L × ZMod L) → Option G, (∏ v, (r v).elim 1 fun _ ↦ y) *
        ∑ n : (ZMod L × ZMod L) × Bool → Option G, (∏ e, (n e).elim 1 fun _ ↦ x) *
          F (liftStep (r, n, fun _ ↦ false) U) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hF]
        dsimp only
        rw [← h1, sum_mul, mul_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have h5 : Step.Valid (gaugeLines G (squareTorus L))
            (twoFieldSat (squareTorus L) (squareTorusPlaquettes L)) (r, n, k) (dress U) ↔
              ∀ c, k c = true → Sat c (liftStep (r, n, fun _ ↦ false) U) :=
          forall_congr' fun c ↦ forall_congr' fun _ ↦ by
            rw [sat_iff_dress]
            exact (congrArg (twoFieldSat (squareTorus L) (squareTorusPlaquettes L) c)
              (dress_liftStep (r, n, k) U)).to_iff.symm
        have h6 : ρ.prod (r, n, k) = (∏ v, (r v).elim 1 fun _ ↦ y) *
            ((∏ e, (n e).elim 1 fun _ ↦ x) * ∏ c, ρ.mark c (k c)) := rfl
        rw [h6]
        by_cases h7 : ∀ c, k c = true → Sat c (liftStep (r, n, fun _ ↦ false) U)
        · rw [ite_eq_left (h5.2 h7), ite_eq_left h7]
          change _ * f (liftStep (r, n, fun _ ↦ false) U) = _
          ring
        · rw [ite_eq_right fun h8 ↦ h7 (h5.1 h8), ite_eq_right h7]
          ring
    _ = ∑ φ' : (ZMod L × ZMod L) → G, (∏ v, (y + if φ' v = U (.inr v) then 1 else 0)) *
          ∑ g' : (ZMod L × ZMod L) × Bool → G, (∏ e, (x + if g' e = U (.inl e) then 1 else 0)) *
            F (Sum.elim g' φ') := by
        rw [← h4]
        exact sum_congr rfl fun r _ ↦ by rw [h2]
    _ = _ := by
        rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ G).symm,
          Fintype.sum_prod_type_right]
        refine sum_congr rfl fun φ' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun g' _ ↦ ?_
        change _ = eventKernel δ a b J h U (Sum.elim g' φ') * f (Sum.elim g' φ')
        have h5 : eventKernel δ a b J h U (Sum.elim g' φ') =
            ((∏ e, (x + if g' e = U (.inl e) then 1 else 0)) *
              ∏ v, (y + if φ' v = U (.inr v) then 1 else 0)) *
                ∏ c, if Sat c (Sum.elim g' φ') then 1 + δ * μ c else 1 := by
          rw [eventKernel, Fintype.prod_sum_type]
          rfl
        rw [h5, hF]
        ring

theorem eventKernel_nonneg {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (U U' : Var L → G) : 0 ≤ eventKernel δ a b J h U U' := by
  refine mul_nonneg (stepProd_nonneg (by positivity) (by positivity) U U')
    (prod_nonneg fun c _ ↦ ?_)
  have h1 : 0 ≤ Sum.elim (fun _ ↦ b) (fun _ ↦ h) c := by rcases c with _ | _ <;> assumption
  split_ifs <;> positivity

/-- The matrix of a step with the exponential weights of the constraints. -/
def expKernel (x y b n : ℝ) : Matrix (Var L → G) (Var L → G) ℝ :=
  .of fun U U' ↦ (∏ e, (rate x y e + if U' e = U e then 1 else 0)) * weight (b ^ 2) (n ^ 4) U'

theorem expKernel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ) (U U' : Var L → G) :
    0 ≤ expKernel x y b n U U' :=
  mul_nonneg (stepProd_nonneg hx hy U U') (weight_nonneg (by positivity) (by positivity) _)

/-- The weights of the events are at most the exponential ones. -/
theorem eventKernel_le {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (U U' : Var L → G) : eventKernel δ a b J h U U' ≤
      expKernel (δ * (a * (Fintype.card G : ℝ)⁻¹)) (δ * (J * (Fintype.card G : ℝ)⁻¹))
        (Real.exp (δ * b / 2)) (Real.exp (δ * h / 4)) U U' := by
  classical
  refine mul_le_mul_of_nonneg_left ?_ (stepProd_nonneg (by positivity) (by positivity) U U')
  have h1 : Real.exp (δ * b / 2) ^ 2 = Real.exp (δ * b) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : Real.exp (δ * h / 4) ^ 4 = Real.exp (δ * h) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [Fintype.prod_sum_type, weight, h1, h2]
  have h3 : ∀ z : ℝ, 1 + δ * z ≤ Real.exp (δ * z) := fun z ↦ by
    linarith [Real.add_one_le_exp (δ * z)]
  refine mul_le_mul (prod_le_prod₀ (fun p _ ↦ ?_) fun p _ ↦ ?_)
    (prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_) (prod_nonneg fun e _ ↦ ?_)
      (prod_nonneg fun p _ ↦ ?_)
  · simp only [Sum.elim_inl]
    split_ifs <;> positivity
  · change (if Flat p (fun e ↦ U' (.inl e)) then _ else _) ≤ _
    simp only [Sum.elim_inl]
    split_ifs
    exacts [h3 b, le_rfl]
  · simp only [Sum.elim_inr]
    split_ifs <;> positivity
  · change (if Aligned e U' then _ else _) ≤ _
    simp only [Sum.elim_inr]
    split_ifs
    exacts [h3 h, le_rfl]
  · simp only [Sum.elim_inr]
    split_ifs <;> positivity
  · split_ifs <;> positivity

/-- **The entries of a power of the matrix are bounded from below.** -/
theorem le_expKernel_pow {x y b n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ b) (hn : 1 ≤ n) (k : ℕ)
    (U U' : Var L → G) :
    ∏ e : Var L, ((k + 1 : ℕ) * rate x y e) ≤ (expKernel x y b n ^ (k + 1)) U U' := by
  have h0 : ∀ e : Var L, 0 ≤ rate x y e := rate_nonneg hx hy
  -- the matrix without the constraints
  have h1 : ∀ k : ℕ, ∃ z : Var L → ℝ, (∀ e, ((k + 1 : ℕ) : ℝ) * rate x y e ≤ z e) ∧
      CircleLaw.rateMatrix G (rate x y) ^ (k + 1) = CircleLaw.rateMatrix G z := fun k ↦ by
    induction k with
    | zero => exact ⟨rate x y, fun e ↦ by simp, by rw [zero_add, pow_one]⟩
    | succ k ih =>
      obtain ⟨z, hz, h2⟩ := ih
      refine ⟨_, fun e ↦ ?_, by rw [pow_succ, h2, CircleLaw.rateMatrix_mul]⟩
      have h3 := hz e
      have h4 : 0 ≤ z e := le_trans (mul_nonneg (Nat.cast_nonneg _) (h0 e)) h3
      have h5 : 0 ≤ Fintype.card G * z e * rate x y e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h4) (h0 e)
      push_cast at h3 ⊢
      linarith
  have h2 : ∀ k : ℕ, ∀ U U' : Var L → G, (CircleLaw.rateMatrix G (rate x y) ^ k) U U' ≤
      (expKernel x y b n ^ k) U U' ∧ 0 ≤ (CircleLaw.rateMatrix G (rate x y) ^ k) U U' := fun k ↦ by
    induction k with
    | zero =>
      intro U U'
      rw [pow_zero, pow_zero, Matrix.one_apply]
      exact ⟨le_rfl, by split_ifs <;> norm_num⟩
    | succ k ih =>
      intro U U'
      have h3 : ∀ U U' : Var L → G, 0 ≤ CircleLaw.rateMatrix G (rate x y) U U' :=
        stepProd_nonneg hx hy
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine ⟨sum_le_sum fun V _ ↦ mul_le_mul (ih U V).1 ?_ (h3 _ _)
        ((ih U V).2.trans (ih U V).1), sum_nonneg fun V _ ↦ mul_nonneg (ih U V).2 (h3 _ _)⟩
      exact le_mul_of_one_le_right (h3 V U') (one_le_weight (one_le_pow₀ hb) (one_le_pow₀ hn) _)
  obtain ⟨z, hz, h3⟩ := h1 k
  refine le_trans ?_ (h2 (k + 1) U U').1
  rw [h3]
  refine prod_le_prod₀ (fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (h0 e)) fun e _ ↦
    (hz e).trans (le_add_of_nonneg_right ?_)
  split_ifs <;> norm_num

end Step

/-! ### From histories of events to closed histories -/

section Closed

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ m r n : ℕ} [NeZero ℓ] [NeZero m]
  [NeZero r]

/-- The weight of a closed history as a product of matrix elements. -/
theorem prod_expKernel (x y b n : ℝ) (s : ZMod (2 * m * r) → Var (2 * ℓ) → G) :
    ∏ t, expKernel x y b n (s t) (s (t + 1)) =
      circleWeight x y b n ((CircleLaw.pathEquiv (ℓ := m) (r := r)).symm s) := by
  have h1 : ∏ t, weight (b ^ 2) (n ^ 4) (s (t + 1)) = ∏ t, weight (b ^ 2) (n ^ 4) (s t) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m * r))) fun t ↦ weight (b ^ 2) (n ^ 4) (s t)
  simp only [expKernel, Matrix.of_apply]
  rw [prod_mul_distrib, h1, ← prod_mul_distrib]
  rfl

/-- **The histories of events and the closed histories.** -/
theorem sum_weight_le_closed {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {k : ℕ} (hR : 2 * m * r = n + k + 1)
    {Φ : (Fin (n + 1) → Var (2 * ℓ) → G) → ℝ} (hΦ : ∀ γ, 0 ≤ Φ γ) :
    (∏ e : Var (2 * ℓ), ((k + 1 : ℕ) * rate (δ * (a * (Fintype.card G : ℝ)⁻¹))
      (δ * (J * (Fintype.card G : ℝ)⁻¹)) e)) *
      ∑ x : History ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) (ZMod (2 * ℓ) × ZMod (2 * ℓ))
          (Con (2 * ℓ)) G G n,
        EventHistory.weight (gaugeLines G (squareTorus (2 * ℓ)))
          (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
          (((twoFieldRates G (ZMod (2 * ℓ) × ZMod (2 * ℓ)) ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool)
            (ZMod (2 * ℓ) × ZMod (2 * ℓ)) a b J h).factors δ).toFactors n) x *
              Φ (fun T ↦ eventPath x T) ≤
      ∑ g : LongHist G ℓ m r, circleWeight (δ * (a * (Fintype.card G : ℝ)⁻¹))
        (δ * (J * (Fintype.card G : ℝ)⁻¹)) (Real.exp (δ * b / 2)) (Real.exp (δ * h / 4)) g *
          Φ (fun T ↦ conf g ((T : ℕ) : ZMod (2 * m * r))) := by
  classical
  set x := δ * (a * (Fintype.card G : ℝ)⁻¹) with hx
  set y := δ * (J * (Fintype.card G : ℝ)⁻¹) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have h1 := sum_weight_path_le (i := bare (G := G) (L := 2 * ℓ)) (next := liftStep)
    (𝓛 := gaugeLines G (squareTorus (2 * ℓ))) (π := dress)
    (sat := twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
    (k := eventKernel δ a b J h) dress_bare dress_liftStep (eventKernel_nonneg hδ ha hb hJ hh)
      (sum_step δ a b J h) n Φ hΦ
  have h2 : ∀ γ : Fin (n + 1) → Var (2 * ℓ) → G,
      (∏ T : Fin n, eventKernel δ a b J h (γ T.castSucc) (γ T.succ)) * Φ γ ≤
        (∏ T : Fin n, expKernel x y (Real.exp (δ * b / 2)) (Real.exp (δ * h / 4)) (γ T.castSucc)
          (γ T.succ)) * Φ γ := fun γ ↦ mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun T _ ↦ eventKernel_nonneg hδ ha hb hJ hh _ _)
        fun T _ ↦ eventKernel_le hδ ha hb hJ hh _ _) (hΦ γ)
  have h3 := mul_sum_path_le_closed (R := 2 * m * r)
    (expKernel_nonneg (G := G) (L := 2 * ℓ) hx0 hy0 (Real.exp (δ * b / 2)) (Real.exp (δ * h / 4)))
      hR (le_expKernel_pow hx0 hy0 (Real.one_le_exp (by positivity))
        (Real.one_le_exp (by positivity)) k) hΦ
  refine (mul_le_mul_of_nonneg_left (h1.trans (sum_le_sum fun γ _ ↦ h2 γ)) (prod_nonneg fun e _ ↦
    mul_nonneg (Nat.cast_nonneg _) (rate_nonneg hx0 hy0 e))).trans (h3.trans (le_of_eq ?_))
  refine Fintype.sum_equiv (CircleLaw.pathEquiv (ℓ := m) (r := r)).symm _ _ fun s ↦ ?_
  rw [prod_expKernel]
  rfl

end Closed

end LGT.MatterCells

end
