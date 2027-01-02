/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLaw
import LGTLean.Models.PureGauge.MatterVariables
import LGTLean.Models.PureGauge.TwoFieldHistory
import LGTLean.Net.HistoryPaths

/-!
# The histories of the theory in two fields, with matter variables, on any lattice

For a finite group `G` on a finite lattice with plaquettes, a history of events
(`LGT.EventHistory.History`, `LGT.GroupElement.twoFieldRates`) consists of renewals of the links,
gauge transformations at the vertices, and marks. Write the links as `u_e = φ_x⁻¹ g_e φ_y`
(`LGT.MatterVariables.dress`), with `φ = 1` at the beginning. A gauge transformation at a vertex
changes `φ` there, and a renewal changes `g_e`. So the history gives a path of the links `g` and the
matter variables `φ` in which every variable changes alone (`LGT.MatterVariables.liftStep`,
`LGT.MatterVariables.eventPath`).

* `LGT.MatterVariables.sum_step`: the weights of the steps from one configuration to another one add
  up to the product of the factors of the variables and of the constraints.
* `LGT.MatterVariables.sum_weight_le_closed`: **from open histories of events to closed paths.**

This is the form for all lattices of `LGTLean/Examples/TwoFieldLift.lean`.
-/

open Finset Function Matrix

noncomputable section

namespace LGT.MatterVariables

open GroupElement EventHistory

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

variable {G : Type*} [Group G] {V E P : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  (plaq : P → Σ x, Λ.Path x x)

/-- The matter variables after the gauge transformations of a step. -/
def liftVertex (o : Option G) (φ : G) : G := φ * (o.getD 1)⁻¹

/-- The link `g_e` after a step, `a` and `b` the matter variables at its ends after the step. -/
def liftLink (o : Option G) (g a b : G) : G := o.elim g fun y ↦ a * y * b⁻¹

/-- **The configuration of links and matter variables after a step.** -/
def liftStep (Λ : Lattice V E) (s : Step E V (P ⊕ E) G G) (U : E ⊕ V → G) : E ⊕ V → G :=
  Sum.elim (fun e ↦ liftLink (s.2.1 e) (U (.inl e))
    (liftVertex (s.1 (Λ.src e)) (U (.inr (Λ.src e))))
      (liftVertex (s.1 (Λ.dst e)) (U (.inr (Λ.dst e))))) fun v ↦ liftVertex (s.1 v) (U (.inr v))

theorem gaugeLines_move (e : E) (r : V → Option G) (x : G) :
    (gaugeLines G Λ).move e r x =
      (r (Λ.src e)).getD 1 * x * ((r (Λ.dst e)).getD 1)⁻¹ := by
  rfl

/-- The dressed links after a step. -/
theorem dress_liftStep (s : Step E V (P ⊕ E) G G)
    (U : E ⊕ V → G) : dress Λ (liftStep Λ s U) = s.next (gaugeLines G Λ) (dress Λ U) := by
  funext e
  rw [dress_apply, Step.next, dress_apply, gaugeLines_move]
  simp only [liftStep, Sum.elim_inl, Sum.elim_inr]
  cases s.2.1 e with
  | none => simp only [liftLink, Option.elim_none, liftVertex, Option.getD_none]; group
  | some y => simp only [liftLink, Option.elim_some, Option.getD_some]; group

/-- **The path of the links and the matter variables** of a history of events. -/
abbrev eventPath (Λ : Lattice V E) {n : ℕ} (h : History E V (P ⊕ E) G G n) :
    ℕ → E ⊕ V → G := EventHistory.path bare (liftStep Λ) h

/-- **A constraint of links and matter variables** is one of the dressed links. -/
def Holds (c : P ⊕ E) (U : E ⊕ V → G) : Prop := twoFieldSat Λ plaq c (dress Λ U)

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

variable [Fintype V] [Fintype E] [Fintype P] [DecidableEq P]

open scoped Classical in
/-- The sum of the weights of the steps between two configurations, for steps of the length `δ`. -/
def eventKernel (δ a b J h : ℝ) (U U' : E ⊕ V → G) : ℝ :=
  (∏ x, (Squares.rate (δ * (a * (Fintype.card G : ℝ)⁻¹)) (δ * (J * (Fintype.card G : ℝ)⁻¹)) x +
    if U' x = U x then 1 else 0)) *
      ∏ c : P ⊕ E, if Holds plaq c U' then 1 + δ * Sum.elim (fun _ ↦ b) (fun _ ↦ h) c else 1

open scoped Classical in
/-- **The sum over the steps.** -/
theorem sum_step (δ a b J h : ℝ) (U : E ⊕ V → G) (f : (E ⊕ V → G) → ℝ) :
    (∑ s : Step E V (P ⊕ E) G G,
      if s.Valid (gaugeLines G Λ) (twoFieldSat Λ plaq) (dress Λ U) then
        ((twoFieldRates G V E P a b J h).factors δ).prod s * f (liftStep Λ s U) else 0) =
      ∑ U', eventKernel plaq δ a b J h U U' * f U' := by
  set ρ := (twoFieldRates G V E P a b J h).factors δ with hρ
  set μ : P ⊕ E → ℝ := Sum.elim (fun _ ↦ b) (fun _ ↦ h) with hμ
  set x := δ * (a * (Fintype.card G : ℝ)⁻¹) with hx
  set y := δ * (J * (Fintype.card G : ℝ)⁻¹) with hy
  -- the marks
  have h1 : ∀ U' : E ⊕ V → G, (∑ k : P ⊕ E → Bool, if ∀ c, k c = true → Holds plaq c U' then
      ∏ c, ρ.mark c (k c) else 0) = ∏ c, if Holds plaq c U' then 1 + δ * μ c else 1 := fun U' ↦ by
    have h2 := prod_univ_sum (fun _ : P ⊕ E ↦ (univ : Finset Bool)) fun c k ↦
      if k = true → Holds plaq c U' then ρ.mark c k else 0
    rw [Fintype.piFinset_univ] at h2
    have h3 : ∀ c, (∑ k : Bool, if k = true → Holds plaq c U' then ρ.mark c k else 0) =
        if Holds plaq c U' then 1 + δ * μ c else 1 := fun c ↦ by
      have h4 : ρ.mark c true = δ * μ c := rfl
      have h5 : ρ.mark c false = 1 := rfl
      rw [Fintype.sum_bool, h4, h5]
      by_cases h6 : Holds plaq c U' <;> simp [h6, add_comm]
    simp only [h3] at h2
    rw [h2]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases h6 : ∀ c, k c = true → Holds plaq c U'
    · rw [ite_eq_left h6]
      exact prod_congr rfl fun c _ ↦ (ite_eq_left (h6 c)).symm
    · rw [ite_eq_right h6]
      push Not at h6
      obtain ⟨c, h7, h8⟩ := h6
      exact (prod_eq_zero (mem_univ c) (ite_eq_right fun h9 ↦ h8 (h9 h7))).symm
  set F : (E ⊕ V → G) → ℝ := fun U' ↦
    (∏ c, if Holds plaq c U' then 1 + δ * μ c else 1) * f U' with hF
  -- the links for given matter variables
  have h2 : ∀ r : V → Option G, ∑ n : E → Option G,
      (∏ e, (n e).elim 1 fun _ ↦ x) * F (liftStep Λ (r, n, fun _ : P ⊕ E ↦ false) U) =
      ∑ g' : E → G, (∏ e, (x + if g' e = U (.inl e) then 1 else 0)) *
        F (Sum.elim g' fun v ↦ liftVertex (r v) (U (.inr v))) := fun r ↦ by
    have h3 := sum_family (fun (e : E) (o : Option G) ↦ liftLink o
      (U (.inl e)) (liftVertex (r (Λ.src e)) (U (.inr (Λ.src e))))
        (liftVertex (r (Λ.dst e)) (U (.inr (Λ.dst e))))) (fun _ o ↦ o.elim 1 fun _ ↦ x)
          fun g' ↦ F (Sum.elim g' fun v ↦ liftVertex (r v) (U (.inr v)))
    simp only [sum_liftLink] at h3
    exact h3
  have h4 := sum_family (fun (v : V) (o : Option G) ↦ liftVertex o (U (.inr v)))
    (fun _ o ↦ o.elim 1 fun _ ↦ y) fun φ' ↦ ∑ g' : E → G,
      (∏ e, (x + if g' e = U (.inl e) then 1 else 0)) * F (Sum.elim g' φ')
  simp only [sum_liftVertex] at h4
  calc _ = ∑ r : V → Option G, (∏ v, (r v).elim 1 fun _ ↦ y) *
        ∑ n : E → Option G, (∏ e, (n e).elim 1 fun _ ↦ x) *
          F (liftStep Λ (r, n, fun _ : P ⊕ E ↦ false) U) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hF]
        dsimp only
        rw [← h1, sum_mul, mul_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have h5 : Step.Valid (gaugeLines G Λ)
            (twoFieldSat Λ plaq) (r, n, k) (dress Λ U) ↔
              ∀ c, k c = true → Holds plaq c (liftStep Λ (r, n, fun _ : P ⊕ E ↦ false) U) :=
          forall_congr' fun c ↦ forall_congr' fun _ ↦ by
            unfold Holds
            exact (congrArg (twoFieldSat Λ plaq c)
              (dress_liftStep (r, n, k) U)).to_iff.symm
        have h6 : ρ.prod (r, n, k) = (∏ v, (r v).elim 1 fun _ ↦ y) *
            ((∏ e, (n e).elim 1 fun _ ↦ x) * ∏ c, ρ.mark c (k c)) := rfl
        rw [h6]
        by_cases h7 : ∀ c, k c = true → Holds plaq c (liftStep Λ (r, n, fun _ : P ⊕ E ↦ false) U)
        · rw [ite_eq_left (h5.2 h7), ite_eq_left h7]
          change _ * f (liftStep Λ (r, n, fun _ : P ⊕ E ↦ false) U) = _
          ring
        · rw [ite_eq_right fun h8 ↦ h7 (h5.1 h8), ite_eq_right h7]
          ring
    _ = ∑ φ' : V → G, (∏ v, (y + if φ' v = U (.inr v) then 1 else 0)) *
          ∑ g' : E → G, (∏ e, (x + if g' e = U (.inl e) then 1 else 0)) *
            F (Sum.elim g' φ') := by
        rw [← h4]
        exact sum_congr rfl fun r _ ↦ by rw [h2]
    _ = _ := by
        rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ G).symm,
          Fintype.sum_prod_type_right]
        refine sum_congr rfl fun φ' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun g' _ ↦ ?_
        change _ = eventKernel plaq δ a b J h U (Sum.elim g' φ') * f (Sum.elim g' φ')
        have h5 : eventKernel plaq δ a b J h U (Sum.elim g' φ') =
            ((∏ e, (x + if g' e = U (.inl e) then 1 else 0)) *
              ∏ v, (y + if φ' v = U (.inr v) then 1 else 0)) *
                ∏ c, if Holds plaq c (Sum.elim g' φ') then 1 + δ * μ c else 1 := by
          rw [eventKernel, Fintype.prod_sum_type]
          rfl
        rw [h5, hF]
        ring

theorem rate_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u : E ⊕ V) : 0 ≤ Squares.rate x y u := by
  rcases u with e | v
  exacts [hx, hy]

/-- The factor of the variables in a step. -/
theorem stepProd_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (U U' : E ⊕ V → G) :
    0 ≤ ∏ u, (Squares.rate x y u + if U' u = U u then 1 else 0) := prod_nonneg fun u _ ↦ by
  have := rate_nonneg hx hy u
  split_ifs <;> positivity

theorem eventKernel_nonneg {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (U U' : E ⊕ V → G) : 0 ≤ eventKernel plaq δ a b J h U U' := by
  refine mul_nonneg (stepProd_nonneg (by positivity) (by positivity) U U')
    (prod_nonneg fun c _ ↦ ?_)
  have h1 : 0 ≤ Sum.elim (fun _ ↦ b) (fun _ ↦ h) c := by rcases c with _ | _ <;> assumption
  split_ifs <;> positivity

open scoped Classical in
/-- The matrix of a step with the weights `γ` of the constraints. -/
def expKernel (x y : ℝ) (γ : P ⊕ E → ℝ) : Matrix (E ⊕ V → G) (E ⊕ V → G) ℝ :=
  .of fun U U' ↦ (∏ u, (Squares.rate x y u + if U' u = U u then 1 else 0)) *
    ∏ c, if Holds plaq c U' then γ c else 1

theorem expKernel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {γ : P ⊕ E → ℝ} (hγ : ∀ c, 0 ≤ γ c)
    (U U' : E ⊕ V → G) : 0 ≤ expKernel plaq x y γ U U' :=
  mul_nonneg (stepProd_nonneg hx hy U U') (prod_nonneg fun c _ ↦ by
    split_ifs
    exacts [hγ c, zero_le_one])

/-- The weights of the events are at most the exponential ones. -/
theorem eventKernel_le {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (U U' : E ⊕ V → G) : eventKernel plaq δ a b J h U U' ≤
      expKernel plaq (δ * (a * (Fintype.card G : ℝ)⁻¹)) (δ * (J * (Fintype.card G : ℝ)⁻¹))
        (Sum.elim (fun _ ↦ Real.exp (δ * b)) fun _ ↦ Real.exp (δ * h)) U U' := by
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun c _ ↦ ?_) fun c _ ↦ ?_)
    (stepProd_nonneg (by positivity) (by positivity) U U')
  · rcases c with p | e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> positivity
  · have h3 : ∀ z : ℝ, 1 + δ * z ≤ Real.exp (δ * z) := fun z ↦ by
      linarith [Real.add_one_le_exp (δ * z)]
    rcases c with p | e <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [h3 b, le_rfl, h3 h, le_rfl]

/-- **The entries of a power of the matrix are bounded from below.** -/
theorem le_expKernel_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {γ : P ⊕ E → ℝ} (hγ : ∀ c, 1 ≤ γ c)
    (k : ℕ) (U U' : E ⊕ V → G) :
    ∏ e : E ⊕ V, ((k + 1 : ℕ) * Squares.rate x y e) ≤ (expKernel plaq x y γ ^ (k + 1)) U U' := by
  have h0 : ∀ e : E ⊕ V, 0 ≤ Squares.rate x y e := rate_nonneg hx hy
  -- the matrix without the constraints
  have h1 : ∀ k : ℕ, ∃ z : E ⊕ V → ℝ, (∀ e, ((k + 1 : ℕ) : ℝ) * Squares.rate x y e ≤ z e) ∧
      CircleLaw.rateMatrix G (Squares.rate x y) ^ (k + 1) = CircleLaw.rateMatrix G z := fun k ↦ by
    induction k with
    | zero => exact ⟨Squares.rate x y, fun e ↦ by simp, by rw [zero_add, pow_one]⟩
    | succ k ih =>
      obtain ⟨z, hz, h2⟩ := ih
      refine ⟨_, fun e ↦ ?_, by rw [pow_succ, h2, CircleLaw.rateMatrix_mul]⟩
      have h3 := hz e
      have h4 : 0 ≤ z e := le_trans (mul_nonneg (Nat.cast_nonneg _) (h0 e)) h3
      have h5 : 0 ≤ Fintype.card G * z e * Squares.rate x y e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h4) (h0 e)
      push_cast at h3 ⊢
      linarith
  have h2 : ∀ k : ℕ, ∀ U U' : E ⊕ V → G, (CircleLaw.rateMatrix G (Squares.rate x y) ^ k) U U' ≤
      (expKernel plaq x y γ ^ k) U U' ∧
        0 ≤ (CircleLaw.rateMatrix G (Squares.rate x y) ^ k) U U' := fun k ↦ by
    induction k with
    | zero =>
      intro U U'
      rw [pow_zero, pow_zero, Matrix.one_apply]
      exact ⟨le_rfl, by split_ifs <;> norm_num⟩
    | succ k ih =>
      intro U U'
      have h3 : ∀ U U' : E ⊕ V → G, 0 ≤ CircleLaw.rateMatrix G (Squares.rate x y) U U' :=
        stepProd_nonneg hx hy
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine ⟨sum_le_sum fun V _ ↦ mul_le_mul (ih U V).1 ?_ (h3 _ _)
        ((ih U V).2.trans (ih U V).1), sum_nonneg fun V _ ↦ mul_nonneg (ih U V).2 (h3 _ _)⟩
      exact le_mul_of_one_le_right (h3 V U') (one_le_prod₀ fun c _ ↦ by
        split_ifs
        exacts [hγ c, le_rfl])
  obtain ⟨z, hz, h3⟩ := h1 k
  refine le_trans ?_ (h2 (k + 1) U U').1
  rw [h3]
  refine prod_le_prod₀ (fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (h0 e)) fun e _ ↦
    (hz e).trans (le_add_of_nonneg_right ?_)
  split_ifs <;> norm_num


/-- **The histories of events and the closed histories.** The sum of the weights of the histories
with `n` steps, with a nonnegative function `Φ` of the path, is at most `c⁻¹` times the sum over the
closed paths with `k + 1` more steps, `c` the product over the variables of `k + 1` times the
rate. -/
theorem sum_weight_le_closed {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {n k R : ℕ} [NeZero R] (hR : R = n + k + 1)
    {Φ : (Fin (n + 1) → E ⊕ V → G) → ℝ} (hΦ : ∀ γ, 0 ≤ Φ γ) :
    (∏ u : E ⊕ V, ((k + 1 : ℕ) * Squares.rate (δ * (a * (Fintype.card G : ℝ)⁻¹))
      (δ * (J * (Fintype.card G : ℝ)⁻¹)) u)) *
      ∑ x : History E V (P ⊕ E) G G n,
        EventHistory.weight (gaugeLines G Λ) (twoFieldSat Λ plaq)
          (((twoFieldRates G V E P a b J h).factors δ).toFactors n) x *
            Φ (fun T ↦ eventPath Λ x T) ≤
      ∑ s : ZMod R → E ⊕ V → G,
        (∏ t, expKernel plaq (δ * (a * (Fintype.card G : ℝ)⁻¹)) (δ * (J * (Fintype.card G : ℝ)⁻¹))
          (Sum.elim (fun _ ↦ Real.exp (δ * b)) fun _ ↦ Real.exp (δ * h)) (s t) (s (t + 1))) *
            Φ (fun T ↦ s ((T : ℕ) : ZMod R)) := by
  classical
  set x := δ * (a * (Fintype.card G : ℝ)⁻¹) with hx
  set y := δ * (J * (Fintype.card G : ℝ)⁻¹) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  set γ : P ⊕ E → ℝ := Sum.elim (fun _ ↦ Real.exp (δ * b)) fun _ ↦ Real.exp (δ * h) with hγ
  have hγ1 : ∀ c, 1 ≤ γ c := fun c ↦ by
    rcases c with p | e
    exacts [Real.one_le_exp (by positivity), Real.one_le_exp (by positivity)]
  have h1 := sum_weight_path_le (i := bare (G := G) (E := E) (V := V)) (next := liftStep Λ)
    (𝓛 := gaugeLines G Λ) (π := dress Λ) (sat := twoFieldSat Λ plaq)
    (k := eventKernel plaq δ a b J h) dress_bare dress_liftStep
      (eventKernel_nonneg plaq hδ ha hb hJ hh) (sum_step plaq δ a b J h) n Φ hΦ
  have h2 : ∀ s : Fin (n + 1) → E ⊕ V → G,
      (∏ T : Fin n, eventKernel plaq δ a b J h (s T.castSucc) (s T.succ)) * Φ s ≤
        (∏ T : Fin n, expKernel plaq x y γ (s T.castSucc) (s T.succ)) * Φ s := fun s ↦
    mul_le_mul_of_nonneg_right (prod_le_prod₀
      (fun T _ ↦ eventKernel_nonneg plaq hδ ha hb hJ hh _ _)
        fun T _ ↦ eventKernel_le plaq hδ ha hb hJ hh _ _) (hΦ s)
  have h3 := mul_sum_path_le_closed (R := R)
    (expKernel_nonneg plaq hx0 hy0 fun c ↦ zero_le_one.trans (hγ1 c)) hR
      (le_expKernel_pow plaq hx0 hy0 hγ1 k) hΦ
  exact (mul_le_mul_of_nonneg_left (h1.trans (sum_le_sum fun s _ ↦ h2 s)) (prod_nonneg fun e _ ↦
    mul_nonneg (Nat.cast_nonneg _) (rate_nonneg hx0 hy0 e))).trans h3

end Step

end LGT.MatterVariables

end
