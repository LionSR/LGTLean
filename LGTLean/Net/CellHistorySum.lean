/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellHistories

/-!
# The sum over histories with many bad cells, for several phases

The paths `g 0, …, g R` of configurations have the weight

`∏_t ∏_e (1{g (t + 1) e = g t e} + x e) · ∏_t W (g (t + 1))`,

with a rate `x e` for every variable. The cells and their kinds are those of
`LGTLean/Net/CellHistories.lean`.

`LGT.LinkHistory.sum_badCells_le`: **for cells `C` that have no variable in common in the same slab,
the paths for which all cells of `C` are bad have a total weight of at most**

`(2 q s² μ ^ R) ^ #E · Λ ^ R · (s⁻¹ + w⁻ʳ + v κ⁻ʳ + v s^{-2K}) ^ #C`,

if the energy inequality holds with `D e = 1 + x e (q + (m + 1) s^{6K})`. Here `q` is the number of
the values, `m` bounds the number of the constraints at a variable, `K` that of the variables in
these constraints, `v` that of the variables of a cell, `κ ≤ D e` and `μ ≥ 1 + 2 (D e - 1) / s`.
With `s ^ (8 K) = q` a bad cell costs a power of `q`, uniformly in the number of the steps.

The theorem `LGT.LinkHistory.sum_bad_le` is the case of plaquettes with four links, one rate and two
phases, with its own constants; it is older and is not derived from the present one.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace LinkHistory

variable {E X P Y : Type*} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [Fintype P]
  [Fintype Y] {R r : ℕ} {bd : P → Finset E} {flat : P → (E → X) → Prop}
  {var : Y → Finset E} {con : Y → Finset P} {kinds : Y → Finset E → Prop}
  {C : Finset (Y × ℕ)} {s w μ κ : ℝ} {D x₁ : E → ℝ}

/-- The sum over the types and cuts of one variable. -/
theorem sum_cellTypes_le (hs : 1 ≤ s) (hx : ∀ e, 0 ≤ x₁ e) (hD : ∀ e, D e = 1 + x₁ e)
    (hμ : ∀ e, 1 + 2 * x₁ e * s⁻¹ ≤ μ) (hκ0 : 0 < κ) (hκ : ∀ e, κ ≤ D e)
    (U : Finset (E × ℕ)) (e : E) (R : ℕ) :
    ∑ σ : Fin (R + 1) → Bool, ∏ t ∈ range R,
      (x₁ e * cutRate s D U (e, t) (stopped σ t) (stopped σ (t + 1)) +
        keepRate D U (e, t) (stopped σ t) (stopped σ (t + 1))) ≤
          2 * ∏ t ∈ range R, if (e, t) ∈ U then κ⁻¹ else μ := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hD1 : ∀ e, 1 ≤ D e := fun e ↦ by rw [hD]; linarith [hx e]
  have hxe := hx e
  have hxs : 0 ≤ x₁ e * s⁻¹ := by positivity
  have hμe := hμ e
  have hDe : 0 < D e := one_pos.trans_le (hD1 e)
  have hDi : (D e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hD1 e)
  refine (sum_paths_le (K := fun t σ ↦ x₁ e * cutRate s D U (e, t) (σ t) (σ (t + 1)) +
    keepRate D U (e, t) (σ t) (σ (t + 1))) (B := fun t ↦ if (e, t) ∈ U then κ⁻¹ else μ)
      (fun t σ ↦ add_nonneg (mul_nonneg hxe (cutRate_nonneg hs hD1 _ _ _ _))
        (keepRate_nonneg hD1 _ _ _ _)) (fun t σ σ' h ↦ ?_) (fun t ↦ ?_)
      (fun t σ ↦ ?_) R).trans_eq ?_
  · simp only [h t t.le_succ, h (t + 1) le_rfl]
  · split_ifs
    exacts [inv_nonneg.2 hκ0.le, by linarith]
  · simp only [update_self, update_of_ne (Nat.lt_succ_self t).ne, Fintype.sum_bool]
    by_cases hU : (e, t) ∈ U
    · have h1 : (D e)⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ0 (hκ e)
      cases σ t
      · simpa [cutRate, keepRate, hU] using h1
      · simpa [cutRate, keepRate, hU] using hκ0.le
    · have h1 : (x₁ e + 1) * (D e)⁻¹ = 1 := by
        rw [add_comm, ← hD]
        exact mul_inv_cancel₀ hDe.ne'
      have h2 : x₁ e * (s⁻¹ * (D e)⁻¹) ≤ x₁ e * s⁻¹ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right hxs hDi
      cases σ t
      · simp only [cutRate, keepRate, hU, rateWeight, ite_false, Bool.or_true, Bool.or_false,
          ite_true, Bool.false_eq_true, mul_one, one_mul]
        linarith
      · simp only [cutRate, keepRate, hU, rateWeight, ite_false, Bool.or_true, Bool.or_false,
          ite_true, Bool.false_eq_true, mul_one, Bool.true_eq_false]
        linarith
  · simp

/-- The sum over the types and cuts of all variables, for given reasons. -/
theorem sum_cellCuts_le (hs : 1 ≤ s) (hx : ∀ e, 0 ≤ x₁ e) (hD : ∀ e, D e = 1 + x₁ e)
    (hμ : ∀ e, 1 + 2 * x₁ e * s⁻¹ ≤ μ) (hμ1 : 1 ≤ μ) (hκ1 : 1 ≤ κ) (hκ : ∀ e, κ ≤ D e)
    (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ var x.1, e ∈ var y.1 → x = y) (χ : C → Reason E)
    (hχ : ∀ x e, χ x = .inr (.inr (.inl e)) → e ∈ var x.val.1) :
    ∑ c ∈ (slots E R).powerset, ∑ σ : E → Fin (R + 1) → Bool, (∏ y ∈ c, x₁ y.1) *
      ∏ y ∈ slots E R, (if y ∈ c then cutRate s D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
          (stopped (σ y.1) (y.2 + 1))
        else keepRate D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
          (stopped (σ y.1) (y.2 + 1))) ≤
      (2 * μ ^ R) ^ Fintype.card E * (κ ^ r)⁻¹ ^ #(uncutCells χ) := by
  classical
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  have hμ0 : 0 < μ := one_pos.trans_le hμ1
  have hD1 : ∀ e, 1 ≤ D e := fun e ↦ by rw [hD]; linarith [hx e]
  set U := uncutSlots χ R r with hU
  have h1 : ∀ c ∈ (slots E R).powerset, ∀ σ : E → Fin (R + 1) → Bool,
      (∏ y ∈ c, x₁ y.1) * ∏ y ∈ slots E R, (if y ∈ c then cutRate s D U y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1)) else keepRate D U y (stopped (σ y.1) y.2)
          (stopped (σ y.1) (y.2 + 1))) = ∏ y ∈ slots E R, if y ∈ c then
            x₁ y.1 * cutRate s D U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1))
              else keepRate D U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)) :=
    fun c hc σ ↦ by
      have h2 : ∏ y ∈ c, x₁ y.1 = ∏ y ∈ slots E R, if y ∈ c then x₁ y.1 else 1 := by
        rw [prod_ite_mem, inter_eq_right.2 (mem_powerset.1 hc)]
      rw [h2, ← prod_mul_distrib]
      refine prod_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
  rw [sum_congr rfl fun c hc ↦ sum_congr rfl fun σ _ ↦ h1 c hc σ, sum_comm]
  simp only [← prod_add_eq_sum_powerset]
  have h2 : ∀ σ : E → Fin (R + 1) → Bool, ∏ y ∈ slots E R,
      (x₁ y.1 * cutRate s D U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)) +
        keepRate D U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1))) =
      ∏ e, ∏ t ∈ range R,
        (x₁ e * cutRate s D U (e, t) (stopped (σ e) t) (stopped (σ e) (t + 1)) +
          keepRate D U (e, t) (stopped (σ e) t) (stopped (σ e) (t + 1))) := fun σ ↦
    (prod_range_prod_eq fun y ↦ x₁ y.1 * cutRate s D U y (stopped (σ y.1) y.2)
      (stopped (σ y.1) (y.2 + 1)) + keepRate D U y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1))).symm
  simp only [h2]
  have h3 := (prod_univ_sum (fun _ : E ↦ (univ : Finset (Fin (R + 1) → Bool)))
    fun e σ ↦ ∏ t ∈ range R, (x₁ e * cutRate s D U (e, t) (stopped σ t) (stopped σ (t + 1)) +
      keepRate D U (e, t) (stopped σ t) (stopped σ (t + 1)))).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h3]
  refine (prod_le_prod₀ (fun e _ ↦ sum_nonneg fun σ _ ↦ prod_nonneg fun t _ ↦ add_nonneg
    (mul_nonneg (hx e) (cutRate_nonneg hs hD1 _ _ _ _)) (keepRate_nonneg hD1 _ _ _ _)) fun e _ ↦
      sum_cellTypes_le hs hx hD hμ hκ0 hκ U e R).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ,
    prod_range_prod_eq fun y ↦ if y ∈ U then κ⁻¹ else μ, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the slots without a cut
  have hUs : U ⊆ slots E R := filter_subset _ _
  have h4 : (∏ y ∈ slots E R, if y ∈ U then κ⁻¹ else μ) ≤ (μ ^ R) ^ Fintype.card E * κ⁻¹ ^ #U := by
    rw [← prod_mem_eq_pow hUs]
    have h5 : (μ ^ R) ^ Fintype.card E = ∏ _y ∈ slots E R, μ := by
      rw [prod_const, slots, card_product, card_univ, card_range, ← pow_mul, mul_comm]
    rw [h5, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun y _ ↦ by split_ifs <;> positivity) fun y _ ↦ ?_
    split_ifs
    · exact le_mul_of_one_le_left (inv_nonneg.2 hκ0.le) hμ1
    · rw [mul_one]
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← inv_pow, ← pow_mul]
  exact pow_le_pow_of_le_one (inv_nonneg.2 hκ0.le) (inv_le_one_of_one_le₀ hκ1)
    (card_uncutSet_le var hdisj hr hCR hχ)

/-- The costs of all reasons at one cell. -/
theorem sum_cellCost_le {v : ℕ} (hv : ∀ y, #(var y) ≤ v) (hs : 0 < s) {k : ℝ} (hk : 0 ≤ k) (ℓ : ℕ)
    (x : Y × ℕ) :
    ∑ ρ : Reason E, cellCost var s w r ℓ x ρ * (if ∃ e, ρ = .inr (.inr (.inl e)) then k else 1) ≤
      s⁻¹ + (w ^ r)⁻¹ + v * k + v * (s ^ ℓ)⁻¹ := by
  classical
  have h1 : ∀ k : ℝ, 0 ≤ k → ∑ e : E, (if e ∈ var x.1 then k else 0) ≤ v * k := fun k hk ↦ by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hv x.1)) hk
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, cellCost, reduceCtorEq,
    exists_false, ite_false, mul_one, Sum.inr.injEq, Sum.inl.injEq, exists_eq', ite_true, ite_mul,
    one_mul, zero_mul]
  have h2 := h1 k hk
  have h3 := h1 (s ^ ℓ)⁻¹ (by positivity)
  linarith

/-- A cell is bad if it is not good of any kind. -/
def IsBadCellAt (bd : P → Finset E) (flat : P → (E → X) → Prop) (var : Y → Finset E)
    (con : Y → Finset P) (kinds : Y → Finset E → Prop) (r : ℕ) (g : ℕ → E → X) (x : Y × ℕ) :
    Prop :=
  ∀ O, kinds x.1 O → O ⊆ var x.1 → ¬ IsGoodCell bd flat var con g x.1 O (r * x.2) (r * (x.2 + 1))

section Path

open scoped Classical in
/-- **One path**: its weight as a sum over cuts, reasons and types. -/
theorem path_le (ord : E ↪ ℕ) {K : ℕ} {W : (E → X) → ℝ} {Λ : ℝ} {x : E → ℝ} (hs : 1 ≤ s)
    (hw : 1 ≤ w) (hx : ∀ e, 0 ≤ x e) (hD : ∀ e, 1 ≤ D e) (hr : 0 < r)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (hcon : ∀ y, ∀ p ∈ con y, bd p ⊆ var y)
    (hK : ∀ e, #(nearLinks bd e) ≤ K) (hΛ : 0 ≤ Λ) (hW0 : ∀ g, 0 ≤ W g)
    (hW : ∀ (S : Finset E) (g : E → X), (∀ p, flat p g → bd p ⊆ S) →
      W g * ∏ e, (if e ∈ S then 1 else D e) ≤ Λ * w⁻¹ ^ #(costlyCells bd flat var con kinds S g))
    (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ var x.1, e ∈ var y.1 → x = y)
    (g : Fin (R + 1) → E → X) :
    (if ∀ y ∈ C, IsBadCellAt bd flat var con kinds r (stopped g) y then
      ∏ t ∈ range R, ((∏ e, (x e + if stopped g (t + 1) e = stopped g t e then 1 else 0)) *
        W (stopped g (t + 1))) else 0) ≤
      ∑ c ∈ (slots E R).powerset, ∑ χ : C → Reason E, ∑ σ : E → Fin (R + 1) → Bool,
        s ^ (2 * Fintype.card E) * Λ ^ R *
          (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) * ((∏ y ∈ c, x y.1) *
          (∏ t ∈ range R, stepWeight bd flat ord r (s ^ (6 * K)) c t (stopped g)) *
          ∏ y ∈ slots E R, (if y ∈ c then cutRate s D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
            (stopped (σ y.1) (y.2 + 1)) else keepRate D (uncutSlots χ R r) y
              (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)))) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  set Φ : (C → Reason E) → Finset (E × ℕ) → (E → Fin (R + 1) → Bool) → ℝ := fun χ c σ ↦
    ∏ y ∈ slots E R, (if y ∈ c then cutRate s D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
      (stopped (σ y.1) (y.2 + 1)) else keepRate D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1))) with hΦ
  have hxc : ∀ c : Finset (E × ℕ), 0 ≤ ∏ y ∈ c, x y.1 := fun c ↦ prod_nonneg fun y _ ↦ hx _
  have hT : ∀ c χ σ, 0 ≤ s ^ (2 * Fintype.card E) * Λ ^ R *
      (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) * ((∏ y ∈ c, x y.1) *
        (∏ t ∈ range R, stepWeight bd flat ord r (s ^ (6 * K)) c t (stopped g)) * Φ χ c σ) :=
    fun c χ σ ↦ by
      have h1 : 0 ≤ ∏ y : C, cellCost var s w r (2 * K) y.val (χ y) :=
        prod_nonneg fun y _ ↦ cellCost_nonneg var hs hw _ _ _
      have h3 : 0 ≤ Φ χ c σ := prod_nonneg fun y _ ↦ by
        split_ifs
        exacts [cutRate_nonneg hs hD _ _ _ _, keepRate_nonneg hD _ _ _ _]
      have h4 : 0 ≤ ∏ t ∈ range R, stepWeight bd flat ord r (s ^ (6 * K)) c t (stopped g) :=
        prod_nonneg fun t _ ↦ prod_nonneg fun e _ ↦ by split_ifs <;> positivity
      have h5 := hxc c
      positivity
  split_ifs with hbad
  swap
  · exact sum_nonneg fun c _ ↦ sum_nonneg fun χ _ ↦ sum_nonneg fun σ _ ↦ hT c χ σ
  rw [prod_mul_distrib, prod_range_prod_eq' fun y ↦
    x y.1 + if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then (1 : ℝ) else 0,
    prod_add_eq_sum_powerset, sum_mul]
  refine sum_le_sum fun c hc ↦ ?_
  have hcs := mem_powerset.1 hc
  by_cases hcut : ∀ e t, (e, t) ∉ c → stopped g (t + 1) e = stopped g t e
  swap
  · push Not at hcut
    obtain ⟨e, t, h1, h3⟩ := hcut
    have h4 : (e, t) ∈ slots E R := mem_slots.2 (by
      by_contra h
      refine h3 ?_
      have : min (t + 1) R = min t R := by simp only at h; omega
      simp only [stopped, this])
    rw [prod_eq_zero h4 (by simp [h1, h3]), zero_mul]
    exact sum_nonneg fun χ _ ↦ sum_nonneg fun σ _ ↦ hT c χ σ
  -- the history
  set H := ofPath (stopped g) c hcs hcut with hH
  choose χ hχ using fun y : C ↦ exists_cellReason bd flat ord var con kinds hflat hcon hr H
    (hCR y.val y.property) (hbad y.val y.property)
  set σ : E → Fin (R + 1) → Bool := fun e i ↦ typeOf bd flat H e i with hσ
  refine le_trans ?_ ((single_le_sum (fun σ _ ↦ hT c χ σ) (mem_univ σ)).trans
    (single_le_sum (f := fun χ ↦ ∑ σ, _) (fun χ _ ↦ sum_nonneg fun σ _ ↦ hT c χ σ)
      (mem_univ χ)))
  have h1 := cellWeight_le bd flat ord var con kinds hdisj hs hw hD hr hCR hflat hK hΛ hW0 hW H hχ
  have h3 : ∀ e t, t ≤ R → stopped (σ e) t = typeOf bd flat H e t := fun e t ht ↦ by
    rw [stopped_of_le _ ht]
  have h4 : (∏ y ∈ slots E R,
      if y ∈ H.cuts then cutRate s D (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
        (typeOf bd flat H y.1 (y.2 + 1))
      else keepRate D (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
        (typeOf bd flat H y.1 (y.2 + 1))) = Φ χ c σ := prod_congr rfl fun y hy ↦ by
    have h5 := mem_slots.1 hy
    rw [h3 _ _ h5.le, h3 _ _ h5]
    rfl
  have h5 : ∏ t ∈ range R, stepWeight bd flat ord r (s ^ (6 * K)) c t (stopped g) =
      (s ^ (6 * K)) ^ #(specialCuts bd flat ord H r) := by
    have h6 : specialCuts bd flat ord H r ⊆ slots E R := (filter_subset _ _).trans hcs
    simp only [stepWeight]
    rw [prod_range_prod_eq' fun y ↦ if y ∈ c then
      (if IsSpecial bd flat ord r (stopped g) y.1 y.2 then s ^ (6 * K) else 1)
        else if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then 1 else 0,
      ← prod_mem_eq_pow h6]
    refine prod_congr rfl fun y _ ↦ ?_
    have h7 : y ∈ specialCuts bd flat ord H r ↔
      y ∈ c ∧ IsSpecial bd flat ord r (stopped g) y.1 y.2 := mem_filter
    by_cases hy : y ∈ c
    · simp [h7, hy]
    · simp [h7, hy, hcut y.1 y.2 hy]
  have h6 : (∏ y ∈ slots E R, if y ∈ c then x y.1 else
      if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then (1 : ℝ) else 0) = ∏ y ∈ c, x y.1 := by
    have h7 : ∏ y ∈ c, x y.1 = ∏ y ∈ slots E R, if y ∈ c then x y.1 else 1 := by
      rw [prod_ite_mem, inter_eq_right.2 hcs]
    rw [h7]
    refine prod_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ c
    · simp [hy]
    · simp [hy, hcut y.1 y.2 hy]
  rw [h6, h5]
  rw [h4] at h1
  calc _ ≤ (∏ y ∈ c, x y.1) * _ := mul_le_mul_of_nonneg_left h1 (hxc c)
    _ = _ := by ring

end Path

open scoped Classical in
/-- **The sum over the histories with many bad cells.** See the module docstring. -/
theorem sum_badCells_le {m K v : ℕ} {W : (E → X) → ℝ} {Λ : ℝ} {x : E → ℝ} (hs : 1 ≤ s)
    (hw : 1 ≤ w) (hx : ∀ e, 0 ≤ x e) (hr : 0 < r)
    (hD : ∀ e, D e = 1 + x e * (Fintype.card X + (m + 1 : ℕ) * s ^ (6 * K)))
    (hμ1 : 1 ≤ μ) (hμ : ∀ e, 1 + 2 * (D e - 1) * s⁻¹ ≤ μ) (hκ1 : 1 ≤ κ) (hκ : ∀ e, κ ≤ D e)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (huniq : ∀ p, ∀ e ∈ bd p, ∀ g x x', flat p (update g e x) → flat p (update g e x') → x = x')
    (hcon : ∀ y, ∀ p ∈ con y, bd p ⊆ var y) (hv : ∀ y, #(var y) ≤ v)
    (hm : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m)
    (hK : ∀ e, #(nearLinks bd e) ≤ K) (hΛ : 0 ≤ Λ) (hW0 : ∀ g, 0 ≤ W g)
    (hW : ∀ (S : Finset E) (g : E → X), (∀ p, flat p g → bd p ⊆ S) →
      W g * ∏ e, (if e ∈ S then 1 else D e) ≤ Λ * w⁻¹ ^ #(costlyCells bd flat var con kinds S g))
    (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ var x.1, e ∈ var y.1 → x = y) :
    ∑ g : Fin (R + 1) → E → X, (if ∀ y ∈ C, IsBadCellAt bd flat var con kinds r (stopped g) y then
      ∏ t ∈ range R, ((∏ e, (x e + if stopped g (t + 1) e = stopped g t e then 1 else 0)) *
        W (stopped g (t + 1))) else 0) ≤
      (Fintype.card X * s ^ 2 * (2 * μ ^ R)) ^ Fintype.card E * Λ ^ R *
        (s⁻¹ + (w ^ r)⁻¹ + v * (κ ^ r)⁻¹ + v * (s ^ (2 * K))⁻¹) ^ #C := by
  obtain ⟨ord⟩ : Nonempty (E ↪ ℕ) := ⟨(Fintype.equivFin E).toEmbedding.trans Fin.valEmbedding⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  have hμ0 : 0 < μ := one_pos.trans_le hμ1
  have hz : 1 ≤ s ^ (6 * K) := one_le_pow₀ hs
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set Q := q + (m + 1 : ℕ) * s ^ (6 * K) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set x₁ : E → ℝ := fun e ↦ x e * Q with hx₁
  have hx₁0 : ∀ e, 0 ≤ x₁ e := fun e ↦ mul_nonneg (hx e) hQ0
  have hD1 : ∀ e, 1 ≤ D e := fun e ↦ by rw [hD]; exact le_add_of_nonneg_right (hx₁0 e)
  -- the factor of the types and cuts
  set Φ : (C → Reason E) → Finset (E × ℕ) → (E → Fin (R + 1) → Bool) → ℝ := fun χ c σ ↦
    ∏ y ∈ slots E R, (if y ∈ c then cutRate s D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
      (stopped (σ y.1) (y.2 + 1)) else keepRate D (uncutSlots χ R r) y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1))) with hΦ
  have hΦ0 : ∀ χ c σ, 0 ≤ Φ χ c σ := fun χ c σ ↦ prod_nonneg fun y _ ↦ by
    split_ifs
    exacts [cutRate_nonneg hs hD1 _ _ _ _, keepRate_nonneg hD1 _ _ _ _]
  have hcost : ∀ χ : C → Reason E, 0 ≤ ∏ y : C, cellCost var s w r (2 * K) y.val (χ y) :=
    fun χ ↦ prod_nonneg fun y _ ↦ cellCost_nonneg var hs hw _ _ _
  have hxc : ∀ c : Finset (E × ℕ), 0 ≤ ∏ y ∈ c, x y.1 := fun c ↦ prod_nonneg fun y _ ↦ hx _
  set k := (κ ^ r)⁻¹ with hk
  have hk0 : 0 ≤ k := by positivity
  have hlast : ∀ χ : C → Reason E, (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) *
      ∑ c ∈ (slots E R).powerset, ∑ σ, (∏ y ∈ c, x₁ y.1) * Φ χ c σ ≤
        (2 * μ ^ R) ^ Fintype.card E * ∏ y : C, (cellCost var s w r (2 * K) y.val (χ y) *
          if ∃ e, χ y = .inr (.inr (.inl e)) then k else 1) := fun χ ↦ by
    by_cases hχ : ∀ y e, χ y = .inr (.inr (.inl e)) → e ∈ var y.val.1
    · have h1 := sum_cellCuts_le (D := D) hs hx₁0 hD (fun e ↦ by
        refine le_trans (le_of_eq ?_) (hμ e)
        rw [hD]
        ring) hμ1 hκ1 hκ hr hCR hdisj χ hχ
      rw [prod_mul_distrib]
      have h3 : ∏ y : C, (if ∃ e, χ y = .inr (.inr (.inl e)) then k else 1) =
          k ^ #(uncutCells χ) := by
        rw [← prod_mem_eq_pow (subset_univ _)]
        exact prod_congr rfl fun y _ ↦ by simp [uncutCells]
      rw [h3, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 (hcost χ)
    · push Not at hχ
      obtain ⟨y, e, h1, h3⟩ := hχ
      have h4 : cellCost var s w r (2 * K) y.val (χ y) = 0 := by simp [h1, cellCost, h3]
      rw [prod_eq_zero (mem_univ y) h4, zero_mul, prod_eq_zero (mem_univ y) (by rw [h4, zero_mul]),
        mul_zero]
  calc _ ≤ ∑ g : Fin (R + 1) → E → X, ∑ c ∈ (slots E R).powerset, ∑ χ : C → Reason E,
        ∑ σ : E → Fin (R + 1) → Bool,
          s ^ (2 * Fintype.card E) * Λ ^ R * (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) *
            ((∏ y ∈ c, x y.1) *
              (∏ t ∈ range R, stepWeight bd flat ord r (s ^ (6 * K)) c t (stopped g)) * Φ χ c σ) :=
        sum_le_sum fun g _ ↦ path_le ord hs hw hx hD1 hr hflat hcon hK hΛ hW0 hW hCR hdisj g
    _ = ∑ χ : C → Reason E, ∑ c ∈ (slots E R).powerset, ∑ σ : E → Fin (R + 1) → Bool,
          s ^ (2 * Fintype.card E) * Λ ^ R * (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) *
            ((∏ y ∈ c, x y.1) * (∑ g : Fin (R + 1) → E → X,
              ∏ t ∈ range R, stepWeight bd flat ord r (s ^ (6 * K)) c t (stopped g)) *
                Φ χ c σ) := by
        rw [sum_comm]
        simp only [sum_comm (s := (univ : Finset (Fin (R + 1) → E → X)))]
        rw [sum_comm]
        refine sum_congr rfl fun χ _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun σ _ ↦ ?_
        rw [← mul_sum, ← sum_mul, ← mul_sum]
    _ ≤ ∑ χ : C → Reason E, ∑ c ∈ (slots E R).powerset, ∑ σ : E → Fin (R + 1) → Bool,
          s ^ (2 * Fintype.card E) * Λ ^ R * (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) *
            ((∏ y ∈ c, x y.1) * (q ^ Fintype.card E * Q ^ #c) * Φ χ c σ) := by
        refine sum_le_sum fun χ _ ↦ sum_le_sum fun c hc ↦ sum_le_sum fun σ _ ↦ ?_
        have h1 := hcost χ
        have h3 := hΦ0 χ c σ
        have h4 := sum_stepWeight_le bd flat ord huniq hm (r := r) hz c R (mem_powerset.1 hc)
        have h5 := hxc c
        have h6 : 0 ≤ Λ ^ R := pow_nonneg hΛ R
        gcongr
    _ = (q * s ^ 2) ^ Fintype.card E * Λ ^ R * ∑ χ : C → Reason E,
          (∏ y : C, cellCost var s w r (2 * K) y.val (χ y)) *
            ∑ c ∈ (slots E R).powerset, ∑ σ, (∏ y ∈ c, x₁ y.1) * Φ χ c σ := by
        simp only [mul_sum]
        refine sum_congr rfl fun χ _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun σ _ ↦ ?_
        rw [hx₁, prod_mul_distrib, prod_const, mul_pow q, ← pow_mul]
        ring
    _ ≤ (q * s ^ 2) ^ Fintype.card E * Λ ^ R * ∑ χ : C → Reason E,
          (2 * μ ^ R) ^ Fintype.card E * ∏ y : C, (cellCost var s w r (2 * K) y.val (χ y) *
            if ∃ e, χ y = .inr (.inr (.inl e)) then k else 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ hlast χ)
          (mul_nonneg (by positivity) (pow_nonneg hΛ R))
    _ = (q * s ^ 2 * (2 * μ ^ R)) ^ Fintype.card E * Λ ^ R * ∏ y : C, ∑ ρ : Reason E,
          (cellCost var s w r (2 * K) y.val ρ *
            if ∃ e, ρ = .inr (.inr (.inl e)) then k else 1) := by
        have h1 := (prod_univ_sum (fun _ : C ↦ (univ : Finset (Reason E))) fun y ρ ↦
          cellCost var s w r (2 * K) y.val ρ *
            if ∃ e, ρ = .inr (.inr (.inl e)) then k else 1).symm
        rw [Fintype.piFinset_univ] at h1
        rw [← mul_sum, h1, mul_pow (q * s ^ 2) (2 * μ ^ R)]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (pow_nonneg hΛ R))
        have h1 : #C = Fintype.card C := (Fintype.card_coe C).symm
        rw [h1, ← card_univ, ← prod_const]
        refine prod_le_prod₀ (fun y _ ↦ sum_nonneg fun ρ _ ↦ mul_nonneg
          (cellCost_nonneg var hs hw _ _ _) (by split_ifs <;> [exact hk0; exact zero_le_one]))
            fun y _ ↦ ?_
        exact (le_of_eq (by congr!)).trans (sum_cellCost_le hv hs0 hk0 (2 * K) y.val)

end LinkHistory

end LGT

end
