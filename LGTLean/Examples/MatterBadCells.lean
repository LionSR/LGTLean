/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterReflections

/-!
# The weight of the closed histories with bad cells everywhere, with matter variables

The closed histories of the links and matter variables on the `L × L` torus, `L = 2 ℓ`, with `L`
slabs of `r` steps. In a step a link changes with the rate `x` for each value and a vertex with the
rate `y`; a flat plaquette has the weight `b²` and an aligned link the weight `n⁴`.

* `LGT.MatterCells.total_eq`: the sum over the products of the factors of the cells is that of the
  weights of the histories (`LGT.MatterCells.circleWeight`), restricted to those with bad cells
  where they are prescribed.
* `LGT.MatterCells.sum_badEverywhere_le`: a bound for closed histories with any even number of slabs
  without good cells, for any set of kinds of good cells with an energy inequality.
* `LGT.MatterCells.total_true_le`: the bound of `LGT.LinkHistory.sum_badCells_le` for bad cells
  everywhere, by the plaquettes with two even coordinates, which have no variable in common.
* `LGT.MatterCells.le_total_order`, `LGT.MatterCells.le_total_confinement`,
  `LGT.MatterCells.le_total_higgs`: the total weight is at least that of each of the three phases:
  `b² (1 + q y)`, `(1 + q x)² (1 + q y)` and `b² n⁸` for each plaquette and step, `q = |G|`.
-/

open Finset Function

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ m r : ℕ} [NeZero ℓ] [NeZero m]
  [NeZero r]

/-- The closed histories with `2 m` slabs. -/
abbrev LongHist (G : Type*) (ℓ m r : ℕ) : Type _ := Var (2 * ℓ) × ZMod (2 * m * r) → G

/-- The closed histories with as many slabs as plaquettes in a row. -/
abbrev Hist (G : Type*) (ℓ r : ℕ) : Type _ := LongHist G ℓ ℓ r

/-- The configuration at a time. -/
def conf (g : LongHist G ℓ m r) (t : ZMod (2 * m * r)) (e : Var (2 * ℓ)) : G := g (e, t)

/-- **The weight of a closed history.** -/
def circleWeight (x y b n : ℝ) (g : LongHist G ℓ m r) : ℝ :=
  ∏ t, ((∏ e, (rate x y e + if conf g (t + 1) e = conf g t e then 1 else 0)) *
    weight (b ^ 2) (n ^ 4) (conf g t))

theorem rate_nonneg {L : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : Var L) : 0 ≤ rate x y e := by
  rcases e with e | v
  exacts [hx, hy]

theorem weight_nonneg {L : ℕ} [NeZero L] {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) (U : Var L → G) :
    0 ≤ weight β η U := by
  refine mul_nonneg (prod_nonneg fun p _ ↦ ?_) (prod_nonneg fun e _ ↦ ?_) <;>
    split_ifs <;> positivity

theorem stepProd_nonneg {L : ℕ} [NeZero L] {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (U U' : Var L → G) :
    0 ≤ ∏ e, (rate x y e + if U' e = U e then 1 else 0) := prod_nonneg fun e _ ↦ by
  have := rate_nonneg hx hy e
  split_ifs <;> positivity

theorem circleWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ)
    (g : LongHist G ℓ m r) : 0 ≤ circleWeight x y b n g :=
  prod_nonneg fun t _ ↦ mul_nonneg (stepProd_nonneg hx hy _ _)
    (weight_nonneg (by positivity) (by positivity) _)

/-! ### The product over the cells -/

theorem prod_corners {L : ℕ} [NeZero L] (hL : 2 ≤ L) (f : ZMod L × ZMod L → ℝ)
    (p : ZMod L × ZMod L) : ∏ v ∈ corners p, f v =
      f p * f (p.1 + 1, p.2) * f (p.1 + 1, p.2 + 1) * f (p.1, p.2 + 1) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : p.1 + 1 ≠ p.1 := fun h ↦ one_ne_zero (add_eq_left.1 h)
  have h2 : p.2 + 1 ≠ p.2 := fun h ↦ one_ne_zero (add_eq_left.1 h)
  obtain ⟨m, k⟩ := p
  dsimp only at h1 h2 ⊢
  rw [corners, prod_insert, prod_insert, prod_insert, prod_singleton]
  · ring
  · simp [h1]
  · simp [h2.symm]
  · simp [h1.symm, h2.symm]

/-- Every vertex is in four plaquettes. -/
theorem prod_prod_corners {L : ℕ} [NeZero L] (hL : 2 ≤ L) (f : ZMod L × ZMod L → ℝ) :
    ∏ p, ∏ v ∈ corners p, f v = ∏ v, f v ^ 4 := by
  rw [← prod_four_corners]
  exact prod_congr rfl fun p _ ↦ prod_corners hL f p

theorem prod_timeFactor {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b n : ℝ) (U : Var L → G) :
    (∏ p, timeFactor b n p U) * ∏ p, timeFactor b n p U = weight (b ^ 2) (n ^ 4) U := by
  classical
  unfold timeFactor weight
  rw [prod_mul_distrib, prod_prod_sideSet hL fun e ↦ if Aligned e U then n else 1,
    mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun p _ ↦ ?_) (prod_congr rfl fun e _ ↦ ?_)
  · split_ifs <;> ring
  · split_ifs <;> ring

/-- The factors of the steps, over all plaquettes. -/
theorem prod_stepFactor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ) (g : LongHist G ℓ m r) :
    ∏ t, ∏ p, stepFactor x y b n p (conf g t) (conf g (t + 1)) = circleWeight x y b n g := by
  have h1 : ∀ t, ∏ p, stepFactor x y b n p (conf g t) (conf g (t + 1)) =
      (∏ e, (rate x y e + if conf g (t + 1) e = conf g t e then 1 else 0)) *
        ((∏ p, timeFactor b n p (conf g t)) * ∏ p, timeFactor b n p (conf g (t + 1))) := fun t ↦ by
    unfold stepFactor
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, Fintype.prod_sum_type,
      prod_prod_sideSet two_le fun e ↦
        √(x + if conf g (t + 1) (.inl e) = conf g t (.inl e) then 1 else 0),
      prod_prod_corners two_le fun v ↦
        √√(y + if conf g (t + 1) (.inr v) = conf g t (.inr v) then 1 else 0)]
    congr 2
    · refine prod_congr rfl fun e _ ↦ Real.sq_sqrt ?_
      split_ifs <;> positivity
    · refine prod_congr rfl fun v _ ↦ ?_
      have h2 : 0 ≤ y + if conf g (t + 1) (.inr v) = conf g t (.inr v) then (1 : ℝ) else 0 := by
        split_ifs <;> positivity
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h2]
      rfl
  have h3 : ∏ t, ∏ p, timeFactor b n p (conf g (t + 1)) = ∏ t, ∏ p, timeFactor b n p (conf g t) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m * r))) fun t ↦
      ∏ p, timeFactor b n p (conf g t)
  rw [prod_congr rfl fun t _ ↦ h1 t, circleWeight, prod_mul_distrib, prod_mul_distrib,
    prod_mul_distrib, h3, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun t _ ↦ prod_timeFactor two_le b n _

open scoped Classical in
/-- **The product over the cells is the weight of the history.** -/
theorem prod_cellFactor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ)
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) (g : Hist G ℓ r) :
    ∏ c, cellFactor r x y b n (c 0, c 1) (f c) (slab g (c 2)) =
      if ∀ c, f c = true → IsBad r (c 0, c 1) (slab g (c 2)) then
        circleWeight x y b n g else 0 := by
  unfold cellFactor
  rw [prod_mul_distrib, prod_boole, prod_cells fun p k ↦
    ∏ j ∈ range r, stepFactor x y b n p (slab g k j) (slab g k (j + 1))]
  have h1 : ∏ k, ∏ p, ∏ j ∈ range r, stepFactor x y b n p (slab g k j) (slab g k (j + 1)) =
      circleWeight x y b n g := by
    rw [← prod_stepFactor hx hy, ← prod_slab]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [prod_comm]
    refine prod_congr rfl fun j _ ↦ prod_congr rfl fun p _ ↦ ?_
    have h2 : slab g k (j + 1) = conf g (slabStart ℓ r k + (j : ℕ) + 1) := funext fun e ↦ by
      simp only [slab, conf]
      push_cast
      rw [add_assoc]
    rw [h2]
    rfl
  rw [h1]
  simp only [mem_univ, true_imp_iff]
  split_ifs <;> simp

open scoped Classical in
/-- **The sum over the closed histories with bad cells.** -/
theorem total_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ)
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    total r (cellFactor (G := G) r x y b n) f = ∑ g : Hist G ℓ r,
      if ∀ c, f c = true → IsBad r (c 0, c 1) (slab g (c 2)) then circleWeight x y b n g else 0 :=
  sum_congr rfl fun g _ ↦ prod_cellFactor hx hy b n f g

theorem total_false {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ) :
    total r (cellFactor (G := G) r x y b n) (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) =
      ∑ g : Hist G ℓ r, circleWeight x y b n g := by
  classical
  rw [total_eq hx hy]
  simp

/-! ### Plaquettes without a common variable -/

/-- The parity of a coordinate. -/
def bit (a : ZMod (2 * ℓ)) : ZMod 2 := ZMod.castHom (dvd_two ℓ) (ZMod 2) a

omit [NeZero ℓ] in
theorem bit_add_one (a : ZMod (2 * ℓ)) : bit (a + 1) = bit a + 1 := by simp [bit]

/-- The plaquettes with two even coordinates. -/
def evenCells (ℓ : ℕ) [NeZero ℓ] : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)) :=
  (univ.filter fun a ↦ bit a = 0) ×ˢ univ.filter fun a ↦ bit a = 0

theorem two_mul_card_even : 2 * #(univ.filter fun a : ZMod (2 * ℓ) ↦ bit a = 0) = 2 * ℓ := by
  have h1 : #(univ.filter fun a : ZMod (2 * ℓ) ↦ bit a = 0) =
      #(univ.filter fun a : ZMod (2 * ℓ) ↦ ¬ bit a = 0) := by
    refine card_bij' (fun a _ ↦ a + 1) (fun a _ ↦ a - 1) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
      (fun a _ ↦ by simp) fun a _ ↦ by simp
    · rw [mem_filter, bit_add_one, (mem_filter.1 ha).2]
      exact ⟨mem_univ _, by decide⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 := bit_add_one (a - 1)
      rw [sub_add_cancel] at h2
      have h3 := (mem_filter.1 ha).2
      rw [h2] at h3
      generalize bit (a - 1) = z at h3 ⊢
      revert h3
      revert z
      decide
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (2 * ℓ))))
    fun a ↦ bit a = 0
  rw [card_univ, ZMod.card, ← h1] at h2
  omega

theorem four_mul_card_evenCells : 4 * #(evenCells ℓ) = (2 * ℓ) ^ 2 := by
  have h1 := two_mul_card_even (ℓ := ℓ)
  rw [evenCells, card_product]
  calc _ = (2 * #(univ.filter fun a : ZMod (2 * ℓ) ↦ bit a = 0)) *
        (2 * #(univ.filter fun a : ZMod (2 * ℓ) ↦ bit a = 0)) := by ring
    _ = _ := by rw [h1, sq]

omit [NeZero ℓ] in
theorem eq_of_near {a a' m : ZMod (2 * ℓ)} (ha : bit a = 0) (ha' : bit a' = 0)
    (h : m = a ∨ m = a + 1) (h' : m = a' ∨ m = a' + 1) : a = a' := by
  have h0 : (0 : ZMod 2) + 1 ≠ 0 := by decide
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact h'
  · rw [h', bit_add_one, ha'] at ha
    exact absurd ha h0
  · rw [← h', bit_add_one, ha] at ha'
    exact absurd ha' h0
  · exact add_right_cancel h'

/-- Two such plaquettes have no variable in common. -/
theorem eq_of_mem_var {p p' : ZMod (2 * ℓ) × ZMod (2 * ℓ)} (hp : p ∈ evenCells ℓ)
    (hp' : p' ∈ evenCells ℓ) {e : Var (2 * ℓ)} (he : e ∈ var p) (he' : e ∈ var p') : p = p' := by
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  obtain ⟨h1', h2'⟩ := mem_product.1 hp'
  have key : ∀ p : ZMod (2 * ℓ) × ZMod (2 * ℓ), e ∈ var p →
      ∃ v, (v = Sum.elim Prod.fst id e) ∧ v ∈ corners p := fun p he ↦ by
    rcases e with e | v
    · exact ⟨_, rfl, (ends_mem_corners (inl_mem_var.1 he)).1⟩
    · exact ⟨_, rfl, inr_mem_var.1 he⟩
  obtain ⟨v, hv, hvp⟩ := key p he
  obtain ⟨v', hv', hvp'⟩ := key p' he'
  obtain rfl : v = v' := hv.trans hv'.symm
  have h3 : ∀ p : ZMod (2 * ℓ) × ZMod (2 * ℓ), v ∈ corners p →
      (v.1 = p.1 ∨ v.1 = p.1 + 1) ∧ (v.2 = p.2 ∨ v.2 = p.2 + 1) := fun p h ↦ by
    rcases mem_corners.1 h with h | h | h | h <;> rw [h] <;> simp
  exact Prod.ext (eq_of_near (mem_filter.1 h1).2 (mem_filter.1 h1').2 (h3 p hvp).1 (h3 p' hvp').1)
    (eq_of_near (mem_filter.1 h2).2 (mem_filter.1 h2').2 (h3 p hvp).2 (h3 p' hvp').2)

/-! ### Bad cells everywhere -/

theorem card_var : Fintype.card (Var (2 * ℓ)) = 3 * (2 * ℓ) ^ 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

open scoped Classical in
/-- **The weight of the histories without good cells of the kinds `K`**, for closed histories with
`2 m` slabs, if the energy inequality `hW` holds for these kinds. -/
theorem sum_badEverywhere_le {K : ZMod (2 * ℓ) × ZMod (2 * ℓ) → Finset (Var (2 * ℓ)) → Prop}
    {x y b n s w Λ μ κ A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (hA : A = 1 + x * (Fintype.card G + 5 * s ^ 96))
    (hB : B = 1 + y * (Fintype.card G + 5 * s ^ 96)) (hΛ : 0 ≤ Λ)
    (hW : ∀ (S : Finset (Var (2 * ℓ))) (U : Var (2 * ℓ) → G), (∀ c, Sat c U → bd c ⊆ S) →
      weight (b ^ 2) (n ^ 4) U * ∏ e, (if e ∈ S then 1 else rate A B e) ≤
        Λ ^ Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) *
          w⁻¹ ^ #(LinkHistory.costlyCells bd Sat var con K S U))
    (hμ1 : 1 ≤ μ) (hμA : 1 + 2 * (A - 1) * s⁻¹ ≤ μ)
    (hμB : 1 + 2 * (B - 1) * s⁻¹ ≤ μ) (hκ1 : 1 ≤ κ) (hκA : κ ≤ A) (hκB : κ ≤ B) :
    ∑ g : LongHist G ℓ m r, (if ∀ p n, ∀ O, K p O → O ⊆ var p →
        ¬ LinkHistory.IsGoodCell bd Sat var con (slab g n) p O 0 r then
          circleWeight x y b n g else 0) ≤
      (Fintype.card G * s ^ 2 * (2 * μ ^ (2 * m * r))) ^ (3 * (2 * ℓ) ^ 2) *
        (Λ ^ (2 * ℓ) ^ 2) ^ (2 * m * r) *
          (s⁻¹ + (w ^ r)⁻¹ + 8 * (κ ^ r)⁻¹ + 8 * (s ^ 32)⁻¹) ^ (#(evenCells ℓ) * (2 * m)) := by
  classical
  have hr : 0 < r := NeZero.pos r
  have hs0 : 0 < s := one_pos.trans_le hs
  set R := 2 * m * r with hR
  have hcardP : Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) = (2 * ℓ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  set C : Finset ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ℕ) := evenCells ℓ ×ˢ range (2 * m) with hC
  have hCR : ∀ y ∈ C, r * (y.2 + 1) ≤ R := fun y hy ↦ by
    rw [hR, mul_comm]
    exact Nat.mul_le_mul_right r (mem_range.1 (mem_product.1 hy).2)
  have key := LinkHistory.sum_badCells_le (X := G) (bd := bd (L := 2 * ℓ)) (flat := Sat (G := G))
    (var := var) (con := con) (kinds := K) (C := C) (r := r) (R := R) (D := rate A B)
    (x := rate x y) (m := 4) (K := 16) (v := 8) (W := weight (b ^ 2) (n ^ 4))
    (Λ := Λ ^ (2 * ℓ) ^ 2) hs hw (rate_nonneg hx hy) hr
    (fun e ↦ by
      rcases e with e | v
      · exact hA.trans (by norm_num [rate])
      · exact hB.trans (by norm_num [rate])) hμ1
    (fun e ↦ by
      rcases e with e | v
      exacts [hμA, hμB]) hκ1
    (fun e ↦ by
      rcases e with e | v
      exacts [hκA, hκB])
    (fun c U U' h ↦ sat_congr c U U' h)
    (fun c e he U a a' h h' ↦ sat_unique two_le c e he U a a' h h')
    bd_subset_var (card_var_le two_le) (fun e ↦ by convert card_con_le e) card_nearLinks_le
    (by positivity) (weight_nonneg (by positivity) (by positivity))
    (fun S U hS ↦ by
      rw [← hcardP]
      convert hW S U hS) hCR
    fun c hc c' hc' h2 e he he' ↦ Prod.ext (eq_of_mem_var (mem_product.1 hc).1
      (mem_product.1 hc').1 he he') h2
  have hCc : #C = #(evenCells ℓ) * (2 * m) := by rw [hC, card_product, card_range]
  rw [hCc, card_var] at key
  refine le_trans ?_ (key.trans_eq (by rw [hR]; norm_num))
  -- a closed history as a path
  set Φ : LongHist G ℓ m r → Fin (R + 1) → Var (2 * ℓ) → G := fun g i e ↦ g (e, ((i : ℕ) : ZMod R))
    with hΦ
  have hΦs : ∀ g t, t ≤ R → stopped (Φ g) t = conf g (t : ZMod R) := fun g t ht ↦ by
    rw [stopped_of_le _ ht]
    rfl
  have hinj : Injective Φ := fun g g' h ↦ by
    funext ⟨e, t⟩
    have h1 := congrFun (congrFun h ⟨t.val, (ZMod.val_lt t).trans (Nat.lt_succ_self R)⟩) e
    simp only [hΦ, ZMod.natCast_zmod_val] at h1
    exact h1
  have hweight : ∀ g : LongHist G ℓ m r, ∏ t ∈ range R,
      ((∏ e, (rate x y e + if stopped (Φ g) (t + 1) e = stopped (Φ g) t e then 1 else 0)) *
        weight (b ^ 2) (n ^ 4) (stopped (Φ g) (t + 1))) = circleWeight x y b n g := fun g ↦ by
    have h1 : ∏ t ∈ range R,
        ((∏ e, (rate x y e + if stopped (Φ g) (t + 1) e = stopped (Φ g) t e then 1 else 0)) *
          weight (b ^ 2) (n ^ 4) (stopped (Φ g) (t + 1))) =
        ∏ t ∈ range R, (fun t : ZMod R ↦
          (∏ e, (rate x y e + if conf g (t + 1) e = conf g t e then 1 else 0)) *
            weight (b ^ 2) (n ^ 4) (conf g (t + 1))) (t : ZMod R) :=
      prod_congr rfl fun t ht ↦ by
        have h2 := mem_range.1 ht
        have h3 : stopped (Φ g) (t + 1) = conf g ((t : ZMod R) + 1) := by
          rw [hΦs g _ h2, Nat.cast_succ]
        rw [hΦs g t h2.le, h3]
    refine h1.trans ((prod_range_eq R fun t : ZMod R ↦
      (∏ e, (rate x y e + if conf g (t + 1) e = conf g t e then 1 else 0)) *
        weight (b ^ 2) (n ^ 4) (conf g (t + 1))).trans ?_)
    rw [circleWeight, prod_mul_distrib, prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod R)) fun t ↦
      weight (b ^ 2) (n ^ 4) (conf g t)
  set T : (Fin (R + 1) → Var (2 * ℓ) → G) → ℝ := fun γ ↦
    if ∀ c ∈ C, LinkHistory.IsBadCellAt bd Sat var con K r (stopped γ) c then
      ∏ t ∈ range R, ((∏ e, (rate x y e + if stopped γ (t + 1) e = stopped γ t e then 1 else 0)) *
        weight (b ^ 2) (n ^ 4) (stopped γ (t + 1))) else 0 with hT
  have hT0 : ∀ γ, 0 ≤ T γ := fun γ ↦ by
    simp only [hT]
    split_ifs
    · exact prod_nonneg fun t _ ↦ mul_nonneg (stepProd_nonneg hx hy _ _)
        (weight_nonneg (by positivity) (by positivity) _)
    · exact le_rfl
  calc _ ≤ ∑ g : LongHist G ℓ m r, T (Φ g) := sum_le_sum fun g _ ↦ by
        split_ifs with h
        · refine le_of_eq ?_
          simp only [hT]
          rw [ite_eq_left, hweight]
          intro c hc O hO hOs hg
          refine h c.1 (c.2 : ZMod (2 * m)) O hO hOs ?_
          have h2 : ∀ j ≤ r, slab g ((c.2 : ℕ) : ZMod (2 * m)) j =
              stopped (Φ g) (r * c.2 + j) := fun j hj ↦ by
            rw [hΦs g _ (le_trans (by rw [Nat.mul_succ]; omega) (hCR c hc))]
            funext e
            simp only [slab, conf, slabStart_natCast]
            push_cast
            exact congrArg (fun z ↦ g (e, z)) (by ring)
          refine (isGoodCell_congr hOs fun j hj e _ ↦ congrFun (h2 j hj) e).2 ?_
          refine ⟨fun t _ ht ↦ ?_, fun e he heO ↦ ?_⟩
          · exact hg.1 (r * c.2 + t) (Nat.le_add_right _ _) (by rw [Nat.mul_succ]; omega)
          · have h3 := hg.2 e he heO
            rw [Nat.mul_succ] at h3
            exact h3
        · exact hT0 _
    _ = ∑ γ ∈ univ.image Φ, T γ := (sum_image fun g _ g' _ h ↦ hinj h).symm
    _ ≤ ∑ γ, T γ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun γ _ _ ↦ hT0 γ
    _ ≤ _ := by
        refine le_of_eq (sum_congr rfl fun γ _ ↦ ?_)
        simp only [hT]

/-- **The weight of the histories with bad cells everywhere.** -/
theorem total_true_le {x y b n s w Λ μ κ A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (hA : A = 1 + x * (Fintype.card G + 5 * s ^ 96))
    (hB : B = 1 + y * (Fintype.card G + 5 * s ^ 96))
    (h1 : b ^ 2 * B ≤ Λ) (h2 : A ^ 2 * B ≤ Λ) (h3 : b ^ 2 * (n ^ 4) ^ 2 ≤ Λ)
    (hwb : w ^ 4 ≤ b ^ 2) (hwB : w ^ 4 ≤ B) (hμ1 : 1 ≤ μ) (hμA : 1 + 2 * (A - 1) * s⁻¹ ≤ μ)
    (hμB : 1 + 2 * (B - 1) * s⁻¹ ≤ μ) (hκ1 : 1 ≤ κ) (hκA : κ ≤ A) (hκB : κ ≤ B) :
    total r (cellFactor (G := G) r x y b n) (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      (Fintype.card G * s ^ 2 * (2 * μ ^ (2 * ℓ * r))) ^ (3 * (2 * ℓ) ^ 2) *
        (Λ ^ (2 * ℓ) ^ 2) ^ (2 * ℓ * r) *
          (s⁻¹ + (w ^ r)⁻¹ + 8 * (κ ^ r)⁻¹ + 8 * (s ^ 32)⁻¹) ^ (#(evenCells ℓ) * (2 * ℓ)) := by
  classical
  have hβ : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have hη : 1 ≤ n ^ 4 := one_le_pow₀ hn
  have hA1 : 1 ≤ A := by rw [hA]; exact le_add_of_nonneg_right (by positivity)
  have hB1 : 1 ≤ B := by rw [hB]; exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (sum_badEverywhere_le (m := ℓ) (K := Kind) hx hy hs hw hA hB
    (le_trans (by positivity) h1)
    (fun S U hS ↦ weight_mul_le hβ hη hA1 hB1 h1 h2 h3 hw hwb hwB S U hS) hμ1 hμA hμB hκ1 hκA hκB)
  rw [total_eq hx hy]
  refine sum_le_sum fun g _ ↦ ?_
  split_ifs with h h'
  · exact le_rfl
  · exact (h' fun p n O hO _ ↦ h ![p.1, p.2, n] rfl O hO).elim
  · exact circleWeight_nonneg hx hy b n g
  · exact le_rfl

/-! ### The weight of all histories -/

/-- The histories of independent variables. -/
theorem le_sum_steps {V : Type*} [Fintype V] [DecidableEq V] (R : ℕ) [NeZero R] {z : V → ℝ}
    (hz : ∀ e, 0 ≤ z e) : ∏ e, (1 + Fintype.card G * z e) ^ R ≤
      ∑ g : V × ZMod R → G, ∏ t, ∏ e, (z e + if g (e, t + 1) = g (e, t) then 1 else 0) := by
  have h1 : ∑ g : V × ZMod R → G, ∏ t, ∏ e, (z e + if g (e, t + 1) = g (e, t) then 1 else 0) =
      ∑ γ : V → ZMod R → G, ∏ e, ∏ t, (z e + if γ e (t + 1) = γ e t then 1 else 0) :=
    Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun g ↦ prod_comm
  have h3 := (prod_univ_sum (fun _ : V ↦ (univ : Finset (ZMod R → G))) fun e γ ↦
    ∏ t, (z e + if γ (t + 1) = γ t then 1 else 0)).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h1, h3]
  exact prod_le_prod₀ (fun e _ ↦ pow_nonneg (by have := hz e; positivity) _)
    fun e _ ↦ le_sum_link R (z e)

theorem one_le_weight {L : ℕ} [NeZero L] {β η : ℝ} (hβ : 1 ≤ β) (hη : 1 ≤ η) (U : Var L → G) :
    1 ≤ weight β η U := by
  refine one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun p _ ↦ ?_) (one_le_prod₀ fun e _ ↦ ?_) <;>
    split_ifs <;> first | exact le_rfl | assumption

theorem sum_circleWeight_pos {x y b n : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hn : 0 < n) :
    0 < ∑ g : LongHist G ℓ m r, circleWeight x y b n g := by
  refine sum_pos (fun g _ ↦ prod_pos fun t _ ↦ mul_pos (prod_pos fun e _ ↦ ?_) (mul_pos
    (prod_pos fun p _ ↦ ?_) (prod_pos fun e _ ↦ ?_))) univ_nonempty
  · have h1 : 0 < rate x y e := by
      rcases e with e | v
      exacts [hx, hy]
    split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs <;> positivity

/-- **Confinement**: all variables are independent. -/
theorem le_total_confinement {x y b n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (((1 + Fintype.card G * x) ^ 2 * (1 + Fintype.card G * y)) ^ (2 * ℓ) ^ 2) ^ (2 * m * r) ≤
      ∑ g : LongHist G ℓ m r, circleWeight x y b n g := by
  refine le_trans (le_of_eq ?_) ((le_sum_steps (G := G) (V := Var (2 * ℓ)) (2 * m * r)
    (rate_nonneg hx hy)).trans (sum_le_sum fun g _ ↦ prod_le_prod₀
      (fun t _ ↦ stepProd_nonneg hx hy _ _) fun t _ ↦ le_mul_of_one_le_right
        (stepProd_nonneg hx hy _ _) (one_le_weight (one_le_pow₀ hb) (one_le_pow₀ hn) _)))
  rw [prod_pow, Fintype.prod_sum_type]
  simp only [rate, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_prod, ZMod.card,
    Fintype.card_bool]
  congr 1
  rw [mul_pow, ← pow_mul]
  congr 2 <;> ring

/-- **The Higgs phase**: all variables are trivial. -/
theorem le_total_higgs {x y b n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ((b ^ 2 * (n ^ 4) ^ 2) ^ (2 * ℓ) ^ 2) ^ (2 * m * r) ≤
      ∑ g : LongHist G ℓ m r, circleWeight x y b n g := by
  classical
  refine le_trans ?_ (single_le_sum (fun g _ ↦ circleWeight_nonneg hx hy b n g)
    (mem_univ (1 : LongHist G ℓ m r)))
  have h1 : ∀ t, weight (b ^ 2) (n ^ 4) (conf (1 : LongHist G ℓ m r) t) =
      (b ^ 2 * (n ^ 4) ^ 2) ^ (2 * ℓ) ^ 2 := fun t ↦ by
    have h2 : ∀ p, Flat p (fun e ↦ conf (1 : LongHist G ℓ m r) t (.inl e)) := fun p ↦ by
      rw [flat_iff]
      simp [conf]
    have h3 : ∀ e, Aligned e (conf (1 : LongHist G ℓ m r) t) := fun e ↦ by simp [Aligned, conf]
    simp only [weight, h2, h3, ite_true, prod_const, card_univ, Fintype.card_prod, ZMod.card,
      Fintype.card_bool]
    rw [mul_pow (b ^ 2), ← pow_mul (n ^ 4) 2]
    congr 2 <;> ring
  rw [circleWeight, prod_mul_distrib]
  simp only [h1, prod_const, card_univ, ZMod.card]
  refine le_mul_of_one_le_left (by positivity) (one_le_prod₀ fun t _ ↦ one_le_prod₀ fun e _ ↦ ?_)
  have := rate_nonneg hx hy e
  simp [conf, this]

/-- **Topological order**: trivial links and independent matter variables. -/
theorem le_total_order {x y b n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ((b ^ 2 * (1 + Fintype.card G * y)) ^ (2 * ℓ) ^ 2) ^ (2 * m * r) ≤
      ∑ g : LongHist G ℓ m r, circleWeight x y b n g := by
  classical
  set Ψ : ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ZMod (2 * m * r) → G) → LongHist G ℓ m r := fun φ i ↦
    Sum.elim (fun _ ↦ 1) (fun v ↦ φ (v, i.2)) i.1 with hΨ
  have hinj : Injective Ψ := fun φ φ' h ↦ by
    funext ⟨v, t⟩
    exact congrFun h (.inr v, t)
  have h1 := le_sum_steps (G := G) (V := ZMod (2 * ℓ) × ZMod (2 * ℓ)) (2 * m * r)
    (z := fun _ ↦ y) fun _ ↦ hy
  calc _ = (b ^ 2) ^ ((2 * ℓ) ^ 2 * (2 * m * r)) *
        ∏ _v : ZMod (2 * ℓ) × ZMod (2 * ℓ), (1 + Fintype.card G * y) ^ (2 * m * r) := by
        rw [prod_const, card_univ, Fintype.card_prod, ZMod.card, mul_pow, mul_pow, ← pow_mul,
          ← pow_mul, ← pow_mul, ← sq, ← pow_mul, mul_comm (2 * m * r) ((2 * ℓ) ^ 2)]
    _ ≤ (b ^ 2) ^ ((2 * ℓ) ^ 2 * (2 * m * r)) *
        ∑ φ : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ZMod (2 * m * r) → G,
          ∏ t, ∏ v, (y + if φ (v, t + 1) = φ (v, t) then 1 else 0) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ∑ φ, circleWeight x y b n (Ψ φ) := by
        rw [mul_sum]
        refine sum_le_sum fun φ _ ↦ ?_
        have h0 : (b ^ 2) ^ ((2 * ℓ) ^ 2 * (2 * m * r)) =
            ∏ _t : ZMod (2 * m * r), (b ^ 2) ^ (2 * ℓ) ^ 2 := by
          rw [prod_const, card_univ, ZMod.card, pow_mul]
        rw [circleWeight, h0, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun t _ ↦ mul_nonneg (by positivity) (prod_nonneg fun v _ ↦ by
          split_ifs <;> positivity)) fun t _ ↦ ?_
        rw [mul_comm]
        refine mul_le_mul ?_ ?_ (by positivity) (stepProd_nonneg hx hy _ _)
        · rw [Fintype.prod_sum_type]
          refine le_mul_of_one_le_left (prod_nonneg fun v _ ↦ by split_ifs <;> positivity)
            (one_le_prod₀ fun e _ ↦ ?_)
          simp [conf, hΨ, rate, hx]
        · have h2 : ∀ p, Flat p (fun e ↦ conf (Ψ φ) t (.inl e)) := fun p ↦ by
            rw [flat_iff]
            simp [conf, hΨ]
          simp only [weight, h2, ite_true, prod_const, card_univ, Fintype.card_prod, ZMod.card]
          rw [← sq]
          refine le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun e _ ↦ ?_)
          split_ifs
          exacts [one_le_pow₀ hn, le_rfl]
    _ = ∑ g ∈ univ.image Ψ, circleWeight x y b n g := (sum_image fun φ _ φ' _ h ↦ hinj h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ ↦
        circleWeight_nonneg hx hy b n g

end LGT.MatterCells

end
