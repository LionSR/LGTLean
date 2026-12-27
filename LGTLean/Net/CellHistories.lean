/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkHistorySum

/-!
# Histories with several kinds of good cells

The histories of `LGTLean/Net/LinkHistories.lean`: variables `e ∈ E` with values in a set `X` with
`q` elements, and constraints `p ∈ P` on the variables `bd p`. Here every variable has its own rate
`x e`, every configuration `g` a weight `W g`, and there may be more than two phases.

A *cell* `y` has a set `var y` of variables and a set `con y` of constraints on them. The *kinds* of
the good cells are given by sets `O ⊆ var y` with `kinds y O`: a cell is good of the kind `O` in a
slab (`LGT.LinkHistory.IsGoodCell`) if the variables in `O` do not change, all others are different
at the ends of the slab, and a constraint of the cell is satisfied exactly if all its variables are
in `O`, all the time. For links and plaquettes there are two kinds, `∅` and all four links. With
constraints between links and vertices there can be a third one.

* `LGT.LinkHistory.IsCostly`: for the set `S` of the variables that are of the ordered type, the
  cell has no kind, or a constraint on variables in `S` is not satisfied.
* `LGT.LinkHistory.exists_cellReason`: **a cell that is not good has a reason**: a marked cut; or
  it is costly during the whole slab; or a variable of the disordered type has no cut, or a special
  one.
* `LGT.LinkHistory.cellWeight_le`: **the weight of one history with bad cells**, if the weights `W`
  satisfy an *energy inequality*: if all variables of the satisfied constraints are in `S`, then
  `W g · ∏_{e ∉ S} D e ≤ Λ w ^ (- #(costly cells))`. This is a statement on one configuration `g`
  and one set `S`. `Λ` is the weight of the best phase for one step, and `D e` the weight of a
  variable of the disordered type.

The sum over the histories is in `LGTLean/Net/CellHistorySum.lean`.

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
  [Fintype Y] {R : ℕ} (bd : P → Finset E) (flat : P → (E → X) → Prop) (ord : E ↪ ℕ)
  (var : Y → Finset E) (con : Y → Finset P) (kinds : Y → Finset E → Prop)

/-! ### Good and costly cells -/

/-- **A good cell of the kind `O`** between the times `a` and `b`. -/
def IsGoodCell (g : ℕ → E → X) (y : Y) (O : Finset E) (a b : ℕ) : Prop :=
  (∀ t, a ≤ t → t ≤ b → (∀ e ∈ O, g t e = g a e) ∧ ∀ p ∈ con y, flat p (g t) ↔ bd p ⊆ O) ∧
    ∀ e ∈ var y, e ∉ O → g b e ≠ g a e

/-- **The cell costs energy**, if `S` are the variables of the ordered type. -/
def IsCostly (y : Y) (S : Finset E) (g : E → X) : Prop :=
  ¬ kinds y (var y ∩ S) ∨ ∃ p ∈ con y, bd p ⊆ S ∧ ¬ flat p g

open scoped Classical in
/-- The variables of the ordered type. -/
def orderedSet (H : LinkHistory E X R) (t : ℕ) : Finset E :=
  univ.filter fun e ↦ H.IsOrdered bd flat e t

theorem mem_orderedSet {H : LinkHistory E X R} {t : ℕ} {e : E} :
    e ∈ orderedSet bd flat H t ↔ H.IsOrdered bd flat e t := by
  classical
  simp [orderedSet]

/-- The reason `ρ` holds for the cell `y` in the slab `n`. -/
def CellHolds (H : LinkHistory E X R) (r : ℕ) (x : Y × ℕ) : Reason E → Prop
  | .inl _ => ∃ e ∈ var x.1, ∃ t, t / r = x.2 ∧ (e, t) ∈ H.marked bd flat
  | .inr (.inl _) => ∀ t, t / r = x.2 →
      IsCostly bd flat var con kinds x.1 (orderedSet bd flat H (t + 1)) (H.config (t + 1))
  | .inr (.inr (.inl e)) => e ∈ var x.1 ∧ ∀ t, t / r = x.2 → ¬ H.IsOrdered bd flat e t ∧
      ¬ H.IsOrdered bd flat e (t + 1) ∧ (e, t) ∉ H.cuts
  | .inr (.inr (.inr e)) => e ∈ var x.1 ∧ ∃ t, t / r = x.2 ∧ (e, t) ∈ H.cuts ∧
      IsSpecial bd flat ord r H.config e t

/-- **Every bad cell has a reason.** -/
theorem exists_cellReason (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (hcon : ∀ y, ∀ p ∈ con y, bd p ⊆ var y) {r : ℕ} (hr : 0 < r)
    (H : LinkHistory E X R) {x : Y × ℕ} (hx : r * (x.2 + 1) ≤ R)
    (hbad : ∀ O, kinds x.1 O → O ⊆ var x.1 →
      ¬ IsGoodCell bd flat var con H.config x.1 O (r * x.2) (r * (x.2 + 1))) :
    ∃ ρ, CellHolds bd flat ord var con kinds H r x ρ := by
  classical
  obtain ⟨y, n⟩ := x
  dsimp only at hx hbad ⊢
  set a := r * n with ha
  set b := r * (n + 1) with hb
  have hab : a ≤ b := Nat.mul_le_mul_left _ n.le_succ
  have hs : ∀ t, t / r = n ↔ a ≤ t ∧ t < b := fun t ↦ div_eq_iff_slab hr
  by_cases hα : ∃ e ∈ var y, ∃ t, a ≤ t ∧ t < b ∧ (e, t) ∈ H.marked bd flat
  · obtain ⟨e, he, t, h1, h2, h3⟩ := hα
    exact ⟨.inl (), e, he, t, (hs t).2 ⟨h1, h2⟩, h3⟩
  push Not at hα
  -- the types are constant
  have hty : ∀ e ∈ var y, ∀ t, a ≤ t → t ≤ b →
      (H.IsOrdered bd flat e t ↔ H.IsOrdered bd flat e a) := fun e he t hat ↦ by
    induction t, hat using Nat.le_induction with
    | base => exact fun _ ↦ Iff.rfl
    | succ t hat ih =>
      intro htb
      rw [← ih (Nat.le_of_succ_le htb)]
      by_cases hc : (e, t) ∈ H.cuts
      · have h1 := hα e he t hat htb
        rw [marked, mem_filter] at h1
        push Not at h1
        exact iff_of_false (h1 hc).2 (h1 hc).1
      · have h1 : H.Uncut e t (t + 1) := fun k h2 h3 ↦ by rwa [show k = t by omega]
        exact ⟨fun h ↦ h.of_uncut (by simpa using h1), fun h ↦ h.of_uncut (by simpa using h1)⟩
  -- a variable of the ordered type has no cut
  have hun : ∀ e ∈ var y, H.IsOrdered bd flat e a → H.Uncut e a b := fun e he h k h1 h2 h3 ↦
    hα e he k h1 h2 (mem_filter.2 ⟨h3, .inl ((hty e he k h1 h2.le).2 h)⟩)
  have hc : ∀ e ∈ var y, H.IsOrdered bd flat e a → ∀ t, a ≤ t → t ≤ b →
      H.config t e = H.config a e := fun e he h t h1 h2 ↦
    Uncut.config_eq (fun k h3 h4 ↦ hun e he h k h3 (h4.trans_le h2)) h1
  set S := var y ∩ orderedSet bd flat H a with hS
  have hSt : ∀ t, a ≤ t → t ≤ b → var y ∩ orderedSet bd flat H t = S := fun t h1 h2 ↦ by
    ext e
    rw [hS, mem_inter, mem_inter, mem_orderedSet, mem_orderedSet]
    exact and_congr_right fun he ↦ hty e he t h1 h2
  by_cases hk : kinds y S
  swap
  · refine ⟨.inr (.inl ()), fun t ht ↦ .inl ?_⟩
    have h1 := (hs t).1 ht
    rwa [hSt (t + 1) (h1.1.trans t.le_succ) h1.2]
  by_cases hp : ∃ p ∈ con y, bd p ⊆ S ∧ ¬ flat p (H.config a)
  · obtain ⟨p, hpc, h1, h2⟩ := hp
    refine ⟨.inr (.inl ()), fun t ht ↦ .inr ⟨p, hpc, fun e he ↦ ?_, fun h ↦ h2 ?_⟩⟩
    · have h3 := (hs t).1 ht
      have h4 := h1 he
      rw [← hSt (t + 1) (h3.1.trans t.le_succ) h3.2] at h4
      exact (mem_inter.1 h4).2
    · have h3 := (hs t).1 ht
      refine hflat p _ _ (fun e he ↦ ?_) h
      have h4 := mem_inter.1 (h1 he)
      exact hc e h4.1 ((mem_orderedSet bd flat).1 h4.2) _ (h3.1.trans t.le_succ) h3.2
  push Not at hp
  -- the satisfied constraints
  have hsat : ∀ t, a ≤ t → t ≤ b → ∀ p ∈ con y, flat p (H.config t) ↔ bd p ⊆ S :=
    fun t h1 h2 p hpc ↦ by
      constructor
      · intro h e he
        rw [← hSt t h1 h2]
        exact mem_inter.2 ⟨hcon y p hpc he, (mem_orderedSet bd flat).2
          (isOrdered_of_flat (h2.trans hx) he h)⟩
      · intro h
        refine hflat p _ _ (fun e he ↦ ?_) (hp p hpc h)
        have h4 := mem_inter.1 (h he)
        exact (hc e h4.1 ((mem_orderedSet bd flat).1 h4.2) t h1 h2).symm
  have hgood := hbad S hk inter_subset_left
  obtain ⟨e, he, heS, h3⟩ : ∃ e ∈ var y, e ∉ S ∧ H.config b e = H.config a e := by
    by_contra! h
    exact hgood ⟨fun t h1 h2 ↦ ⟨fun e he ↦ hc e (mem_inter.1 he).1
      ((mem_orderedSet bd flat).1 (mem_inter.1 he).2) t h1 h2, hsat t h1 h2⟩, h⟩
  have hD : ∀ t, a ≤ t → t ≤ b → ¬ H.IsOrdered bd flat e t := fun t h1 h2 h ↦
    heS (mem_inter.2 ⟨he, (mem_orderedSet bd flat).2 ((hty e he t h1 h2).1 h)⟩)
  have huncut : H.Uncut e a b → ∃ ρ, CellHolds bd flat ord var con kinds H r (y, n) ρ := fun h ↦
    ⟨.inr (.inr (.inl e)), he, fun t ht ↦ by
      have h1 := (hs t).1 ht
      exact ⟨hD t h1.1 h1.2.le, hD (t + 1) (h1.1.trans t.le_succ) h1.2, h t h1.1 h1.2⟩⟩
  rcases H.exists_last_cut e b with h5 | ⟨k, hk, h5, h6⟩
  · exact huncut fun k _ h7 ↦ h5 k (Nat.zero_le _) h7
  by_cases hka : a ≤ k
  · refine ⟨.inr (.inr (.inr e)), he, k, (hs k).2 ⟨hka, hk⟩, h5, .inr ?_⟩
    rw [(hs k).2 ⟨hka, hk⟩, ← h3, h6.config_eq hk]
  · exact huncut fun j h7 h8 ↦ h6 j (by omega) h8

/-! ### Counting the reasons -/

section Reasons

variable {r : ℕ} {C : Finset (Y × ℕ)}
  (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ var x.1, e ∈ var y.1 → x = y)

open scoped Classical in
/-- The cells with a marked cut as reason. -/
def markedSet (χ : C → Reason E) : Finset C := univ.filter fun x ↦ χ x = .inl ()

open scoped Classical in
/-- The cells that cost energy. -/
def costlySet (χ : C → Reason E) : Finset C := univ.filter fun x ↦ χ x = .inr (.inl ())

open scoped Classical in
/-- The cells with a variable without a cut as reason. -/
def uncutSet (χ : C → Reason E) : Finset C := univ.filter fun x ↦ ∃ e, χ x = .inr (.inr (.inl e))

open scoped Classical in
/-- The cells with a special cut as reason. -/
def specialSet (χ : C → Reason E) : Finset C := univ.filter fun x ↦ ∃ e, χ x = .inr (.inr (.inr e))

open scoped Classical in
/-- The slots without a cut that are the reasons of cells. -/
def uncutTimes (χ : C → Reason E) (R r : ℕ) : Finset (E × ℕ) :=
  (slots E R).filter fun y ↦ ∃ x : C, χ x = .inr (.inr (.inl y.1)) ∧ y.2 / r = x.val.2

include hdisj in
theorem card_markedSet_le (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, CellHolds bd flat ord var con kinds H r x.val (χ x)) :
    #(markedSet χ) ≤ #(H.marked bd flat) := by
  classical
  refine card_le_card_of_forall_subsingleton
    (fun x y ↦ y.1 ∈ var x.val.1 ∧ y.2 / r = x.val.2) (fun x hx ↦ ?_) fun y _ x hx x' hx' ↦ ?_
  · have h1 := h x
    rw [(mem_filter.1 hx).2] at h1
    obtain ⟨e, he, t, ht, h2⟩ := h1
    exact ⟨(e, t), h2, he, ht⟩
  · exact Subtype.ext
      (hdisj _ x.property _ x'.property (hx.2.2.symm.trans hx'.2.2) _ hx.2.1 hx'.2.1)

include hdisj in
theorem card_specialSet_le (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, CellHolds bd flat ord var con kinds H r x.val (χ x)) :
    #(specialSet χ) ≤ #(specialCuts bd flat ord H r) := by
  classical
  refine card_le_card_of_forall_subsingleton
    (fun x y ↦ y.1 ∈ var x.val.1 ∧ y.2 / r = x.val.2) (fun x hx ↦ ?_) fun y _ x hx x' hx' ↦ ?_
  · obtain ⟨e, he⟩ := (mem_filter.1 hx).2
    have h1 := h x
    rw [he] at h1
    obtain ⟨h2, t, ht, h3, h4⟩ := h1
    exact ⟨(e, t), mem_filter.2 ⟨h3, h4⟩, h2, ht⟩
  · exact Subtype.ext
      (hdisj _ x.property _ x'.property (hx.2.2.symm.trans hx'.2.2) _ hx.2.1 hx'.2.1)

open scoped Classical in
/-- The costly cells at a time. -/
def costlyCells (S : Finset E) (g : E → X) : Finset Y :=
  univ.filter fun y ↦ IsCostly bd flat var con kinds y S g

theorem card_costlySet_le (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, CellHolds bd flat ord var con kinds H r x.val (χ x)) :
    r * #(costlySet χ) ≤ ∑ t ∈ range R,
      #(costlyCells bd flat var con kinds (orderedSet bd flat H (t + 1)) (H.config (t + 1))) := by
  classical
  calc r * #(costlySet χ) = #(costlySet χ ×ˢ range r) := by
        rw [card_product, card_range, mul_comm]
    _ ≤ #((range R).sigma fun t ↦ costlyCells bd flat var con kinds
          (orderedSet bd flat H (t + 1)) (H.config (t + 1))) := by
        refine card_le_card_of_forall_subsingleton
          (fun x y ↦ y.1 = r * x.1.val.2 + x.2 ∧ y.2 = x.1.val.1) (fun x hx ↦ ?_)
            fun y _ x hx x' hx' ↦ ?_
        · obtain ⟨h1, h2⟩ := mem_product.1 hx
          have h3 := h x.1
          rw [(mem_filter.1 h1).2] at h3
          have hj := mem_range.1 h2
          exact ⟨⟨r * x.1.val.2 + x.2, x.1.val.1⟩, mem_sigma.2
            ⟨mem_range.2 (mul_add_lt_slab hj (hCR _ x.1.property)),
              mem_filter.2 ⟨mem_univ _, h3 _ (mul_add_div_slab hr hj)⟩⟩, rfl, rfl⟩
        · have hj := mem_range.1 (mem_product.1 hx.1).2
          have hj' := mem_range.1 (mem_product.1 hx'.1).2
          have h1 := hx.2.1.symm.trans hx'.2.1
          have h2 : x.1.val.2 = x'.1.val.2 := (mul_add_div_slab hr hj).symm.trans
            ((congrArg (· / r) h1).trans (mul_add_div_slab hr hj'))
          refine Prod.ext (Subtype.ext (Prod.ext (hx.2.2.symm.trans hx'.2.2) h2)) ?_
          rw [h2] at h1
          exact Nat.add_left_cancel h1
    _ = _ := by rw [card_sigma]

include hdisj in
theorem card_uncutSet_le (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) {χ : C → Reason E}
    (h : ∀ x e, χ x = .inr (.inr (.inl e)) → e ∈ var x.val.1) :
    r * #(uncutSet χ) ≤ #(uncutTimes χ R r) := by
  classical
  calc r * #(uncutSet χ) = #(uncutSet χ ×ˢ range r) := by
        rw [card_product, card_range, mul_comm]
    _ ≤ _ := by
        refine card_le_card_of_forall_subsingleton
          (fun x y ↦ χ x.1 = .inr (.inr (.inl y.1)) ∧ y.2 = r * x.1.val.2 + x.2) (fun x hx ↦ ?_)
            fun y _ x hx x' hx' ↦ ?_
        · obtain ⟨h1, h2⟩ := mem_product.1 hx
          obtain ⟨e, he⟩ := (mem_filter.1 h1).2
          have hj := mem_range.1 h2
          exact ⟨(e, r * x.1.val.2 + x.2), mem_filter.2
            ⟨mem_slots.2 (mul_add_lt_slab hj (hCR _ x.1.property)), x.1, he,
              mul_add_div_slab hr hj⟩, he, rfl⟩
        · have hj := mem_range.1 (mem_product.1 hx.1).2
          have hj' := mem_range.1 (mem_product.1 hx'.1).2
          have h1 := hx.2.2.symm.trans hx'.2.2
          have h2 : x.1.val.2 = x'.1.val.2 := (mul_add_div_slab hr hj).symm.trans
            ((congrArg (· / r) h1).trans (mul_add_div_slab hr hj'))
          refine Prod.ext (Subtype.ext (hdisj _ x.1.property _ x'.1.property h2 y.1
            (h _ _ hx.2.1) (h _ _ hx'.2.1))) ?_
          rw [h2] at h1
          exact Nat.add_left_cancel h1

/-! ### The weight of one history -/

variable (s w : ℝ) (D : E → ℝ)

open scoped Classical in
/-- The cost of a reason. `ℓ` is the exponent of a special cut. -/
def cellCost (r ℓ : ℕ) (x : Y × ℕ) : Reason E → ℝ
  | .inl _ => s⁻¹
  | .inr (.inl _) => (w ^ r)⁻¹
  | .inr (.inr (.inl e)) => if e ∈ var x.1 then 1 else 0
  | .inr (.inr (.inr e)) => if e ∈ var x.1 then (s ^ ℓ)⁻¹ else 0

/-- The factor of a variable by its type. The number of the values after an update is divided
out for the disordered type. -/
def rateWeight (e : E) (b : Bool) : ℝ := if b then 1 else (D e)⁻¹

open scoped Classical in
/-- The factor of a slot with a cut, by the types before and after. `U` are the slots without a
cut. -/
def cutRate (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) : ℝ :=
  if y ∈ U then 0 else (if a || b then s⁻¹ else 1) * rateWeight D y.1 b

open scoped Classical in
/-- The factor of a slot without a cut. -/
def keepRate (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) : ℝ :=
  if y ∈ U then (if a || b then 0 else (D y.1)⁻¹) else if a = b then rateWeight D y.1 b else 0

variable {s w D}

theorem cellCost_nonneg (hs : 1 ≤ s) (hw : 1 ≤ w) (ℓ : ℕ) (x : Y × ℕ) (ρ : Reason E) :
    0 ≤ cellCost var s w r ℓ x ρ := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  rcases ρ with u | u | e | e <;> simp only [cellCost] <;> (try split_ifs) <;> positivity

theorem rateWeight_nonneg (hD : ∀ e, 1 ≤ D e) (e : E) (b : Bool) : 0 ≤ rateWeight D e b := by
  have := one_pos.trans_le (hD e)
  unfold rateWeight
  split_ifs <;> positivity

theorem cutRate_nonneg (hs : 1 ≤ s) (hD : ∀ e, 1 ≤ D e) (U : Finset (E × ℕ)) (y : E × ℕ)
    (a b : Bool) : 0 ≤ cutRate s D U y a b := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have := rateWeight_nonneg hD y.1 b
  unfold cutRate
  split_ifs <;> positivity

theorem keepRate_nonneg (hD : ∀ e, 1 ≤ D e) (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) :
    0 ≤ keepRate D U y a b := by
  have := rateWeight_nonneg hD y.1 b
  have := one_pos.trans_le (hD y.1)
  unfold keepRate
  split_ifs <;> positivity

/-- The costs of all cells. -/
theorem prod_cellCost_eq {ℓ : ℕ} {χ : C → Reason E}
    (h : ∀ x e, χ x = .inr (.inr (.inl e)) ∨ χ x = .inr (.inr (.inr e)) → e ∈ var x.val.1) :
    ∏ x : C, cellCost var s w r ℓ x.val (χ x) = s⁻¹ ^ #(markedSet χ) *
      (w ^ r)⁻¹ ^ #(costlySet χ) * (s ^ ℓ)⁻¹ ^ #(specialSet χ) := by
  classical
  rw [← prod_mem_eq_pow (subset_univ (markedSet χ)), ← prod_mem_eq_pow
    (subset_univ (costlySet χ)), ← prod_mem_eq_pow (subset_univ (specialSet χ)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ ↦ ?_
  have h1 := h x
  simp only [markedSet, costlySet, specialSet, mem_filter, mem_univ, true_and]
  rcases hx : χ x with u | u | e | e
  · simp [cellCost]
  · simp [cellCost]
  · simp [cellCost, h1 e (.inl hx)]
  · simp [cellCost, h1 e (.inr hx)]

open scoped Classical in
/-- The product over the slots for one history. -/
theorem prod_slots_eq (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, CellHolds bd flat ord var con kinds H r x.val (χ x)) :
    (∏ y ∈ slots E R,
      if y ∈ H.cuts then cutRate s D (uncutTimes χ R r) y (typeOf bd flat H y.1 y.2)
        (typeOf bd flat H y.1 (y.2 + 1))
      else keepRate D (uncutTimes χ R r) y (typeOf bd flat H y.1 y.2)
        (typeOf bd flat H y.1 (y.2 + 1))) = s⁻¹ ^ #(H.marked bd flat) *
          ∏ t ∈ range R, ∏ e, if e ∈ orderedSet bd flat H (t + 1) then 1 else (D e)⁻¹ := by
  have hm : H.marked bd flat ⊆ slots E R := fun y hy ↦
    mem_slots.2 (H.lt_of_mem y (mem_filter.1 hy).1)
  have h3 : ∏ t ∈ range R, ∏ e, (if e ∈ orderedSet bd flat H (t + 1) then 1 else (D e)⁻¹) =
      ∏ y ∈ slots E R, rateWeight D y.1 (typeOf bd flat H y.1 (y.2 + 1)) := by
    rw [← prod_range_prod_eq' fun y ↦ rateWeight D y.1 (typeOf bd flat H y.1 (y.2 + 1))]
    refine prod_congr rfl fun t _ ↦ prod_congr rfl fun e _ ↦ ?_
    simp [rateWeight, typeOf, mem_orderedSet]
  rw [h3, ← prod_mem_eq_pow hm, ← prod_mul_distrib]
  refine prod_congr rfl fun y _ ↦ ?_
  by_cases hU : y ∈ uncutTimes χ R r
  · obtain ⟨-, x, hx, hyx⟩ := mem_filter.1 hU
    have h4 := h x
    rw [hx] at h4
    obtain ⟨-, h5⟩ := h4
    obtain ⟨h6, h8, h9⟩ := h5 _ hyx
    have h9' : y ∉ H.cuts := h9
    have h10 : y ∉ H.marked bd flat := fun h ↦ h9 (mem_filter.1 h).1
    simp [h9', h10, keepRate, hU, typeOf, h6, h8, rateWeight]
  by_cases hc : y ∈ H.cuts
  · have h4 : y ∈ H.marked bd flat ↔
        H.IsOrdered bd flat y.1 y.2 ∨ H.IsOrdered bd flat y.1 (y.2 + 1) := by
      rw [marked, mem_filter]
      exact and_iff_right hc
    simp [hc, cutRate, hU, typeOf, h4]
  · have h4 : y ∉ H.marked bd flat := fun h ↦ hc (mem_filter.1 h).1
    have h5 : H.Uncut y.1 y.2 (y.2 + 1) := fun k hk1 hk2 ↦ by
      rwa [show k = y.2 by omega]
    have h6 : typeOf bd flat H y.1 y.2 = typeOf bd flat H y.1 (y.2 + 1) := by
      simp only [typeOf, decide_eq_decide]
      exact ⟨fun h ↦ h.of_uncut (by simpa using h5), fun h ↦ h.of_uncut (by simpa using h5)⟩
    simp [hc, keepRate, hU, h4, h6]

open scoped Classical in
include hdisj in
/-- **The weight of one history with bad cells.** -/
theorem cellWeight_le (hs : 1 ≤ s) (hw : 1 ≤ w) (hD : ∀ e, 1 ≤ D e) (hr : 0 < r)
    (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    {K : ℕ} (hK : ∀ e, #(nearLinks bd e) ≤ K) {W : (E → X) → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hW0 : ∀ g, 0 ≤ W g)
    (hW : ∀ (S : Finset E) (g : E → X), (∀ p, flat p g → bd p ⊆ S) →
      W g * ∏ e, (if e ∈ S then 1 else D e) ≤ Λ * w⁻¹ ^ #(costlyCells bd flat var con kinds S g))
    (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, CellHolds bd flat ord var con kinds H r x.val (χ x)) :
    ∏ t ∈ range R, W (H.config (t + 1)) ≤
      s ^ (2 * Fintype.card E) * Λ ^ R * (∏ x : C, cellCost var s w r (2 * K) x.val (χ x)) *
        ((s ^ (6 * K)) ^ #(specialCuts bd flat ord H r) * ∏ y ∈ slots E R,
          if y ∈ H.cuts then cutRate s D (uncutTimes χ R r) y (typeOf bd flat H y.1 y.2)
            (typeOf bd flat H y.1 (y.2 + 1))
          else keepRate D (uncutTimes χ R r) y (typeOf bd flat H y.1 y.2)
            (typeOf bd flat H y.1 (y.2 + 1))) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  set J := #(H.marked bd flat) with hJ
  set N := specialCuts bd flat ord H r with hN
  set B := ∑ t ∈ range R,
    #(costlyCells bd flat var con kinds (orderedSet bd flat H (t + 1)) (H.config (t + 1))) with hB
  set F := ∏ t ∈ range R, ∏ e, (if e ∈ orderedSet bd flat H (t + 1) then 1 else (D e)⁻¹) with hF
  have hF0 : 0 ≤ F := prod_nonneg fun t _ ↦ prod_nonneg fun e _ ↦ by
    have := one_pos.trans_le (hD e)
    split_ifs <;> positivity
  rw [prod_slots_eq bd flat ord var con kinds H h, prod_cellCost_eq var fun x e hx ↦ by
      have h4 := h x
      rcases hx with hx | hx <;> rw [hx] at h4 <;> exact h4.1]
  -- the energy
  have h1 : ∏ t ∈ range R, W (H.config (t + 1)) ≤ Λ ^ R * w⁻¹ ^ B * F := by
    have h2 : ∀ t ∈ range R, W (H.config (t + 1)) ≤ Λ * w⁻¹ ^ #(costlyCells bd flat var con kinds
        (orderedSet bd flat H (t + 1)) (H.config (t + 1))) *
          ∏ e, (if e ∈ orderedSet bd flat H (t + 1) then 1 else (D e)⁻¹) := fun t ht ↦ by
      set S := orderedSet bd flat H (t + 1)
      have h3 := hW S (H.config (t + 1)) fun p hp e he ↦ (mem_orderedSet bd flat).2
        (isOrdered_of_flat (Nat.succ_le_of_lt (mem_range.1 ht)) he hp)
      have h4 : ∏ e, (if e ∈ S then 1 else (D e)⁻¹) = (∏ e, (if e ∈ S then 1 else D e))⁻¹ := by
        rw [← prod_inv_distrib]
        exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
      have h5 : 0 < ∏ e, (if e ∈ S then 1 else D e) := prod_pos fun e _ ↦ by
        split_ifs
        exacts [one_pos, one_pos.trans_le (hD e)]
      rw [h4, ← div_eq_mul_inv, le_div_iff₀ h5]
      exact h3
    refine (prod_le_prod₀ (fun t _ ↦ hW0 _) h2).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]
  -- the inequalities of the numbers
  have n1 : #(markedSet χ) ≤ J := card_markedSet_le bd flat ord var con kinds hdisj H h
  have n2 : #(specialSet χ) ≤ #N := card_specialSet_le bd flat ord var con kinds hdisj H h
  have n3 : r * #(costlySet χ) ≤ B := card_costlySet_le bd flat ord var con kinds hr hCR H h
  have n4 : J ≤ 2 * K * #N + Fintype.card E := (H.card_marked_le bd flat ord hflat hK).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card fun y hy ↦ by
      obtain ⟨h5, h6⟩ := (H.mem_closing bd flat ord).1 hy
      exact mem_filter.2 ⟨h5, .inl h6⟩)) _)
  have n5 : 2 * K * #(specialSet χ) ≤ 2 * K * #N := Nat.mul_le_mul_left _ n2
  have h4 : w⁻¹ ^ B ≤ (w ^ r)⁻¹ ^ #(costlySet χ) := by
    rw [← inv_pow, ← pow_mul]
    exact pow_le_pow_of_le_one (inv_nonneg.2 hw0.le) (inv_le_one_of_one_le₀ hw) n3
  have h5 : s ^ #(markedSet χ) * s ^ (2 * K * #(specialSet χ)) * s ^ J ≤
      s ^ (2 * Fintype.card E) * s ^ (6 * K * #N) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    refine pow_le_pow_right₀ hs ?_
    have : 6 * K * #N = 3 * (2 * K * #N) := by ring
    omega
  have h6 : 1 ≤ s ^ (2 * Fintype.card E) * s⁻¹ ^ #(markedSet χ) *
      (s ^ (2 * K))⁻¹ ^ #(specialSet χ) * (s ^ (6 * K)) ^ #N * s⁻¹ ^ J := by
    have h7 : 0 < s ^ #(markedSet χ) * s ^ (2 * K * #(specialSet χ)) * s ^ J := by positivity
    rw [← pow_mul, inv_pow, inv_pow, inv_pow, ← pow_mul]
    calc (1 : ℝ) = _ := (div_self h7.ne').symm
      _ ≤ _ := div_le_div_of_nonneg_right h5 h7.le
      _ = _ := by field_simp
  have hΛR : 0 ≤ Λ ^ R := pow_nonneg hΛ R
  calc _ ≤ Λ ^ R * w⁻¹ ^ B * F := h1
    _ ≤ Λ ^ R * (w ^ r)⁻¹ ^ #(costlySet χ) * F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hΛR) hF0
    _ ≤ Λ ^ R * (w ^ r)⁻¹ ^ #(costlySet χ) * F * (s ^ (2 * Fintype.card E) *
          s⁻¹ ^ #(markedSet χ) * (s ^ (2 * K))⁻¹ ^ #(specialSet χ) * (s ^ (6 * K)) ^ #N *
            s⁻¹ ^ J) := le_mul_of_one_le_right (by positivity) h6
    _ = _ := by ring

end Reasons

end LinkHistory

end LGT

end
