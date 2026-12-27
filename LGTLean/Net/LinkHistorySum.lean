/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkHistories
import LGTLean.Net.PathSums
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sum over histories with many bad cells

The links of a finite set `E` have values in a set `X` with `q` elements. A path `g 0, …, g R` of
configurations has the weight

`∏_t ∏_e (1{g (t + 1) e = g t e} + x) · ∏_t w ^ (4 #{plaquettes that are flat in g (t + 1)})`.

This is the expansion of the matrix elements of `(∏_e (1 + x q P_e) · w ^ (4 Σ_p Q_p)) ^ R`, with
`P_e` the projection on the functions that do not depend on the value of `e`, and `Q_p` that on the
configurations for which `p` is flat. Assume that a flat plaquette determines the value of each of
its links from the three others.

A *cell* is a plaquette and a slab of `r` steps in time. It is *bad* (`LGT.LinkHistory.IsBadAt`) if
it is neither ordered (its links do not change in the slab, and it is flat) nor disordered (they all
have different values at the ends of the slab, and it is never flat in it).

`LGT.LinkHistory.sum_bad_le`: **for cells `C` that have no link in common in the same slab, the
paths for which all cells of `C` are bad have a total weight of at most**

`(q s² · 2 Λ ^ R) ^ #E · (s⁻¹ + w⁻ʳ + 4 Λ⁻ʳ + 4 s⁻¹⁴) ^ #C`.

Here `s ≥ 1` is any number, and `Λ` is a bound of the row sums of a two by two matrix, up to small
terms the larger one of `1 + x q` and `w²`. The use is with `s ^ 56 = q`: a bad cell costs a power
of `q`, uniformly in the number of the steps.

*Proof.* Write the weight as a sum over sets of cuts. A bad cell has one of five reasons
(`LGT.LinkHistory.cell_cases`), and the weight of one history is a product over the links and steps
of factors that depend on the types before and after, and on whether the value after a cut is
special (`LGT.LinkHistory.weight_le`). Sum first over the histories with given cuts, with at most
three special values at each cut (`LGT.LinkHistory.sum_stepWeight_le`), then over cuts and types.

This is section 3.5 of `docs/conjectures/large_group_quantum_transition.md`. The file mentions no
gauge theory; it belongs in QICLean.
-/

open Finset Function

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace LinkHistory

variable {E X P : Type*} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [Fintype P]
  (bd : P → Finset E) (flat : P → (E → X) → Prop) (ord : E ↪ ℕ)

/-- The slots: a link and a step in time. -/
def slots (E : Type*) [Fintype E] (R : ℕ) : Finset (E × ℕ) := univ ×ˢ range R

theorem mem_slots {R : ℕ} {x : E × ℕ} : x ∈ slots E R ↔ x.2 < R := by simp [slots]

/-- The history of a path that changes only at the cuts `c`. -/
def ofPath {R : ℕ} (g : ℕ → E → X) (c : Finset (E × ℕ)) (hc : c ⊆ slots E R)
    (h : ∀ e t, (e, t) ∉ c → g (t + 1) e = g t e) : LinkHistory E X R where
  config := g
  cuts := c
  lt_of_mem _ hx := mem_slots.1 (hc hx)
  eq_of_notMem := h

/-- **Special values**: the new value of `e` makes a plaquette flat, or it is the value at the
beginning of the slab. A slab has `r` steps. -/
def IsSpecial (r : ℕ) (g : ℕ → E → X) (e : E) (t : ℕ) : Prop :=
  (∃ p, e ∈ bd p ∧ flat p fun f ↦ if ord f ≤ ord e then g (t + 1) f else g t f) ∨
    g (t + 1) e = g (r * (t / r)) e

/-! ### The number of the histories -/

section Count

variable (huniq : ∀ p, ∀ e ∈ bd p, ∀ g x x',
    flat p (update g e x) → flat p (update g e x') → x = x')
  {m : ℕ} (h2 : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m)

open scoped Classical in
include huniq h2 in
/-- If each link is in at most `m` plaquettes, there are at most `m + 1` special values. -/
theorem card_special_le (h : E → X) (v : X) (e : E) (y : E → X) :
    #(univ.filter fun x ↦ (∃ p, e ∈ bd p ∧
      flat p fun f ↦ if ord f ≤ ord e then update y e x f else h f) ∨ update y e x e = v) ≤
        m + 1 := by
  set k : E → X := fun f ↦ if ord f ≤ ord e then y f else h f with hk
  have h1 : ∀ x, (fun f ↦ if ord f ≤ ord e then update y e x f else h f) =
      update k e x := fun x ↦ by
    funext f
    by_cases hf : f = e
    · subst hf
      simp
    · simp [hk, update_of_ne hf]
  have h3 : (univ.filter fun x ↦ (∃ p, e ∈ bd p ∧
      flat p fun f ↦ if ord f ≤ ord e then update y e x f else h f) ∨ update y e x e = v) ⊆
      ((univ.filter fun p ↦ e ∈ bd p).biUnion fun p ↦
        univ.filter fun x ↦ flat p (update k e x)) ∪ {v} := fun x hx ↦ by
    rcases (mem_filter.1 hx).2 with ⟨p, hp, h4⟩ | h4
    · rw [h1] at h4
      exact mem_union_left _ (mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩,
        mem_filter.2 ⟨mem_univ _, h4⟩⟩)
    · rw [update_self] at h4
      exact mem_union_right _ (mem_singleton.2 h4)
  have h4 : #((univ.filter fun p ↦ e ∈ bd p).biUnion fun p ↦
      univ.filter fun x ↦ flat p (update k e x)) ≤ #(univ.filter fun p ↦ e ∈ bd p) * 1 :=
    card_biUnion_le_card_mul _ _ _ fun p hp ↦ card_le_one.2 fun x hx x' hx' ↦
      huniq p e (mem_filter.1 hp).2 k x x' (mem_filter.1 hx).2 (mem_filter.1 hx').2
  have h5 := (card_le_card h3).trans (card_union_le _ _)
  have h6 := h2 e
  rw [card_singleton] at h5
  omega

open scoped Classical in
/-- The weight of one step for given cuts, with a factor `z` for special values. -/
def stepWeight (r : ℕ) (z : ℝ) (c : Finset (E × ℕ)) (t : ℕ) (g : ℕ → E → X) : ℝ :=
  ∏ e, if (e, t) ∈ c then (if IsSpecial bd flat ord r g e t then z else 1)
    else if g (t + 1) e = g t e then 1 else 0

include huniq h2 in
/-- **The number of the histories** with the cuts `c`, with a factor `z` for special values. -/
theorem sum_stepWeight_le {r : ℕ} {z : ℝ} (hz : 1 ≤ z) (c : Finset (E × ℕ)) (R : ℕ)
    (hc : c ⊆ slots E R) :
    ∑ g : Fin (R + 1) → E → X, ∏ t ∈ range R, stepWeight bd flat ord r z c t (stopped g) ≤
      (Fintype.card X : ℝ) ^ Fintype.card E * (Fintype.card X + (m + 1 : ℕ) * z) ^ #c := by
  classical
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hle : ∀ t, r * (t / r) ≤ t := fun t ↦ Nat.mul_div_le t r
  refine (sum_paths_le (K := stepWeight bd flat ord r z c)
    (B := fun t ↦ (Fintype.card X + (m + 1 : ℕ) * z) ^ #(univ.filter fun e ↦ (e, t) ∈ c))
      (fun t g ↦ ?_)
      (fun t g g' h ↦ ?_) (fun t ↦ by positivity) (fun t g ↦ ?_) R).trans_eq ?_
  · refine prod_nonneg fun e _ ↦ ?_
    split_ifs <;> linarith
  · have h1 : ∀ e, IsSpecial bd flat ord r g e t ↔ IsSpecial bd flat ord r g' e t := fun e ↦ by
      simp only [IsSpecial, h (t + 1) le_rfl, h t t.le_succ, h _ ((hle t).trans t.le_succ)]
    simp only [stepWeight, h1, h (t + 1) le_rfl, h t t.le_succ]
  · have h1 := sum_updates_le (X := X) ord (sp := fun e y ↦ (∃ p, e ∈ bd p ∧
        flat p fun f ↦ if ord f ≤ ord e then y f else g t f) ∨ y e = g (r * (t / r)) e)
      (k := m + 1) hz (fun e y y' h ↦ by
        have h3 : (fun f ↦ if ord f ≤ ord e then y f else g t f) =
            fun f ↦ if ord f ≤ ord e then y' f else g t f := funext fun f ↦ by
          split_ifs with h4
          · exact h f h4
          · rfl
        rw [h3, h e le_rfl]
        exact id) (fun e y ↦ by convert card_special_le bd flat ord huniq h2 (g t) _ e y) (g t)
      (univ.filter fun e ↦ (e, t) ∈ c)
    refine le_trans (le_of_eq (sum_congr rfl fun y _ ↦ prod_congr rfl fun e _ ↦ ?_)) h1
    have h3 : update g (t + 1) y t = g t := update_of_ne (Nat.lt_succ_self t).ne _ _
    have h4 : update g (t + 1) y (r * (t / r)) = g (r * (t / r)) :=
      update_of_ne ((hle t).trans_lt t.lt_succ_self).ne _ _
    simp only [IsSpecial, update_self, h3, h4, mem_filter, mem_univ, true_and]
    congr
  · have h1 : #c = ∑ t ∈ range R, #(univ.filter fun e ↦ (e, t) ∈ c) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range R)
        fun x hx ↦ mem_coe.2 (mem_range.2 (mem_slots.1 (hc hx)))]
      refine sum_congr rfl fun t _ ↦ ?_
      refine card_bij' (fun x _ ↦ x.1) (fun e _ ↦ (e, t)) (fun x hx ↦ ?_) (fun e he ↦ ?_)
        (fun x hx ↦ ?_) fun e _ ↦ rfl
      · obtain ⟨h3, rfl⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, h3⟩
      · exact mem_filter.2 ⟨(mem_filter.1 he).2, rfl⟩
      · exact Prod.ext rfl (mem_filter.1 hx).2.symm
    rw [prod_pow_eq_pow_sum, ← h1, Fintype.card_fun, Nat.cast_pow]

end Count

/-! ### The reasons of many bad cells -/

section Reasons

variable {R L r : ℕ}

/-- The reasons for a bad cell: a marked cut, a mixed or excited plaquette, a link of the
disordered type without a cut, or one with a special cut. -/
abbrev Reason (E : Type*) := Unit ⊕ Unit ⊕ E ⊕ E

/-- The reason `ρ` holds for the plaquette `p` in the slab `n`. -/
def Holds (H : LinkHistory E X R) (r : ℕ) (x : P × ℕ) : Reason E → Prop
  | .inl _ => ∃ e ∈ bd x.1, ∃ t, t / r = x.2 ∧ (e, t) ∈ H.marked bd flat
  | .inr (.inl _) => ∀ t, t / r = x.2 →
      x.1 ∈ H.mixedPlaqs bd flat (t + 1) ∨ x.1 ∈ H.excitedPlaqs bd flat (t + 1)
  | .inr (.inr (.inl e)) => e ∈ bd x.1 ∧ ∀ t, t / r = x.2 → ¬ H.IsOrdered bd flat e t ∧
      ¬ H.IsOrdered bd flat e (t + 1) ∧ (e, t) ∉ H.cuts
  | .inr (.inr (.inr e)) => e ∈ bd x.1 ∧ ∃ t, t / r = x.2 ∧ (e, t) ∈ H.cuts ∧
      IsSpecial bd flat ord r H.config e t

/-- The steps of a slab. -/
theorem div_eq_iff_slab (hr : 0 < r) {t n : ℕ} : t / r = n ↔ r * n ≤ t ∧ t < r * (n + 1) := by
  rw [Nat.div_eq_iff hr]
  have h1 : r * (n + 1) = n * r + r := by ring
  have h2 : r * n = n * r := mul_comm _ _
  omega

/-- **Every bad cell has a reason.** -/
theorem exists_reason (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (hr : 0 < r) (H : LinkHistory E X R) {x : P × ℕ} (hx : r * (x.2 + 1) ≤ R)
    (ho : ¬ H.IsOrderedCell bd flat x.1 (r * x.2) (r * (x.2 + 1)))
    (hd : ¬ H.IsDisorderedCell bd flat x.1 (r * x.2) (r * (x.2 + 1))) :
    ∃ ρ, Holds bd flat ord H r x ρ := by
  have hs := fun t ↦ div_eq_iff_slab hr (t := t) (n := x.2)
  rcases H.cell_cases bd flat hflat hx ho hd with
    ⟨e, he, t, h1, h2, h3⟩ | h | h | ⟨e, he, h1, h2⟩ | ⟨e, he, -, t, h1, h2, h3, h4⟩
  · exact ⟨.inl (), e, he, t, (hs t).2 ⟨h1, h2⟩, h3⟩
  · exact ⟨.inr (.inl ()), fun t ht ↦ .inl (h _ (((hs t).1 ht).1.trans t.le_succ) ((hs t).1 ht).2)⟩
  · exact ⟨.inr (.inl ()), fun t ht ↦ .inr (h _ (((hs t).1 ht).1.trans t.le_succ) ((hs t).1 ht).2)⟩
  · refine ⟨.inr (.inr (.inl e)), he, fun t ht ↦ ?_⟩
    obtain ⟨h3, h4⟩ := (hs t).1 ht
    exact ⟨h1 t h3 h4.le, h1 _ (h3.trans t.le_succ) h4, h2 t h3 h4⟩
  · exact ⟨.inr (.inr (.inr e)), he, t, (hs t).2 ⟨h1, h2⟩, h3, .inr (by
      rw [(hs t).2 ⟨h1, h2⟩]
      exact h4)⟩

variable {C : Finset (P × ℕ)}
  (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ bd x.1, e ∈ bd y.1 → x = y)

open scoped Classical in
/-- The cells with a marked cut as reason. -/
def markedCells (χ : C → Reason E) : Finset C := univ.filter fun x ↦ χ x = .inl ()

open scoped Classical in
/-- The cells with a mixed or excited plaquette as reason. -/
def energyCells (χ : C → Reason E) : Finset C := univ.filter fun x ↦ χ x = .inr (.inl ())

open scoped Classical in
/-- The cells with a link without a cut as reason. -/
def uncutCells (χ : C → Reason E) : Finset C :=
  univ.filter fun x ↦ ∃ e, χ x = .inr (.inr (.inl e))

open scoped Classical in
/-- The cells with a special cut as reason. -/
def specialCells (χ : C → Reason E) : Finset C :=
  univ.filter fun x ↦ ∃ e, χ x = .inr (.inr (.inr e))

open scoped Classical in
/-- The special cuts of a history. -/
def specialCuts (H : LinkHistory E X R) (r : ℕ) : Finset (E × ℕ) :=
  H.cuts.filter fun x ↦ IsSpecial bd flat ord r H.config x.1 x.2

open scoped Classical in
/-- The slots without a cut that are the reasons of cells. -/
def uncutSlots (χ : C → Reason E) (R r : ℕ) : Finset (E × ℕ) :=
  (slots E R).filter fun y ↦ ∃ x : C, χ x = .inr (.inr (.inl y.1)) ∧ y.2 / r = x.val.2

include hdisj in
theorem card_markedCells_le (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, Holds bd flat ord H r x.val (χ x)) :
    #(markedCells χ) ≤ #(H.marked bd flat) := by
  classical
  refine card_le_card_of_forall_subsingleton
    (fun x y ↦ y.1 ∈ bd x.val.1 ∧ y.2 / r = x.val.2) (fun x hx ↦ ?_) fun y _ x hx x' hx' ↦ ?_
  · have h1 := h x
    rw [(mem_filter.1 hx).2] at h1
    obtain ⟨e, he, t, ht, h2⟩ := h1
    exact ⟨(e, t), h2, he, ht⟩
  · exact Subtype.ext
      (hdisj _ x.property _ x'.property (hx.2.2.symm.trans hx'.2.2) _ hx.2.1 hx'.2.1)

include hdisj in
theorem card_specialCells_le (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, Holds bd flat ord H r x.val (χ x)) :
    #(specialCells χ) ≤ #(specialCuts bd flat ord H r) := by
  classical
  refine card_le_card_of_forall_subsingleton
    (fun x y ↦ y.1 ∈ bd x.val.1 ∧ y.2 / r = x.val.2) (fun x hx ↦ ?_) fun y _ x hx x' hx' ↦ ?_
  · obtain ⟨e, he⟩ := (mem_filter.1 hx).2
    have h1 := h x
    rw [he] at h1
    obtain ⟨h2, t, ht, h3, h4⟩ := h1
    exact ⟨(e, t), mem_filter.2 ⟨h3, h4⟩, h2, ht⟩
  · exact Subtype.ext
      (hdisj _ x.property _ x'.property (hx.2.2.symm.trans hx'.2.2) _ hx.2.1 hx'.2.1)

theorem mul_add_div_slab (hr : 0 < r) {n j : ℕ} (hj : j < r) : (r * n + j) / r = n := by
  rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hj, add_zero]

theorem mul_add_lt_slab {n j : ℕ} (hj : j < r) (hn : r * (n + 1) ≤ R) : r * n + j < R := by
  rw [Nat.mul_succ] at hn
  omega

theorem card_energyCells_le (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (H : LinkHistory E X R) {χ : C → Reason E} (h : ∀ x, Holds bd flat ord H r x.val (χ x)) :
    r * #(energyCells χ) ≤ ∑ t ∈ range R,
      (#(H.mixedPlaqs bd flat (t + 1)) + #(H.excitedPlaqs bd flat (t + 1))) := by
  classical
  calc r * #(energyCells χ) = #(energyCells χ ×ˢ range r) := by
        rw [card_product, card_range, mul_comm]
    _ ≤ #((range R).sigma fun t ↦
          H.mixedPlaqs bd flat (t + 1) ∪ H.excitedPlaqs bd flat (t + 1)) := by
        refine card_le_card_of_forall_subsingleton
          (fun x y ↦ y.1 = r * x.1.val.2 + x.2 ∧ y.2 = x.1.val.1) (fun x hx ↦ ?_)
            fun y _ x hx x' hx' ↦ ?_
        · obtain ⟨h1, h2⟩ := mem_product.1 hx
          have h3 := h x.1
          rw [(mem_filter.1 h1).2] at h3
          have hj := mem_range.1 h2
          refine ⟨⟨r * x.1.val.2 + x.2, x.1.val.1⟩, mem_sigma.2
            ⟨mem_range.2 (mul_add_lt_slab hj (hCR _ x.1.property)), ?_⟩, rfl, rfl⟩
          exact mem_union.2 (h3 _ (mul_add_div_slab hr hj))
        · have hj := mem_range.1 (mem_product.1 hx.1).2
          have hj' := mem_range.1 (mem_product.1 hx'.1).2
          have h1 := hx.2.1.symm.trans hx'.2.1
          have h2 : x.1.val.2 = x'.1.val.2 := (mul_add_div_slab hr hj).symm.trans
            ((congrArg (· / r) h1).trans (mul_add_div_slab hr hj'))
          refine Prod.ext (Subtype.ext (Prod.ext (hx.2.2.symm.trans hx'.2.2) h2)) ?_
          rw [h2] at h1
          exact Nat.add_left_cancel h1
    _ ≤ _ := by
        rw [card_sigma]
        exact sum_le_sum fun t _ ↦ card_union_le _ _

include hdisj in
theorem card_uncutCells_le (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) {χ : C → Reason E}
    (h : ∀ x e, χ x = .inr (.inr (.inl e)) → e ∈ bd x.val.1) :
    r * #(uncutCells χ) ≤ #(uncutSlots χ R r) := by
  classical
  calc r * #(uncutCells χ) = #(uncutCells χ ×ˢ range r) := by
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

variable (s w : ℝ)

open scoped Classical in
/-- The cost of a reason. -/
def cost (r : ℕ) (x : P × ℕ) : Reason E → ℝ
  | .inl _ => s⁻¹
  | .inr (.inl _) => (w ^ r)⁻¹
  | .inr (.inr (.inl e)) => if e ∈ bd x.1 then 1 else 0
  | .inr (.inr (.inr e)) => if e ∈ bd x.1 then (s ^ 14)⁻¹ else 0

/-- The energy of a link, by its type. -/
def typeWeight (b : Bool) : ℝ := if b then w ^ 2 else 1

open scoped Classical in
/-- The factor of a slot with a cut, by the types before and after. `U` are the slots without a
cut. -/
def cutFactor (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) : ℝ :=
  if y ∈ U then 0 else (if a || b then s⁻¹ else 1) * typeWeight w b

open scoped Classical in
/-- The factor of a slot without a cut. -/
def keepFactor (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) : ℝ :=
  if y ∈ U then (if a || b then 0 else 1) else if a = b then typeWeight w b else 0

variable {s w}

theorem cost_nonneg (hs : 1 ≤ s) (hw : 1 ≤ w) (x : P × ℕ) (ρ : Reason E) :
    0 ≤ cost bd s w r x ρ := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  rcases ρ with u | u | e | e <;> simp only [cost] <;> (try split_ifs) <;> positivity

theorem typeWeight_nonneg (b : Bool) : 0 ≤ typeWeight w b := by
  unfold typeWeight
  split_ifs <;> positivity

theorem cutFactor_nonneg (hs : 1 ≤ s) (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) :
    0 ≤ cutFactor s w U y a b := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have := typeWeight_nonneg (w := w) b
  unfold cutFactor
  split_ifs <;> positivity

theorem keepFactor_nonneg (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) :
    0 ≤ keepFactor w U y a b := by
  have := typeWeight_nonneg (w := w) b
  unfold keepFactor
  split_ifs <;> first | exact this | norm_num

open scoped Classical in
theorem prod_mem_eq_pow {ι : Type*} {T S : Finset ι} (h : S ⊆ T) (c : ℝ) :
    ∏ i ∈ T, (if i ∈ S then c else 1) = c ^ #S := by
  rw [prod_ite_mem, inter_eq_right.2 h, prod_const]

/-- The costs of all cells. -/
theorem prod_cost_eq {χ : C → Reason E}
    (h : ∀ x e, χ x = .inr (.inr (.inl e)) ∨ χ x = .inr (.inr (.inr e)) → e ∈ bd x.val.1) :
    ∏ x : C, cost bd s w r x.val (χ x) = s⁻¹ ^ #(markedCells χ) * (w ^ r)⁻¹ ^ #(energyCells χ) *
      (s ^ 14)⁻¹ ^ #(specialCells χ) := by
  classical
  rw [← prod_mem_eq_pow (subset_univ (markedCells χ)), ← prod_mem_eq_pow
    (subset_univ (energyCells χ)), ← prod_mem_eq_pow (subset_univ (specialCells χ)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ ↦ ?_
  have h1 := h x
  simp only [markedCells, energyCells, specialCells, mem_filter, mem_univ, true_and]
  rcases hx : χ x with u | u | e | e
  · simp [cost]
  · simp [cost]
  · simp [cost, h1 e (.inl hx)]
  · simp [cost, h1 e (.inr hx)]

open scoped Classical in
/-- The types of a history. -/
def typeOf (H : LinkHistory E X R) (e : E) (t : ℕ) : Bool := decide (H.IsOrdered bd flat e t)

open scoped Classical in
include hdisj in
/-- **The weight of one history with bad cells.** -/
theorem weight_le (hs : 1 ≤ s) (hw : 1 ≤ w) (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (hbd : ∀ p, #(bd p) = 4) (h2 : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ 2)
    (h7 : ∀ e, #(nearLinks bd e) ≤ 7) (H : LinkHistory E X R) {χ : C → Reason E}
    (h : ∀ x, Holds bd flat ord H r x.val (χ x)) :
    ∏ t ∈ range R, w ^ (4 * #(univ.filter fun p ↦ flat p (H.config (t + 1)))) ≤
      s ^ (2 * Fintype.card E) * (∏ x : C, cost bd s w r x.val (χ x)) *
        ((s ^ 42) ^ #(specialCuts bd flat ord H r) * ∏ y ∈ slots E R,
          if y ∈ H.cuts then cutFactor s w (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
            (typeOf bd flat H y.1 (y.2 + 1))
          else keepFactor w (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
            (typeOf bd flat H y.1 (y.2 + 1))) := by
  classical
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  set J := #(H.marked bd flat) with hJ
  set N := specialCuts bd flat ord H r with hN
  set O := ∑ t ∈ range R, #(univ.filter fun e ↦ H.IsOrdered bd flat e (t + 1)) with hO
  -- the product over the slots
  have h1 : (∏ y ∈ slots E R,
      if y ∈ H.cuts then cutFactor s w (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
        (typeOf bd flat H y.1 (y.2 + 1))
      else keepFactor w (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
        (typeOf bd flat H y.1 (y.2 + 1))) = s⁻¹ ^ J * w ^ (2 * O) := by
    have hm : H.marked bd flat ⊆ slots E R := fun y hy ↦
      mem_slots.2 (H.lt_of_mem y (mem_filter.1 hy).1)
    have h3 : w ^ (2 * O) = ∏ y ∈ slots E R, typeWeight w (typeOf bd flat H y.1 (y.2 + 1)) := by
      rw [slots, prod_product_right' _ _ fun e t ↦ typeWeight w (typeOf bd flat H e (t + 1)), hO,
        mul_sum, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun t _ ↦ ?_
      rw [pow_mul, ← prod_mem_eq_pow (subset_univ _)]
      refine prod_congr rfl fun e _ ↦ ?_
      simp [typeWeight, typeOf]
    rw [h3, hJ, ← prod_mem_eq_pow hm, ← prod_mul_distrib]
    refine prod_congr rfl fun y _ ↦ ?_
    by_cases hU : y ∈ uncutSlots χ R r
    · obtain ⟨-, x, hx, hyx⟩ := mem_filter.1 hU
      have h4 := h x
      rw [hx] at h4
      obtain ⟨-, h5⟩ := h4
      obtain ⟨h6, h8, h9⟩ := h5 _ hyx
      have h9' : y ∉ H.cuts := h9
      have h10 : y ∉ H.marked bd flat := fun h ↦ h9 (mem_filter.1 h).1
      simp [h9', h10, keepFactor, hU, typeOf, h6, h8, typeWeight]
    by_cases hc : y ∈ H.cuts
    · have h4 : y ∈ H.marked bd flat ↔
          H.IsOrdered bd flat y.1 y.2 ∨ H.IsOrdered bd flat y.1 (y.2 + 1) := by
        rw [marked, mem_filter]
        exact and_iff_right hc
      simp [hc, cutFactor, hU, typeOf, h4]
    · have h4 : y ∉ H.marked bd flat := fun h ↦ hc (mem_filter.1 h).1
      have h5 : H.Uncut y.1 y.2 (y.2 + 1) := fun k hk1 hk2 ↦ by
        rwa [show k = y.2 by omega]
      have h6 : typeOf bd flat H y.1 y.2 = typeOf bd flat H y.1 (y.2 + 1) := by
        simp only [typeOf, decide_eq_decide]
        exact ⟨fun h ↦ h.of_uncut (by simpa using h5), fun h ↦ h.of_uncut (by simpa using h5)⟩
      simp [hc, keepFactor, hU, h4, h6]
  have h3 : ∏ x : C, cost bd s w r x.val (χ x) = _ := prod_cost_eq bd (s := s) (w := w) (r := r)
    (χ := χ) fun x e hx ↦ by
      have h4 := h x
      rcases hx with hx | hx <;> rw [hx] at h4 <;> exact h4.1
  -- the inequalities of the numbers
  have n1 : #(markedCells χ) ≤ J := card_markedCells_le bd flat ord hdisj H h
  have n2 : #(specialCells χ) ≤ #N := card_specialCells_le bd flat ord hdisj H h
  have n3 := card_energyCells_le bd flat ord hr hCR H h
  have n4 : J ≤ 2 * 7 * #N + Fintype.card E := (H.card_marked_le bd flat ord hflat h7).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card fun y hy ↦ by
      obtain ⟨h5, h6⟩ := (H.mem_closing bd flat ord).1 hy
      exact mem_filter.2 ⟨h5, .inl h6⟩)) _)
  have n5 : (∑ t ∈ range R, 4 * #(univ.filter fun p ↦ flat p (H.config (t + 1)))) +
      r * #(energyCells χ) ≤ 2 * O := by
    refine (Nat.add_le_add_left n3 _).trans ?_
    rw [← sum_add_distrib, hO, mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have h5 := H.energy_le bd flat hbd h2 (t := t + 1) (Nat.succ_le_of_lt (mem_range.1 ht))
    omega
  rw [prod_pow_eq_pow_sum, h1, h3]
  set F := ∑ t ∈ range R, 4 * #(univ.filter fun p ↦ flat p (H.config (t + 1)))
  have h4 : w ^ F * w ^ (r * #(energyCells χ)) ≤ w ^ (2 * O) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hw n5
  have h5 : s ^ #(markedCells χ) * s ^ (14 * #(specialCells χ)) * s ^ J ≤
      s ^ (2 * Fintype.card E) * s ^ (42 * #N) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hs (by omega)
  have h6 : 0 < s ^ #(markedCells χ) * s ^ (14 * #(specialCells χ)) * s ^ J *
      w ^ (r * #(energyCells χ)) := by positivity
  refine le_of_mul_le_mul_right ?_ h6
  calc _ = (s ^ #(markedCells χ) * s ^ (14 * #(specialCells χ)) * s ^ J) *
        (w ^ F * w ^ (r * #(energyCells χ))) := by ring
    _ ≤ (s ^ (2 * Fintype.card E) * s ^ (42 * #N)) * w ^ (2 * O) :=
        mul_le_mul h5 h4 (by positivity) (by positivity)
    _ = _ := by
        rw [pow_mul s 14, pow_mul s 42, pow_mul w r]
        simp only [inv_pow]
        field_simp

end Reasons

/-! ### The sum -/

section Sum

variable {r R : ℕ} {C : Finset (P × ℕ)} {s w : ℝ}

/-- A product of sums over a finite set. -/
theorem prod_add_eq_sum_powerset {ι : Type*} [DecidableEq ι] (S : Finset ι) (A B : ι → ℝ) :
    ∏ i ∈ S, (A i + B i) = ∑ c ∈ S.powerset, ∏ i ∈ S, if i ∈ c then A i else B i := by
  rw [prod_add]
  refine sum_congr rfl fun c hc ↦ ?_
  have h1 := mem_powerset.1 hc
  rw [← prod_sdiff h1, mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi ↦ (ite_eq_right (mem_sdiff.1 hi).2).symm
  · exact prod_congr rfl fun i hi ↦ (ite_eq_left hi).symm

/-- The sum over the types and cuts of one link. -/
theorem sum_types_le (hs : 1 ≤ s) {x₁ Λ : ℝ} (hx : 0 ≤ x₁) (hΛ : 1 ≤ Λ)
    (hD : 1 + x₁ + x₁ * s⁻¹ * w ^ 2 ≤ Λ) (hO : w ^ 2 + x₁ * s⁻¹ * w ^ 2 + x₁ * s⁻¹ ≤ Λ)
    (U : Finset (E × ℕ)) (e : E) (R : ℕ) :
    ∑ σ : Fin (R + 1) → Bool, ∏ t ∈ range R,
      (x₁ * cutFactor s w U (e, t) (stopped σ t) (stopped σ (t + 1)) +
        keepFactor w U (e, t) (stopped σ t) (stopped σ (t + 1))) ≤
          2 * ∏ t ∈ range R, if (e, t) ∈ U then 1 else Λ := by
  have hs0 : 0 < s := one_pos.trans_le hs
  refine (sum_paths_le (K := fun t σ ↦ x₁ * cutFactor s w U (e, t) (σ t) (σ (t + 1)) +
    keepFactor w U (e, t) (σ t) (σ (t + 1))) (B := fun t ↦ if (e, t) ∈ U then 1 else Λ)
      (fun t σ ↦ add_nonneg (mul_nonneg hx (cutFactor_nonneg hs _ _ _ _))
        (keepFactor_nonneg _ _ _ _)) (fun t σ σ' h ↦ ?_) (fun t ↦ ?_) (fun t σ ↦ ?_) R).trans_eq ?_
  · simp only [h t t.le_succ, h (t + 1) le_rfl]
  · split_ifs <;> linarith
  · simp only [update_self, update_of_ne (Nat.lt_succ_self t).ne, Fintype.sum_bool]
    by_cases hU : (e, t) ∈ U
    · cases σ t <;> simp [cutFactor, keepFactor, hU]
    · cases σ t
      · simp only [cutFactor, keepFactor, hU, typeWeight, ite_false, Bool.or_true, Bool.or_false,
          ite_true, Bool.false_eq_true, mul_one]
        linarith
      · simp only [cutFactor, keepFactor, hU, typeWeight, ite_false, Bool.or_true, Bool.or_false,
          ite_true, Bool.false_eq_true, mul_one, Bool.true_eq_false]
        linarith
  · simp

theorem prod_range_prod_eq (f : E × ℕ → ℝ) : ∏ e : E, ∏ t ∈ range R, f (e, t) =
    ∏ y ∈ slots E R, f y := (prod_product univ (range R) f).symm

theorem prod_range_prod_eq' (f : E × ℕ → ℝ) : ∏ t ∈ range R, ∏ e : E, f (e, t) =
    ∏ y ∈ slots E R, f y := (prod_product_right univ (range R) f).symm

/-- The sum over the types and cuts of all links, for given reasons. -/
theorem sum_cuts_types_le (hs : 1 ≤ s) {x₁ Λ : ℝ} (hx : 0 ≤ x₁) (hΛ : 1 ≤ Λ)
    (hD : 1 + x₁ + x₁ * s⁻¹ * w ^ 2 ≤ Λ) (hO : w ^ 2 + x₁ * s⁻¹ * w ^ 2 + x₁ * s⁻¹ ≤ Λ)
    (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ bd x.1, e ∈ bd y.1 → x = y) (χ : C → Reason E)
    (hχ : ∀ x e, χ x = .inr (.inr (.inl e)) → e ∈ bd x.val.1) :
    ∑ c ∈ (slots E R).powerset, ∑ σ : E → Fin (R + 1) → Bool, x₁ ^ #c * ∏ y ∈ slots E R,
      (if y ∈ c then cutFactor s w (uncutSlots χ R r) y (stopped (σ y.1) y.2)
          (stopped (σ y.1) (y.2 + 1))
        else keepFactor w (uncutSlots χ R r) y (stopped (σ y.1) y.2)
          (stopped (σ y.1) (y.2 + 1))) ≤
      (2 * Λ ^ R) ^ Fintype.card E * (Λ ^ r)⁻¹ ^ #(uncutCells χ) := by
  classical
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set U := uncutSlots χ R r with hU
  have h1 : ∀ c ∈ (slots E R).powerset, ∀ σ : E → Fin (R + 1) → Bool,
      x₁ ^ #c * ∏ y ∈ slots E R, (if y ∈ c then cutFactor s w U y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1)) else keepFactor w U y (stopped (σ y.1) y.2)
          (stopped (σ y.1) (y.2 + 1))) = ∏ y ∈ slots E R, if y ∈ c then
            x₁ * cutFactor s w U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1))
              else keepFactor w U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)) :=
    fun c hc σ ↦ by
      rw [← prod_mem_eq_pow (mem_powerset.1 hc), ← prod_mul_distrib]
      refine prod_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
  rw [sum_congr rfl fun c hc ↦ sum_congr rfl fun σ _ ↦ h1 c hc σ, sum_comm]
  simp only [← prod_add_eq_sum_powerset]
  have h2 : ∀ σ : E → Fin (R + 1) → Bool, ∏ y ∈ slots E R,
      (x₁ * cutFactor s w U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)) +
        keepFactor w U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1))) =
      ∏ e, ∏ t ∈ range R, (x₁ * cutFactor s w U (e, t) (stopped (σ e) t) (stopped (σ e) (t + 1)) +
        keepFactor w U (e, t) (stopped (σ e) t) (stopped (σ e) (t + 1))) := fun σ ↦
    (prod_range_prod_eq fun y ↦ x₁ * cutFactor s w U y (stopped (σ y.1) y.2)
      (stopped (σ y.1) (y.2 + 1)) + keepFactor w U y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1))).symm
  simp only [h2]
  have h3 := (prod_univ_sum (fun _ : E ↦ (univ : Finset (Fin (R + 1) → Bool)))
    fun e σ ↦ ∏ t ∈ range R, (x₁ * cutFactor s w U (e, t) (stopped σ t) (stopped σ (t + 1)) +
      keepFactor w U (e, t) (stopped σ t) (stopped σ (t + 1)))).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h3]
  refine (prod_le_prod₀ (fun e _ ↦ sum_nonneg fun σ _ ↦ prod_nonneg fun t _ ↦ add_nonneg
    (mul_nonneg hx (cutFactor_nonneg hs _ _ _ _)) (keepFactor_nonneg _ _ _ _)) fun e _ ↦
      sum_types_le hs hx hΛ hD hO U e R).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ,
    prod_range_prod_eq fun y ↦ if y ∈ U then (1 : ℝ) else Λ, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the slots without a cut
  have hUs : U ⊆ slots E R := filter_subset _ _
  have h4 : (∏ y ∈ slots E R, if y ∈ U then (1 : ℝ) else Λ) * Λ ^ #U =
      (Λ ^ R) ^ Fintype.card E := by
    rw [← prod_mem_eq_pow hUs, ← prod_mul_distrib]
    refine (prod_congr rfl fun y _ ↦ (?_ : _ = Λ)).trans ?_
    · split_ifs <;> simp
    · rw [prod_const, slots, card_product, card_univ, card_range, ← pow_mul, mul_comm]
  have h5 : (Λ ^ r) ^ #(uncutCells χ) ≤ Λ ^ #U := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hΛ (card_uncutCells_le bd hdisj hr hCR hχ)
  rw [← h4, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left h5 (prod_nonneg fun y _ ↦ ?_)
  split_ifs <;> linarith

/-- The costs of all reasons at one cell. -/
theorem sum_cost_eq (hbd : ∀ p, #(bd p) = 4) (κ : ℝ) (x : P × ℕ) :
    ∑ ρ : Reason E, cost bd s w r x ρ * (if ∃ e, ρ = .inr (.inr (.inl e)) then κ else 1) =
      s⁻¹ + (w ^ r)⁻¹ + 4 * κ + 4 * (s ^ 14)⁻¹ := by
  classical
  have h1 : ∀ k : ℝ, ∑ e : E, (if e ∈ bd x.1 then k else 0) = 4 * k := fun k ↦ by
    rw [sum_ite_mem, univ_inter, sum_const, hbd, nsmul_eq_mul]
    norm_num
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, cost, reduceCtorEq, exists_false,
    ite_false, mul_one, Sum.inr.injEq, Sum.inl.injEq, exists_eq', ite_true, ite_mul, one_mul,
    zero_mul, h1]
  ring

/-- A cell is bad if it is neither ordered nor disordered. -/
def IsBadAt (r : ℕ) (g : ℕ → E → X) (x : P × ℕ) : Prop :=
  ¬ (∀ t, r * x.2 ≤ t → t ≤ r * (x.2 + 1) →
      (∀ e ∈ bd x.1, g t e = g (r * x.2) e) ∧ flat x.1 (g t)) ∧
    ¬ ((∀ e ∈ bd x.1, g (r * (x.2 + 1)) e ≠ g (r * x.2) e) ∧
      ∀ t, r * x.2 ≤ t → t ≤ r * (x.2 + 1) → ¬ flat x.1 (g t))

open scoped Classical in
/-- **The sum over the histories with many bad cells.** -/
theorem sum_bad_le (hs : 1 ≤ s) (hw : 1 ≤ w) {x Λ : ℝ} (hx : 0 ≤ x) (hΛ : 1 ≤ Λ)
    (hD : 1 + x * (Fintype.card X + 3 * s ^ 42) +
      x * (Fintype.card X + 3 * s ^ 42) * s⁻¹ * w ^ 2 ≤ Λ)
    (hO : w ^ 2 + x * (Fintype.card X + 3 * s ^ 42) * s⁻¹ * w ^ 2 +
      x * (Fintype.card X + 3 * s ^ 42) * s⁻¹ ≤ Λ) (hr : 0 < r)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (huniq : ∀ p, ∀ e ∈ bd p, ∀ g x x', flat p (update g e x) → flat p (update g e x') → x = x')
    (hbd : ∀ p, #(bd p) = 4) (h2 : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ 2)
    (h7 : ∀ e, #(nearLinks bd e) ≤ 7) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R)
    (hdisj : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.2 → ∀ e ∈ bd x.1, e ∈ bd y.1 → x = y) :
    ∑ g : Fin (R + 1) → E → X, (if ∀ y ∈ C, IsBadAt bd flat r (stopped g) y then
      ∏ t ∈ range R, ((∏ e, (x + if stopped g (t + 1) e = stopped g t e then 1 else 0)) *
        w ^ (4 * #(univ.filter fun p ↦ flat p (stopped g (t + 1))))) else 0) ≤
      (Fintype.card X * s ^ 2 * (2 * Λ ^ R)) ^ Fintype.card E *
        (s⁻¹ + (w ^ r)⁻¹ + 4 * (Λ ^ r)⁻¹ + 4 * (s ^ 14)⁻¹) ^ #C := by
  obtain ⟨ord⟩ : Nonempty (E ↪ ℕ) := ⟨(Fintype.equivFin E).toEmbedding.trans Fin.valEmbedding⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hz : 1 ≤ s ^ 42 := one_le_pow₀ hs
  -- the factor of the types and cuts
  set Φ : (C → Reason E) → Finset (E × ℕ) → (E → Fin (R + 1) → Bool) → ℝ := fun χ c σ ↦
    ∏ y ∈ slots E R, (if y ∈ c then cutFactor s w (uncutSlots χ R r) y (stopped (σ y.1) y.2)
      (stopped (σ y.1) (y.2 + 1)) else keepFactor w (uncutSlots χ R r) y (stopped (σ y.1) y.2)
        (stopped (σ y.1) (y.2 + 1))) with hΦ
  have hΦ0 : ∀ χ c σ, 0 ≤ Φ χ c σ := fun χ c σ ↦ prod_nonneg fun y _ ↦ by
    split_ifs
    exacts [cutFactor_nonneg hs _ _ _ _, keepFactor_nonneg _ _ _ _]
  have hcost : ∀ χ : C → Reason E, 0 ≤ ∏ y : C, cost bd s w r y.val (χ y) := fun χ ↦
    prod_nonneg fun y _ ↦ cost_nonneg bd hs hw _ _
  have hstep : ∀ c g t, 0 ≤ stepWeight bd flat ord r (s ^ 42) c t g := fun c g t ↦
    prod_nonneg fun e _ ↦ by split_ifs <;> positivity
  -- one path
  have key : ∀ g : Fin (R + 1) → E → X, (if ∀ y ∈ C, IsBadAt bd flat r (stopped g) y then
      ∏ t ∈ range R, ((∏ e, (x + if stopped g (t + 1) e = stopped g t e then 1 else 0)) *
        w ^ (4 * #(univ.filter fun p ↦ flat p (stopped g (t + 1))))) else 0) ≤
      ∑ c ∈ (slots E R).powerset, ∑ χ : C → Reason E, ∑ σ : E → Fin (R + 1) → Bool,
        s ^ (2 * Fintype.card E) * (∏ y : C, cost bd s w r y.val (χ y)) * (x ^ #c *
          (∏ t ∈ range R, stepWeight bd flat ord r (s ^ 42) c t (stopped g)) * Φ χ c σ) :=
    fun g ↦ by
      have hT : ∀ c χ σ, 0 ≤ s ^ (2 * Fintype.card E) * (∏ y : C, cost bd s w r y.val (χ y)) *
          (x ^ #c * (∏ t ∈ range R, stepWeight bd flat ord r (s ^ 42) c t (stopped g)) *
            Φ χ c σ) := fun c χ σ ↦ by
        have h1 := hcost χ
        have h3 := hΦ0 χ c σ
        have h4 : 0 ≤ ∏ t ∈ range R, stepWeight bd flat ord r (s ^ 42) c t (stopped g) :=
          prod_nonneg fun t _ ↦ hstep c _ t
        positivity
      split_ifs with hbad
      swap
      · exact sum_nonneg fun c _ ↦ sum_nonneg fun χ _ ↦ sum_nonneg fun σ _ ↦ hT c χ σ
      rw [prod_mul_distrib, prod_range_prod_eq' fun y ↦
        x + if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then (1 : ℝ) else 0,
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
      choose χ hχ using fun y : C ↦ exists_reason bd flat ord hflat hr H (hCR y.val y.property)
        (hbad y.val y.property).1 (hbad y.val y.property).2
      set σ : E → Fin (R + 1) → Bool := fun e i ↦ typeOf bd flat H e i with hσ
      refine le_trans ?_ ((single_le_sum (fun σ _ ↦ hT c χ σ) (mem_univ σ)).trans
        (single_le_sum (f := fun χ ↦ ∑ σ, _) (fun χ _ ↦ sum_nonneg fun σ _ ↦ hT c χ σ)
          (mem_univ χ)))
      have h1 := weight_le bd flat ord hdisj hs hw hr hCR hflat hbd h2 h7 H hχ
      have h3 : ∀ e t, t ≤ R → stopped (σ e) t = typeOf bd flat H e t := fun e t ht ↦ by
        rw [stopped_of_le _ ht]
      have h4 : (∏ y ∈ slots E R,
          if y ∈ H.cuts then cutFactor s w (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
            (typeOf bd flat H y.1 (y.2 + 1))
          else keepFactor w (uncutSlots χ R r) y (typeOf bd flat H y.1 y.2)
            (typeOf bd flat H y.1 (y.2 + 1))) = Φ χ c σ := prod_congr rfl fun y hy ↦ by
        have h5 := mem_slots.1 hy
        rw [h3 _ _ h5.le, h3 _ _ h5]
        rfl
      have h5 : ∏ t ∈ range R, stepWeight bd flat ord r (s ^ 42) c t (stopped g) =
          (s ^ 42) ^ #(specialCuts bd flat ord H r) := by
        have h6 : specialCuts bd flat ord H r ⊆ slots E R := (filter_subset _ _).trans hcs
        simp only [stepWeight]
        rw [prod_range_prod_eq' fun y ↦ if y ∈ c then
          (if IsSpecial bd flat ord r (stopped g) y.1 y.2 then s ^ 42 else 1)
            else if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then 1 else 0,
          ← prod_mem_eq_pow h6]
        refine prod_congr rfl fun y _ ↦ ?_
        have h7 : y ∈ specialCuts bd flat ord H r ↔
          y ∈ c ∧ IsSpecial bd flat ord r (stopped g) y.1 y.2 := mem_filter
        by_cases hy : y ∈ c
        · simp [h7, hy]
        · simp [h7, hy, hcut y.1 y.2 hy]
      have h6 : (∏ y ∈ slots E R, if y ∈ c then x else
          if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then (1 : ℝ) else 0) = x ^ #c := by
        rw [← prod_mem_eq_pow hcs]
        refine prod_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ c
        · simp [hy]
        · simp [hy, hcut y.1 y.2 hy]
      rw [h6, h5]
      rw [h4] at h1
      calc _ ≤ x ^ #c * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  -- the sum over the paths first
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set x₁ := x * (q + 3 * s ^ 42) with hx₁
  have hx₁0 : 0 ≤ x₁ := by positivity
  set κ := (Λ ^ r)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hlast : ∀ χ : C → Reason E, (∏ y : C, cost bd s w r y.val (χ y)) *
      ∑ c ∈ (slots E R).powerset, ∑ σ, x₁ ^ #c * Φ χ c σ ≤
        (2 * Λ ^ R) ^ Fintype.card E * ∏ y : C, (cost bd s w r y.val (χ y) *
          if ∃ e, χ y = .inr (.inr (.inl e)) then κ else 1) := fun χ ↦ by
    by_cases hχ : ∀ y e, χ y = .inr (.inr (.inl e)) → e ∈ bd y.val.1
    · have h1 := sum_cuts_types_le bd hs hx₁0 hΛ hD hO hr hCR hdisj χ hχ
      rw [prod_mul_distrib]
      have h3 : ∏ y : C, (if ∃ e, χ y = .inr (.inr (.inl e)) then κ else 1) =
          κ ^ #(uncutCells χ) := by
        rw [← prod_mem_eq_pow (subset_univ _)]
        exact prod_congr rfl fun y _ ↦ by simp [uncutCells]
      rw [h3, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 (hcost χ)
    · push Not at hχ
      obtain ⟨y, e, h1, h3⟩ := hχ
      have h4 : cost bd s w r y.val (χ y) = 0 := by simp [h1, cost, h3]
      rw [prod_eq_zero (mem_univ y) h4, zero_mul, prod_eq_zero (mem_univ y) (by rw [h4, zero_mul]),
        mul_zero]
  calc _ ≤ ∑ g : Fin (R + 1) → E → X, ∑ c ∈ (slots E R).powerset, ∑ χ : C → Reason E,
        ∑ σ : E → Fin (R + 1) → Bool,
          s ^ (2 * Fintype.card E) * (∏ y : C, cost bd s w r y.val (χ y)) * (x ^ #c *
            (∏ t ∈ range R, stepWeight bd flat ord r (s ^ 42) c t (stopped g)) * Φ χ c σ) :=
        sum_le_sum fun g _ ↦ key g
    _ = ∑ χ : C → Reason E, ∑ c ∈ (slots E R).powerset, ∑ σ : E → Fin (R + 1) → Bool,
          s ^ (2 * Fintype.card E) * (∏ y : C, cost bd s w r y.val (χ y)) * (x ^ #c *
            (∑ g : Fin (R + 1) → E → X,
              ∏ t ∈ range R, stepWeight bd flat ord r (s ^ 42) c t (stopped g)) * Φ χ c σ) := by
        rw [sum_comm]
        simp only [sum_comm (s := (univ : Finset (Fin (R + 1) → E → X)))]
        rw [sum_comm]
        refine sum_congr rfl fun χ _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun σ _ ↦ ?_
        rw [← mul_sum, ← sum_mul, ← mul_sum]
    _ ≤ ∑ χ : C → Reason E, ∑ c ∈ (slots E R).powerset, ∑ σ : E → Fin (R + 1) → Bool,
          s ^ (2 * Fintype.card E) * (∏ y : C, cost bd s w r y.val (χ y)) * (x ^ #c *
            (q ^ Fintype.card E * (q + 3 * s ^ 42) ^ #c) * Φ χ c σ) := by
        refine sum_le_sum fun χ _ ↦ sum_le_sum fun c hc ↦ sum_le_sum fun σ _ ↦ ?_
        have h1 := hcost χ
        have h3 := hΦ0 χ c σ
        have h4 := sum_stepWeight_le bd flat ord huniq h2 (r := r) hz c R (mem_powerset.1 hc)
        rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at h4
        gcongr
    _ = (q * s ^ 2) ^ Fintype.card E * ∑ χ : C → Reason E,
          (∏ y : C, cost bd s w r y.val (χ y)) *
            ∑ c ∈ (slots E R).powerset, ∑ σ, x₁ ^ #c * Φ χ c σ := by
        simp only [mul_sum]
        refine sum_congr rfl fun χ _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun σ _ ↦ ?_
        rw [hx₁, mul_pow x, mul_pow q, ← pow_mul]
        ring
    _ ≤ (q * s ^ 2) ^ Fintype.card E * ∑ χ : C → Reason E, (2 * Λ ^ R) ^ Fintype.card E *
          ∏ y : C, (cost bd s w r y.val (χ y) *
            if ∃ e, χ y = .inr (.inr (.inl e)) then κ else 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ hlast χ) (by positivity)
    _ = _ := by
        rw [← mul_sum, ← mul_assoc, ← mul_pow]
        congr 1
        have h1 := (prod_univ_sum (fun _ : C ↦ (univ : Finset (Reason E))) fun y ρ ↦
          cost bd s w r y.val ρ * if ∃ e, ρ = .inr (.inr (.inl e)) then κ else 1).symm
        rw [Fintype.piFinset_univ] at h1
        rw [h1]
        have h3 := fun y : C ↦ sum_cost_eq bd (s := s) (w := w) (r := r) hbd κ y.val
        rw [prod_congr rfl fun y _ ↦ (Eq.trans (by congr) (h3 y)), prod_const, card_univ,
          Fintype.card_coe]

end Sum

end LinkHistory

end LGT

end
