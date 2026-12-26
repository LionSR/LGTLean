/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Histories of link variables that change at cuts

A finite set `E` of links with values in `X`, and a set of plaquettes `p` with the links `bd p`. In
a configuration `g : E → X` some plaquettes are *flat*, a condition on the values of their links. A
**history** (`LGT.LinkHistory`) consists of configurations `g 0, …, g R` and a set of *cuts*
`(e, t)`, `t < R`; the value of `e` can change from `t` to `t + 1` only if `(e, t)` is a cut. In
each step the links are updated one after the other, in the order `ord`.

* `LGT.LinkHistory.IsOrdered`: a link `e` is of the ordered type at the time `t` if a plaquette at
  `e` is flat at some time that is not separated from `t` by a cut of `e`.
* `LGT.LinkHistory.marked`: the cuts at which the link is of the ordered type before or after.
* `LGT.LinkHistory.closing`: the cuts at which the new value makes a plaquette at the link flat,
  together with the values that the other links have at this moment.

Results:

* `LGT.LinkHistory.card_marked_le`: **if every link has at most `K` links in its plaquettes, itself
  included, then `#marked ≤ 2 K #closing + #E`.** *Reason:* of the links of a plaquette that is flat
  at a time, consider the one that was updated last. Its update made the plaquette flat.
* `LGT.LinkHistory.energy_le`: for plaquettes with four links and links in at most two plaquettes,
  `4 #flat + #mixed + 4 #excited ≤ 2 #ordered` at each time. Here a plaquette is mixed if it has
  links of both types, and excited if all its links are of the ordered type and it is not flat.
* `LGT.LinkHistory.cell_cases`: **the reasons for a bad cell.** A plaquette between two times is a
  good cell if all its links have the same values and it is flat at both times, or all have
  different values and it is not flat at both times. If it is neither, there is a marked cut, or a
  mixed or an excited plaquette during the whole time, or a link of the disordered type without a
  cut, or one that returns to its value at a cut.

The use is a Peierls argument for a Hamiltonian with projections on flat plaquettes and on uniform
links, when the number of the values is large; see section 3 of
`docs/conjectures/large_group_quantum_transition.md`. The file mentions no gauge group; it belongs
in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

namespace LGT

/-- **A history of link variables** on the times `0, …, R`, with the cuts at which they can
change. -/
structure LinkHistory (E X : Type*) (R : ℕ) where
  /-- The configuration at a time. -/
  config : ℕ → E → X
  /-- The cuts: a link and the time before the change. -/
  cuts : Finset (E × ℕ)
  lt_of_mem : ∀ x ∈ cuts, x.2 < R
  eq_of_notMem : ∀ e t, (e, t) ∉ cuts → config (t + 1) e = config t e

namespace LinkHistory

variable {E X P : Type*} [Fintype E] [DecidableEq E] {R : ℕ} (H : LinkHistory E X R)
  (bd : P → Finset E) (flat : P → (E → X) → Prop) (ord : E ↪ ℕ)

/-- There is no cut of `e` between the times `s` and `t`. -/
def Uncut (e : E) (s t : ℕ) : Prop := ∀ k, s ≤ k → k < t → (e, k) ∉ H.cuts

variable {H} in
theorem Uncut.config_eq {e : E} {s t : ℕ} (h : H.Uncut e s t) (hst : s ≤ t) :
    H.config t e = H.config s e := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [H.eq_of_notMem e t (h t hst t.lt_succ_self),
      ih fun k h1 h2 ↦ h k h1 (h2.trans t.lt_succ_self)]

variable {H} in
theorem Uncut.trans {e : E} {s t u : ℕ} (h : H.Uncut e s t) (h' : H.Uncut e t u) : H.Uncut e s u :=
  fun k h1 h2 ↦ (lt_or_ge k t).elim (h k h1) fun h3 ↦ h' k h3 h2

/-- **The ordered type**: a plaquette at `e` is flat at a time that is not separated from `t` by a
cut of `e`. -/
def IsOrdered (e : E) (t : ℕ) : Prop :=
  ∃ s ≤ R, H.Uncut e (min s t) (max s t) ∧ ∃ p, e ∈ bd p ∧ flat p (H.config s)

variable {H bd flat} in
/-- The type is constant between cuts. -/
theorem IsOrdered.of_uncut {e : E} {t u : ℕ} (h : H.IsOrdered bd flat e t)
    (hu : H.Uncut e (min t u) (max t u)) : H.IsOrdered bd flat e u := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨s, hs, fun k hk1 hk2 ↦ ?_, h2⟩
  by_cases h3 : min s t ≤ k ∧ k < max s t
  · exact h1 k h3.1 h3.2
  · refine hu k ?_ ?_ <;> omega

variable {H bd flat} in
theorem isOrdered_of_flat {e : E} {t : ℕ} (ht : t ≤ R) {p : P} (he : e ∈ bd p)
    (h : flat p (H.config t)) : H.IsOrdered bd flat e t :=
  ⟨t, ht, fun k h1 h2 ↦ absurd (h1.trans_lt h2) (by simp), p, he, h⟩

/-- The configuration at the moment after the update of `e` in the step from `t` to `t + 1`. -/
def current (e : E) (t : ℕ) (f : E) : X :=
  if ord f ≤ ord e then H.config (t + 1) f else H.config t f

open scoped Classical in
/-- The cuts at which the link is of the ordered type before or after. -/
noncomputable def marked : Finset (E × ℕ) :=
  H.cuts.filter fun x ↦ H.IsOrdered bd flat x.1 x.2 ∨ H.IsOrdered bd flat x.1 (x.2 + 1)

open scoped Classical in
/-- **The cuts that close a plaquette**: the new value makes a plaquette at the link flat. -/
noncomputable def closing : Finset (E × ℕ) :=
  H.cuts.filter fun x ↦ ∃ p, x.1 ∈ bd p ∧ flat p (H.current ord x.1 x.2)

theorem mem_closing {x : E × ℕ} : x ∈ H.closing bd flat ord ↔
    x ∈ H.cuts ∧ ∃ p, x.1 ∈ bd p ∧ flat p (H.current ord x.1 x.2) := by
  classical
  exact mem_filter

open scoped Classical in
/-- The starts of the intervals of the ordered type. -/
noncomputable def starts : Finset (E × ℕ) := H.cuts.filter fun x ↦ H.IsOrdered bd flat x.1 (x.2 + 1)

open scoped Classical in
/-- The ends of the intervals of the ordered type. -/
noncomputable def ends : Finset (E × ℕ) := H.cuts.filter fun x ↦ H.IsOrdered bd flat x.1 x.2

theorem card_marked_le_add :
    #(H.marked bd flat) ≤ #(H.starts bd flat) + #(H.ends bd flat) := by
  classical
  refine (card_le_card fun x hx ↦ ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  rcases h2 with h2 | h2
  · exact mem_union_right _ (mem_filter.2 ⟨h1, h2⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)

/-- The last cut of `e` before the time `s`, if there is one. -/
theorem exists_last_cut (e : E) (s : ℕ) : H.Uncut e 0 s ∨
    ∃ k < s, (e, k) ∈ H.cuts ∧ H.Uncut e (k + 1) s := by
  induction s with
  | zero => exact .inl fun k _ h ↦ absurd h k.not_lt_zero
  | succ s ih =>
    by_cases h : (e, s) ∈ H.cuts
    · exact .inr ⟨s, s.lt_succ_self, h, fun k h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl _)⟩
    have h1 : H.Uncut e s (s + 1) := fun k h2 h3 ↦ by
      rwa [show k = s by omega]
    rcases ih with ih | ⟨k, hk, h2, h3⟩
    · exact .inl (ih.trans h1)
    · exact .inr ⟨k, hk.trans s.lt_succ_self, h2, h3.trans h1⟩

/-- **Every end has a start**, apart from the first interval of each link. -/
theorem card_ends_le : #(H.ends bd flat) ≤ #(H.starts bd flat) + Fintype.card E := by
  classical
  -- the start of the interval that ends at the cut
  have key : ∀ x : E × ℕ, ∃ y : (E × ℕ) ⊕ E, x ∈ H.ends bd flat →
      (∃ k < x.2, y = .inl (x.1, k) ∧ (x.1, k) ∈ H.starts bd flat ∧ H.Uncut x.1 (k + 1) x.2) ∨
        (y = .inr x.1 ∧ H.Uncut x.1 0 x.2) := fun x ↦ by
    rcases H.exists_last_cut x.1 x.2 with h | ⟨k, hk, h1, h2⟩
    · exact ⟨.inr x.1, fun _ ↦ .inr ⟨rfl, h⟩⟩
    · refine ⟨.inl (x.1, k), fun hx ↦ .inl ⟨k, hk, rfl, mem_filter.2 ⟨h1, ?_⟩, h2⟩⟩
      exact (mem_filter.1 hx).2.of_uncut (by
        rwa [min_eq_right (Nat.succ_le_of_lt hk), max_eq_left (Nat.succ_le_of_lt hk)])
  choose F hF using key
  refine (card_le_card_of_injOn (t := (H.starts bd flat).disjSum univ) F (fun x hx ↦ ?_)
    fun x hx y hy h ↦ ?_).trans_eq (by rw [card_disjSum, card_univ])
  · rcases hF x hx with ⟨k, -, h1, h2, -⟩ | ⟨h1, -⟩
    · rw [h1]
      exact mem_coe.2 (inl_mem_disjSum.2 h2)
    · rw [h1]
      exact mem_coe.2 (inr_mem_disjSum.2 (mem_univ _))
  · -- two cuts after the same start
    have hxc := (mem_filter.1 (mem_coe.1 hx)).1
    have hyc := (mem_filter.1 (mem_coe.1 hy)).1
    have main : ∀ k, k ≤ x.2 → k ≤ y.2 → x.1 = y.1 → H.Uncut x.1 k x.2 → H.Uncut y.1 k y.2 →
        x = y := fun k h1 h2 h3 h4 h5 ↦ by
      refine Prod.ext h3 ?_
      rcases lt_trichotomy x.2 y.2 with h6 | h6 | h6
      · exact absurd (by rw [← h3]; exact hxc) (h5 x.2 h1 h6)
      · exact h6
      · exact absurd (by rw [h3]; exact hyc) (h4 y.2 h2 h6)
    rcases hF x hx with ⟨k, hk, h1, -, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hF y hy with ⟨k', hk', h1', -, h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1, h1'] at h
    · obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inl_injective h)
      subst h4
      exact main (k + 1) hk hk' h3 h2 h2'
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact main 0 (Nat.zero_le _) (Nat.zero_le _) (Sum.inr_injective h) h2 h2'

variable [Fintype P]

open scoped Classical in
/-- The links in the plaquettes at a link. -/
noncomputable def nearLinks (e : E) : Finset E := univ.filter fun f ↦ ∃ p, e ∈ bd p ∧ f ∈ bd p

/-- The order of the updates. -/
def moment (x : E × ℕ) : ℕ ×ₗ ℕ := toLex (x.2, ord x.1)

/-- **The update that closed the plaquette.** For every start `x` of an ordered interval there is a
closing cut `y` such that `x.1` is in a plaquette at `y.1`, `x` is not later than `y`, and there is
no cut of `x.1` between them. -/
theorem exists_closing (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    {x : E × ℕ} (hx : x ∈ H.starts bd flat) : ∃ y ∈ H.closing bd flat ord,
      x.1 ∈ nearLinks bd y.1 ∧ moment ord x ≤ moment ord y ∧
        ∀ k, (x.1, k) ∈ H.cuts → moment ord (x.1, k) ≤ moment ord y → k ≤ x.2 := by
  classical
  obtain ⟨hxc, s, hs, hrun, p, hep, hp⟩ := mem_filter.1 hx
  -- the interval begins after the cut
  have hxs : x.2 + 1 ≤ s := by
    by_contra h
    exact hrun x.2 (by omega) (by omega) hxc
  rw [min_eq_right hxs, max_eq_left hxs] at hrun
  -- the last update of a link of `p` before the time `s`
  set A : Finset (E × ℕ) := H.cuts.filter fun y ↦ y.1 ∈ bd p ∧ y.2 < s with hA
  have hxA : x ∈ A := mem_filter.2 ⟨hxc, hep, hxs⟩
  obtain ⟨y, hyA, hmax⟩ := exists_max_image A (moment ord) ⟨x, hxA⟩
  obtain ⟨hyc, hyp, hys⟩ := mem_filter.1 hyA
  refine ⟨y, (H.mem_closing bd flat ord).2 ⟨hyc, p, hyp, hflat p _ _ (fun f hf ↦ ?_) hp⟩,
    mem_filter.2 ⟨mem_univ _, p, hyp, hep⟩, hmax x hxA, fun k hk hky ↦ ?_⟩
  · -- the values at the moment are those at the time `s`
    have h1 : ∀ k, (f, k) ∈ H.cuts → k < s → moment ord (f, k) ≤ moment ord y := fun k h2 h3 ↦
      hmax _ (mem_filter.2 ⟨h2, hf, h3⟩)
    unfold current
    split_ifs with h2
    · refine Uncut.config_eq (fun k h3 h4 h5 ↦ ?_) hys
      have h6 := h1 k h5 h4
      rw [moment, moment, Prod.Lex.toLex_le_toLex] at h6
      dsimp only at h6
      omega
    · refine Uncut.config_eq (fun k h3 h4 h5 ↦ ?_) hys.le
      have h6 := h1 k h5 h4
      rw [moment, moment, Prod.Lex.toLex_le_toLex] at h6
      dsimp only at h6
      omega
  · by_contra h
    have h1 : k < s := by
      rw [moment, moment, Prod.Lex.toLex_le_toLex] at hky
      dsimp only at hky
      omega
    exact hrun k (by omega) h1 hk

theorem card_starts_le (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') {K : ℕ}
    (hK : ∀ e, #(nearLinks bd e) ≤ K) : #(H.starts bd flat) ≤ K * #(H.closing bd flat ord) := by
  classical
  choose! F hF using fun x (hx : x ∈ H.starts bd flat) ↦ H.exists_closing bd flat ord hflat hx
  refine card_le_mul_card_image_of_maps_to (fun x hx ↦ (hF x hx).1) K fun y _ ↦ ?_
  refine (card_le_card_of_injOn Prod.fst (fun x hx ↦ ?_) fun x hx x' hx' h ↦ ?_).trans (hK y.1)
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    rw [← h2]
    exact (hF x h1).2.1
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 hx')
    obtain ⟨-, -, h3, h4⟩ := hF x h1
    obtain ⟨-, -, h3', h4'⟩ := hF x' h1'
    rw [h2] at h3 h4
    rw [h2'] at h3' h4'
    have hc := (mem_filter.1 h1).1
    have hc' := (mem_filter.1 h1').1
    have h : x.1 = x'.1 := h
    refine Prod.ext h (le_antisymm (h4' x.2 ?_ ?_) (h4 x'.2 ?_ ?_))
    · rw [← h]; exact hc
    · rw [← h]; exact h3
    · rw [h]; exact hc'
    · rw [h]; exact h3'

/-- **The marked cuts are paid for by closing cuts.** -/
theorem card_marked_le (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') {K : ℕ}
    (hK : ∀ e, #(nearLinks bd e) ≤ K) :
    #(H.marked bd flat) ≤ 2 * K * #(H.closing bd flat ord) + Fintype.card E := by
  have h1 := H.card_marked_le_add bd flat
  have h2 := H.card_ends_le bd flat
  have h3 := H.card_starts_le bd flat ord hflat hK
  nlinarith

/-! ### The energy -/

open scoped Classical in
/-- The plaquettes with links of both types. -/
noncomputable def mixedPlaqs (t : ℕ) : Finset P := univ.filter fun p ↦
  (∃ e ∈ bd p, H.IsOrdered bd flat e t) ∧ ∃ e ∈ bd p, ¬ H.IsOrdered bd flat e t

open scoped Classical in
/-- The plaquettes with all links of the ordered type that are not flat. -/
noncomputable def excitedPlaqs (t : ℕ) : Finset P := univ.filter fun p ↦
  (∀ e ∈ bd p, H.IsOrdered bd flat e t) ∧ ¬ flat p (H.config t)

open scoped Classical in
/-- **The energy of a time**, for plaquettes with four links and links in at most two plaquettes. -/
theorem energy_le (h4 : ∀ p, #(bd p) = 4) (h2 : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ 2) {t : ℕ}
    (ht : t ≤ R) : 4 * #(univ.filter fun p ↦ flat p (H.config t)) + #(H.mixedPlaqs bd flat t) +
      4 * #(H.excitedPlaqs bd flat t) ≤ 2 * #(univ.filter fun e ↦ H.IsOrdered bd flat e t) := by
  -- one plaquette
  have h1 : ∀ p, 4 * (if flat p (H.config t) then 1 else 0) +
      (if p ∈ H.mixedPlaqs bd flat t then 1 else 0) +
        4 * (if p ∈ H.excitedPlaqs bd flat t then 1 else 0) ≤
          #((bd p).filter fun e ↦ H.IsOrdered bd flat e t) := fun p ↦ by
    by_cases hf : flat p (H.config t)
    · have h3 : ∀ e ∈ bd p, H.IsOrdered bd flat e t := fun e he ↦ isOrdered_of_flat ht he hf
      have h5 : p ∉ H.mixedPlaqs bd flat t := fun h ↦ by
        obtain ⟨e, he, h6⟩ := (mem_filter.1 h).2.2
        exact h6 (h3 e he)
      have h6 : p ∉ H.excitedPlaqs bd flat t := fun h ↦ (mem_filter.1 h).2.2 hf
      rw [filter_true_of_mem h3, h4]
      simp [hf, h5, h6]
    by_cases hm : p ∈ H.mixedPlaqs bd flat t
    · obtain ⟨⟨e, he, h3⟩, e', he', h5⟩ := (mem_filter.1 hm).2
      have h6 : p ∉ H.excitedPlaqs bd flat t := fun h ↦ h5 ((mem_filter.1 h).2.1 e' he')
      have h7 : 0 < #((bd p).filter fun e ↦ H.IsOrdered bd flat e t) :=
        card_pos.2 ⟨e, mem_filter.2 ⟨he, h3⟩⟩
      simp only [hf, hm, h6, ite_false, ite_true]
      omega
    by_cases hx : p ∈ H.excitedPlaqs bd flat t
    · rw [filter_true_of_mem (mem_filter.1 hx).2.1, h4]
      simp [hf, hm, hx]
    · simp [hf, hm, hx]
  have h3 := sum_le_sum fun p (_ : p ∈ (univ : Finset P)) ↦ h1 p
  -- every link is counted at most twice
  have h5 : ∑ p, #((bd p).filter fun e ↦ H.IsOrdered bd flat e t) ≤
      2 * #(univ.filter fun e ↦ H.IsOrdered bd flat e t) := by
    calc _ = ∑ p, ∑ e with H.IsOrdered bd flat e t, if e ∈ bd p then 1 else 0 := by
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← card_filter]
          congr 1
          ext e
          simp only [mem_filter, mem_univ, true_and]
          exact and_comm
      _ = ∑ e with H.IsOrdered bd flat e t, #(univ.filter fun p ↦ e ∈ bd p) := by
          rw [sum_comm]
          simp only [card_filter]
      _ ≤ ∑ e with H.IsOrdered bd flat e t, 2 := sum_le_sum fun e _ ↦ h2 e
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
  refine le_trans (le_of_eq ?_) (h3.trans h5)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h6 : ∀ S : Finset P, #S = ∑ p, if p ∈ S then 1 else 0 := fun S ↦ by
    rw [sum_ite_mem, univ_inter, card_eq_sum_ones]
  rw [card_filter, h6 (H.mixedPlaqs bd flat t), h6 (H.excitedPlaqs bd flat t)]

/-! ### Bad cells -/

/-- All links have the same values at the two times, and the plaquette is flat at both. -/
def IsOrderedCell (p : P) (a b : ℕ) : Prop :=
  (∀ e ∈ bd p, H.config b e = H.config a e) ∧ flat p (H.config a) ∧ flat p (H.config b)

/-- All links have different values at the two times, and the plaquette is not flat at both. -/
def IsDisorderedCell (p : P) (a b : ℕ) : Prop :=
  (∀ e ∈ bd p, H.config b e ≠ H.config a e) ∧ ¬ flat p (H.config a) ∧ ¬ flat p (H.config b)

/-- **The reasons for a bad cell.** -/
theorem cell_cases (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') {p : P}
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) (ho : ¬ H.IsOrderedCell bd flat p a b)
    (hd : ¬ H.IsDisorderedCell bd flat p a b) :
    -- a marked cut
    (∃ e ∈ bd p, ∃ t, a ≤ t ∧ t < b ∧ (e, t) ∈ H.marked bd flat) ∨
    -- a mixed or an excited plaquette at all times
    (∀ t, a ≤ t → t ≤ b → p ∈ H.mixedPlaqs bd flat t) ∨
    (∀ t, a ≤ t → t ≤ b → p ∈ H.excitedPlaqs bd flat t) ∨
    -- a link of the disordered type without a cut
    (∃ e ∈ bd p, (∀ t, a ≤ t → t ≤ b → ¬ H.IsOrdered bd flat e t) ∧ H.Uncut e a b) ∨
    -- a link of the disordered type that returns to its value
    ∃ e ∈ bd p, (∀ t, a ≤ t → t ≤ b → ¬ H.IsOrdered bd flat e t) ∧
      ∃ t, a ≤ t ∧ t < b ∧ (e, t) ∈ H.cuts ∧ H.config (t + 1) e = H.config a e := by
  classical
  by_cases hα : ∃ e ∈ bd p, ∃ t, a ≤ t ∧ t < b ∧ (e, t) ∈ H.marked bd flat
  · exact .inl hα
  refine .inr ?_
  push Not at hα
  -- the types are constant
  have hty : ∀ e ∈ bd p, ∀ t, a ≤ t → t ≤ b →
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
  -- a link of the ordered type has no cut
  have hun : ∀ e ∈ bd p, H.IsOrdered bd flat e a → H.Uncut e a b := fun e he h k h1 h2 h3 ↦
    hα e he k h1 h2 (mem_filter.2 ⟨h3, .inl ((hty e he k h1 h2.le).2 h)⟩)
  by_cases hO : ∀ e ∈ bd p, H.IsOrdered bd flat e a
  · -- all links are of the ordered type: the configuration is constant
    have hc : ∀ t, a ≤ t → t ≤ b → ∀ e ∈ bd p, H.config t e = H.config a e := fun t h1 h2 e he ↦
      Uncut.config_eq (fun k h3 h4 ↦ hun e he (hO e he) k h3 (h4.trans_le h2)) h1
    have hf : ¬ flat p (H.config a) := fun h ↦ ho ⟨hc b hab le_rfl, h,
      hflat p _ _ (fun e he ↦ (hc b hab le_rfl e he).symm) h⟩
    exact .inr (.inl fun t h1 h2 ↦ mem_filter.2 ⟨mem_univ _,
      fun e he ↦ (hty e he t h1 h2).2 (hO e he), fun h ↦ hf (hflat p _ _ (hc t h1 h2) h)⟩)
  push Not at hO
  obtain ⟨e₁, he₁, h₁⟩ := hO
  by_cases hD : ∃ e ∈ bd p, H.IsOrdered bd flat e a
  · obtain ⟨e₂, he₂, h₂⟩ := hD
    exact .inl fun t h1 h2 ↦ mem_filter.2 ⟨mem_univ _, ⟨e₂, he₂, (hty e₂ he₂ t h1 h2).2 h₂⟩,
      e₁, he₁, fun h ↦ h₁ ((hty e₁ he₁ t h1 h2).1 h)⟩
  -- all links are of the disordered type
  push Not at hD
  have hD' : ∀ e ∈ bd p, ∀ t, a ≤ t → t ≤ b → ¬ H.IsOrdered bd flat e t := fun e he t h1 h2 h ↦
    hD e he ((hty e he t h1 h2).1 h)
  have hnf : ∀ t, a ≤ t → t ≤ b → ¬ flat p (H.config t) := fun t h1 h2 h ↦
    hD' e₁ he₁ t h1 h2 (isOrdered_of_flat (h2.trans hb) he₁ h)
  obtain ⟨e, he, h3⟩ : ∃ e ∈ bd p, H.config b e = H.config a e := by
    by_contra! h
    exact hd ⟨h, hnf a le_rfl hab, hnf b hab le_rfl⟩
  rcases H.exists_last_cut e b with h5 | ⟨k, hk, h5, h6⟩
  · exact .inr (.inr (.inl ⟨e, he, hD' e he, fun k _ h7 ↦ h5 k (Nat.zero_le _) h7⟩))
  by_cases hka : a ≤ k
  · exact .inr (.inr (.inr ⟨e, he, hD' e he, k, hka, hk, h5, by rw [← h6.config_eq hk, h3]⟩))
  · exact .inr (.inr (.inl ⟨e, he, hD' e he, fun j h7 h8 ↦ h6 j (by omega) h8⟩))

end LinkHistory

end LGT
