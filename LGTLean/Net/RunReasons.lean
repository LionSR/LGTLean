/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellHistorySum
import LGTLean.Net.RunConstraints

/-!
# The reasons of bad cells, in terms of bound runs

The cells `y ∈ Y` and their kinds are those of `LGTLean/Net/CellHistories.lean`, the runs of a
history and the bound ones those of `LGTLean/Net/RunConstraints.lean`. Let `O e t` say that the run
of `e` at the time `t` is bound. A cell that is bad in a slab of `r` steps has one of three reasons
(`LGT.RunConstraints.exists_reason`):

* one of its variables has a cut in the slab, and the run before it or the one after it is bound;
* it is *costly* during the whole slab, in the sense of `LGT.LinkHistory.IsCostly` for the set of
  the variables that are bound;
* one of its variables has no cut in the slab and is not bound.

Cells may have variables in common. Let `M e` bound the number of the cells with the variable `e`.

* `LGT.RunConstraints.prod_bound_sq_le`: for `0 ≤ f ≤ 1` the product of `(f e)²` over the bound runs
  is at most that of `f e` over the cuts next to a bound run.
* `LGT.RunConstraints.prod_marked_le`, `LGT.RunConstraints.prod_uncut_le`,
  `LGT.RunConstraints.card_costly_le`: what the cells with each of the reasons cost.
-/

open Finset Function

noncomputable section

namespace LGT.RunConstraints

open LinkHistory

variable {E X P Y : Type*}

/-! ### Reasons -/

/-- The reasons of a bad cell: a cut next to a bound run, a cost during the slab, or a variable
without a cut. -/
abbrev Why (E : Type*) := Unit ⊕ Unit ⊕ E

section Reasons

variable [DecidableEq E] (bd : P → Finset E) (flat : P → (E → X) → Prop) (var : Y → Finset E)
  (con : Y → Finset P) (kinds : Y → Finset E → Prop) (r : ℕ) (c : Finset (E × ℕ))
  (O : ℕ → Finset E) (h : ℕ → E → X)

/-- The reason `ρ` holds for the cell `x.1` in the slab `x.2`. -/
def IsReason (x : Y × ℕ) : Why E → Prop
  | .inl _ => ∃ e ∈ var x.1, ∃ t, t / r = x.2 ∧ (e, t) ∈ c ∧ (e ∈ O t ∨ e ∈ O (t + 1))
  | .inr (.inl _) => ∀ t, t / r = x.2 →
      IsCostly bd flat var con kinds x.1 (O (t + 1)) (h (t + 1))
  | .inr (.inr e) => e ∈ var x.1 ∧ ∀ t, t / r = x.2 → (e, t) ∉ c ∧ e ∉ O t ∧ e ∉ O (t + 1)

/-- **Every bad cell has a reason.** -/
theorem exists_reason (hr : 0 < r)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (hcon : ∀ y, ∀ p ∈ con y, bd p ⊆ var y) (hO : ∀ e t, (e, t) ∉ c → (e ∈ O (t + 1) ↔ e ∈ O t))
    (hh : ∀ e t, (e, t) ∉ c → h (t + 1) e = h t e) (hsat : ∀ t p, flat p (h t) → bd p ⊆ O t)
    (hret : ∀ e t, (e, t) ∈ c → h (t + 1) e = h (r * (t / r)) e → e ∈ O (t + 1)) {x : Y × ℕ}
    (hbad : IsBadCellAt bd flat var con kinds r h x) :
    ∃ ρ, IsReason bd flat var con kinds r c O h x ρ := by
  obtain ⟨y, n⟩ := x
  by_contra! hno
  have h1 : ∀ e ∈ var y, ∀ t, t / r = n → (e, t) ∈ c → e ∉ O t ∧ e ∉ O (t + 1) :=
    fun e he t ht hc ↦ by
      have := hno (.inl ())
      simp only [IsReason, not_exists, not_and, not_or] at this
      exact this e he t ht hc
  set a := r * n with ha
  set b := r * (n + 1) with hb
  have hab : a ≤ b := Nat.mul_le_mul_left _ n.le_succ
  have hs : ∀ t, t / r = n ↔ a ≤ t ∧ t < b := fun t ↦ div_eq_iff_slab hr
  -- the types are constant in the slab
  have hty : ∀ e ∈ var y, ∀ t, a ≤ t → t ≤ b → (e ∈ O t ↔ e ∈ O a) := fun e he t hat ↦ by
    induction t, hat using Nat.le_induction with
    | base => exact fun _ ↦ Iff.rfl
    | succ t hat ih =>
      intro htb
      rw [← ih (Nat.le_of_succ_le htb)]
      by_cases hc : (e, t) ∈ c
      · have h2 := h1 e he t ((hs t).2 ⟨hat, htb⟩) hc
        exact iff_of_false h2.2 h2.1
      · exact hO e t hc
  -- a bound variable is constant
  have hconst : ∀ e ∈ var y, e ∈ O a → ∀ t, a ≤ t → t ≤ b → h t e = h a e :=
    fun e he heO t hat ↦ by
      induction t, hat using Nat.le_induction with
      | base => exact fun _ ↦ rfl
      | succ t hat ih =>
        intro htb
        rw [← ih (Nat.le_of_succ_le htb)]
        refine hh e t fun hc ↦ (h1 e he t ((hs t).2 ⟨hat, htb⟩) hc).1 ?_
        exact (hty e he t hat (Nat.le_of_succ_le htb)).2 heO
  have hS : ∀ t, a ≤ t → t ≤ b → var y ∩ O t = var y ∩ O a := fun t h2 h3 ↦ by
    ext e
    rw [mem_inter, mem_inter]
    exact and_congr_right fun he ↦ hty e he t h2 h3
  -- the cell is not costly
  obtain ⟨t, ht, h2⟩ : ∃ t, t / r = n ∧
      ¬ IsCostly bd flat var con kinds y (O (t + 1)) (h (t + 1)) := by
    have := hno (.inr (.inl ()))
    simpa only [IsReason, not_forall, exists_prop] using this
  have h3 := (hs t).1 ht
  have h4 : a ≤ t + 1 := h3.1.trans t.le_succ
  simp only [IsCostly, not_or, not_not, not_exists, not_and, hS _ h4 h3.2] at h2
  obtain ⟨hk, hp⟩ := h2
  have hsatt : ∀ s, a ≤ s → s ≤ b → ∀ p ∈ con y, flat p (h s) ↔ bd p ⊆ var y ∩ O a :=
    fun s h5 h6 p hpc ↦ by
      refine ⟨fun h7 ↦ ?_, fun h7 ↦ ?_⟩
      · rw [← hS s h5 h6]
        exact subset_inter (hcon y p hpc) (hsat s p h7)
      · have h8 : bd p ⊆ O (t + 1) := by
          rw [← hS _ h4 h3.2] at h7
          exact h7.trans inter_subset_right
        refine hflat p _ _ (fun e he ↦ ?_) (hp p hpc h8)
        have h9 := mem_inter.1 (h7 he)
        rw [hconst e h9.1 h9.2 _ h4 h3.2, hconst e h9.1 h9.2 s h5 h6]
  refine hbad _ hk inter_subset_left ⟨fun s h5 h6 ↦ ⟨fun e he ↦ ?_, hsatt s h5 h6⟩,
    fun e he heO hend ↦ ?_⟩
  · exact hconst e (mem_inter.1 he).1 (mem_inter.1 he).2 s h5 h6
  -- a variable that is not bound has a cut, and a new value at the end
  have heO : ∀ s, a ≤ s → s ≤ b → e ∉ O s := fun s h5 h6 h7 ↦
    heO (mem_inter.2 ⟨he, (hty e he s h5 h6).1 h7⟩)
  obtain ⟨s, hs1, hs2⟩ : ∃ s, s / r = n ∧ (e, s) ∈ c := by
    have := hno (.inr (.inr e))
    simp only [IsReason, not_and, not_forall, exists_prop] at this
    obtain ⟨s, h5, h6⟩ := this he
    refine ⟨s, h5, by_contra fun h7 ↦ h6 h7 ?_ ?_⟩
    · exact heO s ((hs s).1 h5).1 ((hs s).1 h5).2.le
    · exact heO (s + 1) (((hs s).1 h5).1.trans s.le_succ) ((hs s).1 h5).2
  -- the last cut
  obtain ⟨k, hk1, hk2⟩ := exists_max_image ((c.filter fun z ↦ z.1 = e ∧ z.2 / r = n)) (fun z ↦ z.2)
    ⟨(e, s), mem_filter.2 ⟨hs2, rfl, hs1⟩⟩
  obtain ⟨hkc, rfl, hkn⟩ := mem_filter.1 hk1
  have h5 := (hs k.2).1 hkn
  have h6 : ∀ s, k.2 + 1 ≤ s → s ≤ b → h s k.1 = h (k.2 + 1) k.1 := fun s h7 ↦ by
    induction s, h7 using Nat.le_induction with
    | base => exact fun _ ↦ rfl
    | succ s h7 ih =>
      intro h8
      rw [← ih (Nat.le_of_succ_le h8)]
      refine hh _ _ fun h9 ↦ ?_
      have h10 := hk2 (k.1, s) (mem_filter.2 ⟨h9, rfl, (hs s).2 ⟨by omega, h8⟩⟩)
      simp only at h10
      omega
  refine heO (k.2 + 1) (h5.1.trans k.2.le_succ) h5.2 (hret k.1 k.2 hkc ?_)
  rw [hkn, ← h6 b h5.2 le_rfl]
  exact hend

end Reasons

/-! ### What the reasons cost -/

section Costs

variable [Fintype E] [DecidableEq E] {c : Finset (E × ℕ)}

/-- The variables whose run at the time `t` is in `S`. -/
def boundVars (S : Finset (Run c)) (t : ℕ) : Finset E := univ.filter fun e ↦ run c e t ∈ S

theorem mem_boundVars {S : Finset (Run c)} {t : ℕ} {e : E} :
    e ∈ boundVars S t ↔ run c e t ∈ S := by simp [boundVars]

/-- The cuts next to a run in `S`. -/
def marked (S : Finset (Run c)) : Finset (E × ℕ) :=
  c.filter fun j ↦ j.1 ∈ boundVars S j.2 ∨ j.1 ∈ boundVars S (j.2 + 1)

/-- Every run in `S` has at most two cuts next to it. -/
theorem prod_bound_sq_le {f : E → ℝ} (h0 : ∀ e, 0 ≤ f e) (h1 : ∀ e, f e ≤ 1)
    (S : Finset (Run c)) : ∏ x ∈ S, f x.val.1 ^ 2 ≤ ∏ j ∈ marked S, f j.1 := by
  have key : ∀ (J : Finset (E × ℕ)) (φ : E × ℕ → Run c), (∀ j ∈ J, φ j ∈ S) →
      (∀ j, (φ j).val.1 = j.1) → Set.InjOn φ J → ∏ x ∈ S, f x.val.1 ≤ ∏ j ∈ J, f j.1 :=
    fun J φ h2 h3 h4 ↦ by
      have h5 : ∏ j ∈ J, f j.1 = ∏ x ∈ J.image φ, f x.val.1 := by
        rw [prod_image h4]
        exact prod_congr rfl fun j _ ↦ by rw [h3]
      rw [h5]
      exact prod_le_prod_of_subset_of_le_one₀ (image_subset_iff.2 h2) (fun x _ ↦ h0 _)
        fun x _ _ ↦ h1 _
  set J₁ := c.filter fun j ↦ j.1 ∈ boundVars S j.2 with hJ₁
  set J₂ := c.filter fun j ↦ j.1 ∈ boundVars S (j.2 + 1) with hJ₂
  have h2 : marked S = J₁ ∪ J₂ := filter_or _ _ _
  have h3 := key J₁ (fun j ↦ run c j.1 j.2) (fun j hj ↦ mem_boundVars.1 (mem_filter.1 hj).2)
    (fun _ ↦ rfl) fun j hj j' hj' h ↦ by
      obtain ⟨h4, h5⟩ := run_eq_iff.1 h
      have h6 : ∀ {e : E} {s t : ℕ}, (e, s) ∈ c → s < t → first c e s ≠ first c e t :=
        fun {e s t} hs hst h7 ↦ by
          have h8 : s + 1 ≤ first c e t := by
            by_contra! h9
            have := first_eq_of_le (c := c) (e := e) (Nat.lt_succ_iff.1 h9 |>.trans s.le_succ)
              (Nat.succ_le_of_lt hst)
            rw [Nat.succ_eq_add_one, first_succ_of_mem hs] at this
            omega
          have := first_le c e s
          omega
      obtain ⟨e, s⟩ := j
      obtain ⟨e', s'⟩ := j'
      simp only at h4 h5
      subst h4
      rcases lt_trichotomy s s' with h9 | rfl | h9
      · exact absurd h5 (h6 (mem_filter.1 hj).1 h9)
      · rfl
      · exact absurd h5.symm (h6 (mem_filter.1 hj').1 h9)
  have h4 := key J₂ (fun j ↦ run c j.1 (j.2 + 1))
    (fun j hj ↦ mem_boundVars.1 (mem_filter.1 hj).2) (fun _ ↦ rfl) fun j hj j' hj' h ↦ by
      obtain ⟨h5, h6⟩ := run_eq_iff.1 h
      have h7 : (j.1, j.2) ∈ c := (mem_filter.1 hj).1
      have h8 : (j'.1, j'.2) ∈ c := (mem_filter.1 hj').1
      rw [first_succ_of_mem h7, first_succ_of_mem h8] at h6
      exact Prod.ext h5 (Nat.succ_injective h6)
  have h5 : 0 ≤ ∏ x ∈ S, f x.val.1 := prod_nonneg fun x _ ↦ h0 _
  have h6 : (∏ j ∈ J₁ ∪ J₂, f j.1) * ∏ j ∈ J₁ ∩ J₂, f j.1 = (∏ j ∈ J₁, f j.1) * ∏ j ∈ J₂, f j.1 :=
    prod_union_inter
  rw [prod_pow, sq, h2]
  calc _ ≤ (∏ j ∈ J₁, f j.1) * ∏ j ∈ J₂, f j.1 := mul_le_mul h3 h4 h5 (h5.trans h3)
    _ ≤ _ := by
      rw [← h6]
      exact mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ h0 _)
        (prod_le_one₀ (fun _ _ ↦ h0 _) fun _ _ ↦ h1 _)

variable [Fintype Y] {var : Y → Finset E} {C : Finset (Y × ℕ)} {M : E → ℕ} {r : ℕ}

theorem card_cells_le (hM : ∀ e, #(univ.filter fun y ↦ e ∈ var y) ≤ M e) (e : E) (n : ℕ)
    (B : Finset C) : #(B.filter fun x ↦ e ∈ var x.val.1 ∧ x.val.2 = n) ≤ M e := by
  refine (card_le_card_of_injOn (fun x ↦ x.val.1) (fun x hx ↦ ?_) fun x hx x' hx' h ↦ ?_).trans
    (hM e)
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
  · exact Subtype.ext (Prod.ext h ((mem_filter.1 hx).2.2.trans (mem_filter.1 hx').2.2.symm))

variable {bd : P → Finset E} {flat : P → (E → X) → Prop} {con : Y → Finset P}
  {kinds : Y → Finset E → Prop} {h : ℕ → E → X} {S : Finset (Run c)}

open scoped Classical in
/-- **The cells next to a cut of a bound run.** -/
theorem prod_marked_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hM : ∀ e, #(univ.filter fun y ↦ e ∈ var y) ≤ M e) {χ : C → Why E}
    (hχ : ∀ x, χ x = .inl () → ∃ e ∈ var x.val.1, ∃ t, t / r = x.val.2 ∧ (e, t) ∈ c ∧
      (e ∈ boundVars S t ∨ e ∈ boundVars S (t + 1))) :
    ∏ j ∈ marked S, η ^ M j.1 ≤ η ^ #(univ.filter fun x ↦ χ x = .inl ()) := by
  rw [prod_pow_eq_pow_sum]
  refine pow_le_pow_of_le_one h0 h1 ?_
  have h2 : (univ.filter fun x ↦ χ x = .inl ()) ⊆ (marked S).biUnion fun j ↦
      univ.filter fun x : C ↦ j.1 ∈ var x.val.1 ∧ x.val.2 = j.2 / r := fun x hx ↦ by
    obtain ⟨e, he, t, ht, hc, h4⟩ := hχ x (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨(e, t), mem_filter.2 ⟨hc, h4⟩, mem_filter.2 ⟨mem_univ _, he, ht.symm⟩⟩
  exact (card_le_card h2).trans (card_biUnion_le.trans
    (sum_le_sum fun j _ ↦ card_cells_le hM j.1 (j.2 / r) univ))

open scoped Classical in
/-- The slots without a cut that are given as reasons. -/
def openSlots (χ : C → Why E) (R r : ℕ) : Finset (E × ℕ) :=
  (slots E R).filter fun y ↦ ∃ x : C, χ x = .inr (.inr y.1) ∧ y.2 / r = x.val.2

open scoped Classical in
/-- **The cells with a variable without a cut.** -/
theorem prod_uncut_le {R : ℕ} (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) {D : E → ℝ}
    (hD : ∀ e, 1 ≤ D e) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hθ : ∀ e, (D e ^ r)⁻¹ ≤ θ ^ M e)
    (hM : ∀ e, #(univ.filter fun y ↦ e ∈ var y) ≤ M e) {χ : C → Why E}
    (hχ : ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1) :
    ∏ y ∈ openSlots χ R r, (D y.1)⁻¹ ≤ θ ^ #(univ.filter fun x ↦ ∃ e, χ x = .inr (.inr e)) := by
  have hD0 : ∀ e, 0 < D e := fun e ↦ one_pos.trans_le (hD e)
  set B := univ.filter fun x ↦ ∃ e, χ x = .inr (.inr e) with hB
  set Q : Finset (E × ℕ) := (openSlots χ R r).image fun y ↦ (y.1, y.2 / r) with hQ
  rw [← prod_fiberwise_of_maps_to (g := fun y ↦ (y.1, y.2 / r)) (t := Q)
    fun y hy ↦ mem_image_of_mem _ hy]
  have h2 : ∀ z ∈ Q, ∏ y ∈ openSlots χ R r with (y.1, y.2 / r) = z, (D y.1)⁻¹ ≤ θ ^ M z.1 :=
    fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      obtain ⟨-, x, hx, hyx⟩ := mem_filter.1 hy
      set T := (openSlots χ R r).filter fun y' ↦ (y'.1, y'.2 / r) = (y.1, y.2 / r) with hT
      have h3 : ∏ y' ∈ T, (D y'.1)⁻¹ = (D y.1)⁻¹ ^ #T := prod_eq_pow_card fun y' hy' ↦ by
        rw [(Prod.ext_iff.1 (mem_filter.1 hy').2).1]
      have h4 : r ≤ #T := by
        rw [← card_range r]
        refine card_le_card_of_injOn (fun j ↦ (y.1, r * x.val.2 + j)) (fun j hj ↦ ?_)
          fun j _ j' _ h ↦ Nat.add_left_cancel (Prod.ext_iff.1 h).2
        have hj := mem_range.1 hj
        have h5 := mul_add_div_slab (n := x.val.2) hr hj
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_slots.2 (mul_add_lt_slab hj (hCR _ x.property)), x,
          hx, h5⟩, Prod.ext rfl ?_⟩
        simp only
        rw [h5, hyx]
      rw [h3]
      refine le_trans ?_ (hθ y.1)
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.2 (hD0 _).le) (inv_le_one_of_one_le₀ (hD _)) h4
  refine (prod_le_prod₀ (fun z _ ↦ prod_nonneg fun y _ ↦ inv_nonneg.2 (hD0 _).le) h2).trans ?_
  rw [prod_pow_eq_pow_sum]
  refine pow_le_pow_of_le_one h0 h1 ?_
  have h5 : B ⊆ Q.biUnion fun z ↦ univ.filter fun x : C ↦ z.1 ∈ var x.val.1 ∧ x.val.2 = z.2 :=
    fun x hx ↦ by
      obtain ⟨e, he⟩ := (mem_filter.1 hx).2
      have h6 := mul_add_div_slab (n := x.val.2) hr hr
      refine mem_biUnion.2 ⟨(e, x.val.2), mem_image.2 ⟨(e, r * x.val.2 + 0), mem_filter.2
        ⟨mem_slots.2 (mul_add_lt_slab hr (hCR _ x.property)), x, he, h6⟩, Prod.ext rfl h6⟩,
          mem_filter.2 ⟨mem_univ _, hχ x e he, rfl⟩⟩
  exact (card_le_card h5).trans (card_biUnion_le.trans
    (sum_le_sum fun z _ ↦ card_cells_le hM z.1 z.2 univ))

open scoped Classical in
/-- **The cells that are costly during a whole slab.** -/
theorem card_costly_le {R : ℕ} (hr : 0 < r) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) {χ : C → Why E}
    (hχ : ∀ x, IsReason bd flat var con kinds r c (boundVars S) h x.val (χ x)) :
    r * #(univ.filter fun x ↦ χ x = .inr (.inl ())) ≤
      ∑ t ∈ range R, #(costlyCells bd flat var con kinds (boundVars S (t + 1)) (h (t + 1))) := by
  have h0 : ∀ A : Finset C, r * #A = #(A ×ˢ range r) := fun A ↦ by
    rw [card_product, card_range, mul_comm]
  rw [← card_sigma, h0]
  refine card_le_card_of_injOn (fun y ↦ ⟨r * y.1.val.2 + y.2, y.1.val.1⟩) (fun y hy ↦ ?_)
    fun y hy y' hy' h1 ↦ ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hy
    have h3 := hχ y.1
    rw [(mem_filter.1 h1).2] at h3
    have hj := mem_range.1 h2
    exact mem_sigma.2 ⟨mem_range.2 (mul_add_lt_slab hj (hCR _ y.1.property)),
      mem_filter.2 ⟨mem_univ _, h3 _ (mul_add_div_slab hr hj)⟩⟩
  · have hj := mem_range.1 (mem_product.1 hy).2
    have hj' := mem_range.1 (mem_product.1 hy').2
    have h2 : r * y.1.val.2 + y.2 = r * y'.1.val.2 + y'.2 := congrArg Sigma.fst h1
    have h3 : y.1.val.1 = y'.1.val.1 := congrArg (fun z : (_ : ℕ) × Y ↦ z.2) h1
    have h4 : y.1.val.2 = y'.1.val.2 := (mul_add_div_slab hr hj).symm.trans
      ((congrArg (· / r) h2).trans (mul_add_div_slab hr hj'))
    rw [h4] at h2
    exact Prod.ext (Subtype.ext (Prod.ext h3 h4)) (Nat.add_left_cancel h2)

end Costs

end LGT.RunConstraints

end
