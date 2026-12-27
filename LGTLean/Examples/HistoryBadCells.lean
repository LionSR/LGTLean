/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryChessboard
import LGTLean.Models.PhysicalDimension.TruncatedU1Chain
import LGTLean.Net.LinkHistorySum

/-!
# The weight of the closed histories with bad cells everywhere

The closed histories of `LGTLean/Examples/HistoryChessboard.lean` for a finite group `G`, abelian or
not, on the `L × L` torus, `L = 2 ℓ`, with `L` slabs of `r` steps.

* `LGT.HistoryCells.closedSum_eq`: the product over the cells is the weight of a history
  (`LGT.HistoryCells.circleWeight`), restricted to those with bad cells where they are prescribed.
* `LGT.HistoryCells.closedSum_true_le_mul`: **bad cells everywhere have, for `s ^ 56 = |G|`, at most
  the part**

  `(2 s⁵⁸ (1 + 11 x s⁵⁵) ^ (L r)) ^ (2 L²) · (s⁻¹ + w⁻ʳ + 4 (1 + |G| x)⁻ʳ + 4 s⁻¹⁴) ^ (L³ / 2)`

  of the total weight, for every number `r` of steps. With `|G| x = a δ`, `w ^ 4 = e ^ (b δ)` and
  `r δ` of the order `log |G|` this is a power of `|G|` to `-L³`, uniformly in `δ`, for large `L`.
* `LGT.HistoryCells.closedSum_le_pow_mul`: if this part is at most `v ^ L³`, then the histories
  with bad cells in any set `A` have at most the part `v ^ #A`, by the chessboard estimate.

*Proof.* The even plaquettes have no link in common, and there are `L² / 2` of them. A closed
history is a path that returns, so `LGT.LinkHistory.sum_bad_le` bounds the weight from above. The
total weight is at least that of the trivial history, and at least that without the factors of the
plaquettes, which is a product over the links of traces.
-/

open Finset Function

noncomputable section

namespace LGT.HistoryCells

open GroupElement

/-! ### Products over links and times -/

/-- Every link is in two plaquettes. -/
theorem prod_prod_sideSet {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : (ZMod L × ZMod L) × Bool → ℝ) : ∏ v, ∏ e ∈ sideSet v, f e = ∏ e, f e ^ 2 := by
  have : Fact (1 < L) := ⟨hL⟩
  have h0 : ∀ v : ZMod L × ZMod L, ∏ e ∈ sideSet v, f e = f (v, false) *
      (f ((v.1 + 1, v.2), true) * (f ((v.1, v.2 + 1), false) * f (v, true))) := fun v ↦ by
    have h1 : (v.1 + 1, v.2) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.fst h))
    have h2 : (v.1, v.2 + 1) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.snd h))
    rw [sideSet, prod_insert, prod_insert, prod_insert, prod_singleton]
    · simp
    · simp [h1]
    · simp [h2.symm]
  have h1 : ∏ v : ZMod L × ZMod L, f ((v.1 + 1, v.2), true) = ∏ v, f (v, true) :=
    Equiv.prod_comp ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl (ZMod L)))
      fun v ↦ f (v, true)
  have h2 : ∏ v : ZMod L × ZMod L, f ((v.1, v.2 + 1), false) = ∏ v, f (v, false) :=
    Equiv.prod_comp ((Equiv.refl (ZMod L)).prodCongr (Equiv.addRight (1 : ZMod L)))
      fun v ↦ f (v, false)
  have h3 : ∏ e, f e ^ 2 = (∏ v, f (v, true) ^ 2) * ∏ v, f (v, false) ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, prod_mul_distrib]
  simp only [h0, prod_mul_distrib, h1, h2, h3, prod_pow]
  ring

section Times

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The times as slabs and steps. -/
theorem prod_slab (F : ZMod (2 * ℓ * r) → ℝ) :
    ∏ n : ZMod (2 * ℓ), ∏ j ∈ range r, F (slabStart ℓ r n + (j : ℕ)) = ∏ t, F t := by
  have hr : 0 < r := NeZero.pos r
  set ψ : ZMod (2 * ℓ) × Fin r → ZMod (2 * ℓ * r) := fun q ↦ slabStart ℓ r q.1 + (q.2 : ℕ) with hψ
  have hsurj : Surjective ψ := fun t ↦ by
    refine ⟨((t.val / r : ℕ), ⟨t.val % r, Nat.mod_lt _ hr⟩), ?_⟩
    simp only [hψ]
    have h1 := congrArg (Nat.cast : ℕ → ZMod (2 * ℓ * r)) (Nat.div_add_mod' t.val r)
    rw [ZMod.natCast_zmod_val] at h1
    rw [slabStart_natCast, ← Nat.cast_mul, ← Nat.cast_add]
    exact h1
  have hbij : Bijective ψ := (Fintype.bijective_iff_surjective_and_card ψ).2 ⟨hsurj, by
    simp [ZMod.card]⟩
  rw [← hbij.prod_comp F, Fintype.prod_prod_type]
  exact prod_congr rfl fun n _ ↦ prod_range _

theorem prod_range_eq (R : ℕ) [NeZero R] (F : ZMod R → ℝ) :
    ∏ t ∈ range R, F ((t : ℕ) : ZMod R) = ∏ t, F t :=
  prod_bij' (fun t _ ↦ ((t : ℕ) : ZMod R)) (fun t _ ↦ t.val) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ mem_range.2 (ZMod.val_lt _)) (fun _ ht ↦ ZMod.val_cast_of_lt (mem_range.1 ht))
      (fun _ _ ↦ ZMod.natCast_zmod_val _) fun _ _ ↦ rfl

end Times

/-! ### The weight of a history -/

section Weight

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The configuration at a time. -/
def conf (g : Site ℓ r → G) (t : ZMod (2 * ℓ * r)) (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) : G :=
  g (e, t)

open scoped Classical in
/-- **The weight of a closed history.** -/
def circleWeight (x w : ℝ) (g : Site ℓ r → G) : ℝ :=
  ∏ t, ((∏ e, (x + if conf g (t + 1) e = conf g t e then 1 else 0)) *
    w ^ (4 * #(univ.filter fun p ↦ Flat p (conf g t))))

theorem circleWeight_nonneg {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (g : Site ℓ r → G) :
    0 ≤ circleWeight x w g :=
  prod_nonneg fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ by split_ifs <;> positivity)
    (by positivity)

/-- The factors of the steps, over all plaquettes. -/
theorem prod_stepFactor {x : ℝ} (hx : 0 ≤ x) (w : ℝ) (g : Site ℓ r → G) :
    ∏ t, ∏ p, stepFactor x w p (conf g t) (conf g (t + 1)) = circleWeight x w g := by
  classical
  have hL : 2 ≤ 2 * ℓ := by have := NeZero.pos ℓ; omega
  have h1 : ∀ t, ∏ p, (if Flat p (conf g t) then w ^ 2 else 1) =
      w ^ (2 * #(univ.filter fun p ↦ Flat p (conf g t))) := fun t ↦ by
    rw [prod_ite, prod_const_one, mul_one, prod_const, ← pow_mul]
  have h2 : ∀ t, ∏ p, ∏ e ∈ sideSet p, √(x + if conf g (t + 1) e = conf g t e then 1 else 0) =
      ∏ e, (x + if conf g (t + 1) e = conf g t e then 1 else 0) := fun t ↦ by
    rw [prod_prod_sideSet hL fun e ↦ √(x + if conf g (t + 1) e = conf g t e then 1 else 0)]
    refine prod_congr rfl fun e _ ↦ Real.sq_sqrt ?_
    split_ifs <;> positivity
  have h3 : ∏ t, w ^ (2 * #(univ.filter fun p ↦ Flat p (conf g (t + 1)))) =
      ∏ t, w ^ (2 * #(univ.filter fun p ↦ Flat p (conf g t))) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * ℓ * r))) fun t ↦
      w ^ (2 * #(univ.filter fun p ↦ Flat p (conf g t)))
  have h4 : ∀ t, ∏ p, stepFactor x w p (conf g t) (conf g (t + 1)) =
      (∏ e, (x + if conf g (t + 1) e = conf g t e then 1 else 0)) *
        (w ^ (2 * #(univ.filter fun p ↦ Flat p (conf g t))) *
          w ^ (2 * #(univ.filter fun p ↦ Flat p (conf g (t + 1))))) := fun t ↦ by
    unfold stepFactor
    rw [prod_mul_distrib, prod_mul_distrib, h1, h1, ← h2]
    refine congrArg₂ (· * ·) (prod_congr rfl fun p _ ↦ prod_congr rfl fun e _ ↦
      congrArg (fun z ↦ √(x + z)) ?_) rfl
    split_ifs <;> rfl
  rw [prod_congr rfl fun t _ ↦ h4 t, circleWeight, prod_mul_distrib, prod_mul_distrib,
    prod_mul_distrib, h3]
  congr 1
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun t _ ↦ by rw [← pow_add]; ring_nf

/-- A product over the cells. -/
theorem prod_cells (F : ZMod (2 * ℓ) × ZMod (2 * ℓ) → ZMod (2 * ℓ) → ℝ) :
    ∏ b : Fin 3 → ZMod (2 * ℓ), F (b 0, b 1) (b 2) = ∏ n, ∏ p, F p n := by
  let ψ : (Fin 3 → ZMod (2 * ℓ)) ≃ (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ZMod (2 * ℓ) :=
    { toFun b := ((b 0, b 1), b 2)
      invFun q := ![q.1.1, q.1.2, q.2]
      left_inv b := by funext i; fin_cases i <;> rfl
      right_inv q := rfl }
  rw [← Fintype.prod_prod_type_right fun q : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ZMod (2 * ℓ) ↦
    F q.1 q.2]
  exact Fintype.prod_equiv ψ _ _ fun b ↦ rfl

open scoped Classical in
/-- **The product over the cells is the weight of the history.** -/
theorem prod_boxFactor {x : ℝ} (hx : 0 ≤ x) (w : ℝ) (f : (Fin 3 → ZMod (2 * ℓ)) → Bool)
    (g : Site ℓ r → G) : ∏ b, boxFactor x w b (f b) g =
      if ∀ b, f b = true → IsBad (b 0, b 1) (slice g (b 2) 0) (slice g (b 2) r) then
        circleWeight x w g else 0 := by
  unfold boxFactor cellFactor
  rw [prod_mul_distrib, prod_boole, prod_cells fun p n ↦
    ∏ j ∈ range r, stepFactor x w p (slice g n j) (slice g n (j + 1))]
  have h1 : ∏ n, ∏ p, ∏ j ∈ range r, stepFactor x w p (slice g n j) (slice g n (j + 1)) =
      circleWeight x w g := by
    rw [← prod_stepFactor hx, ← prod_slab]
    refine prod_congr rfl fun n _ ↦ ?_
    rw [prod_comm]
    refine prod_congr rfl fun j _ ↦ prod_congr rfl fun p _ ↦ ?_
    have h2 : slice g n (j + 1) = conf g (slabStart ℓ r n + (j : ℕ) + 1) := funext fun e ↦ by
      simp only [slice, conf]
      push_cast
      rw [add_assoc]
    rw [h2]
    rfl
  rw [h1]
  simp only [mem_univ, true_imp_iff]
  split_ifs <;> simp

open scoped Classical in
/-- The sum over the closed histories with bad cells. -/
theorem closedSum_eq {x : ℝ} (hx : 0 ≤ x) (w : ℝ) (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    closedSum G r x w f = ∑ g : Site ℓ r → G,
      if ∀ b, f b = true → IsBad (b 0, b 1) (slice g (b 2) 0) (slice g (b 2) r) then
        circleWeight x w g else 0 :=
  sum_congr rfl fun g _ ↦ prod_boxFactor hx w f g

end Weight

/-! ### The bound for bad cells everywhere -/

section Bound

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

theorem dvd_two (ℓ : ℕ) : 2 ∣ 2 * ℓ := dvd_mul_right 2 ℓ

/-- The parity of a plaquette. -/
def parity (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) : ZMod 2 :=
  ZMod.castHom (dvd_two ℓ) (ZMod 2) (p.1 + p.2)

theorem parity_ne (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) :
    parity (p.1 + 1, p.2) = parity p + 1 ∧ parity (p.1, p.2 + 1) = parity p + 1 := by
  simp only [parity, map_add, map_one]
  constructor <;> ring

/-- The even plaquettes. -/
def evenPlaqs (ℓ : ℕ) [NeZero ℓ] : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)) :=
  univ.filter fun p ↦ parity p = 0

theorem two_mul_card_evenPlaqs : 2 * #(evenPlaqs ℓ) = (2 * ℓ) ^ 2 := by
  have h1 : #(evenPlaqs ℓ) =
      #(univ.filter fun p : ZMod (2 * ℓ) × ZMod (2 * ℓ) ↦ ¬ parity p = 0) := by
    refine card_bij' (fun p _ ↦ (p.1 + 1, p.2)) (fun p _ ↦ (p.1 - 1, p.2)) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_) (fun p _ ↦ by simp) fun p _ ↦ by simp
    · rw [mem_filter, (parity_ne p).1, (mem_filter.1 hp).2]
      exact ⟨mem_univ _, by decide⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 := (parity_ne (p.1 - 1, p.2)).1
      simp only [sub_add_cancel, Prod.mk.eta] at h2
      have h3 := (mem_filter.1 hp).2
      rw [h2] at h3
      generalize parity (p.1 - 1, p.2) = z at h3 ⊢
      revert h3
      revert z
      decide
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))))
    fun p ↦ parity p = 0
  rw [card_univ, Fintype.card_prod, ZMod.card, ← h1] at h2
  change #(evenPlaqs ℓ) + #(evenPlaqs ℓ) = _ at h2
  rw [sq, ← h2]
  ring

/-- Two even plaquettes have no link in common. -/
theorem eq_of_mem_sideSet {p p' : ZMod (2 * ℓ) × ZMod (2 * ℓ)} (hp : p ∈ evenPlaqs ℓ)
    (hp' : p' ∈ evenPlaqs ℓ) {e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool} (he : e ∈ sideSet p)
    (he' : e ∈ sideSet p') : p = p' := by
  have h1 := (mem_filter.1 hp).2
  have h2 := (mem_filter.1 hp').2
  have h01 : (0 : ZMod 2) + 1 ≠ 0 := by decide
  have h3 := parity_ne p
  have h4 := parity_ne p'
  rw [h1] at h3
  rw [h2] at h4
  rw [mem_sideSet] at he he'
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq, and_true, and_false, or_false, false_or, Bool.false_eq_true,
      reduceCtorEq] at he'
  · rcases he' with h | h
    · exact h
    · rw [h] at h1
      exact absurd (h4.2.symm.trans h1) h01
  · rcases he' with h | h
    · exact Prod.ext (add_right_cancel h.1) h.2
    · rw [← h] at h2
      exact absurd (h3.1.symm.trans h2) h01
  · rcases he' with h | h
    · rw [← h] at h2
      exact absurd (h3.2.symm.trans h2) h01
    · exact Prod.ext h.1 (add_right_cancel h.2)
  · rcases he' with h | h
    · rw [h] at h1
      exact absurd (h4.1.symm.trans h1) h01
    · exact h

theorem two_le : 2 ≤ 2 * ℓ := by
  have := NeZero.pos ℓ
  omega

theorem card_sideSet_eq (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) : #(sideSet p) = 4 := by
  exact_mod_cast card_sideSet two_le p

open scoped Classical in
/-- The plaquettes at a link. -/
theorem plaqs_at_subset (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) :
    (univ.filter fun p ↦ e ∈ sideSet p) ⊆
      {e.1, if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)} := fun p hp ↦ by
  rw [mem_insert, mem_singleton]
  rcases mem_sideSet.1 (mem_filter.1 hp).2 with rfl | rfl | rfl | rfl <;> simp

theorem card_plaqs_at_le (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) :
    #(univ.filter fun p ↦ e ∈ sideSet p) ≤ 2 := by
  classical
  refine le_trans (le_of_eq ?_) ((card_le_card (plaqs_at_subset e)).trans card_le_two)
  congr

theorem card_nearLinks_le (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) :
    #(LinkHistory.nearLinks sideSet e) ≤ 7 := by
  classical
  set q : ZMod (2 * ℓ) × ZMod (2 * ℓ) := if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)
    with hq
  have h1 : LinkHistory.nearLinks sideSet e ⊆ sideSet e.1 ∪ sideSet q := fun f hf ↦ by
    obtain ⟨p, hp, hfp⟩ := (mem_filter.1 hf).2
    have h2 := plaqs_at_subset e (mem_filter.2 ⟨mem_univ p, hp⟩)
    rw [mem_insert, mem_singleton] at h2
    rcases h2 with rfl | h2
    · exact mem_union_left _ hfp
    · exact mem_union_right _ (by rw [hq, ← h2]; exact hfp)
  have h2 : e ∈ sideSet e.1 ∩ sideSet q := by
    obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> simp [hq, mem_sideSet]
  have h3 := card_union_add_card_inter (sideSet e.1) (sideSet q)
  have h4 : 0 < #(sideSet e.1 ∩ sideSet q) := card_pos.2 ⟨e, h2⟩
  have h5 := card_le_card h1
  rw [card_sideSet_eq, card_sideSet_eq] at h3
  omega

theorem flat_congr (p : ZMod (2 * ℓ) × ZMod (2 * ℓ))
    (h h' : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G) (H : ∀ e ∈ sideSet p, h e = h' e)
    (hf : Flat p h) : Flat p h' := by
  rw [flat_iff] at hf ⊢
  rwa [← H _ (mem_sideSet.2 (.inl rfl)), ← H _ (mem_sideSet.2 (.inr (.inl rfl))),
    ← H _ (mem_sideSet.2 (.inr (.inr (.inl rfl)))), ← H _ (mem_sideSet.2 (.inr (.inr (.inr rfl))))]

/-- **The weight of the histories with bad cells everywhere.** -/
theorem closedSum_true_le {x w s Λ : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) (hs : 1 ≤ s) (hΛ : 1 ≤ Λ)
    (hD : 1 + x * (Fintype.card G + 3 * s ^ 42) +
      x * (Fintype.card G + 3 * s ^ 42) * s⁻¹ * w ^ 2 ≤ Λ)
    (hO : w ^ 2 + x * (Fintype.card G + 3 * s ^ 42) * s⁻¹ * w ^ 2 +
      x * (Fintype.card G + 3 * s ^ 42) * s⁻¹ ≤ Λ) :
    closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      (Fintype.card G * s ^ 2 * (2 * Λ ^ (2 * ℓ * r))) ^ (2 * (2 * ℓ) ^ 2) *
        (s⁻¹ + (w ^ r)⁻¹ + 4 * (Λ ^ r)⁻¹ + 4 * (s ^ 14)⁻¹) ^ (#(evenPlaqs ℓ) * (2 * ℓ)) := by
  classical
  have hr : 0 < r := NeZero.pos r
  set R := 2 * ℓ * r with hR
  let E := (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool
  have hcardE : Fintype.card ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) = 2 * (2 * ℓ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    ring
  set C : Finset ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ℕ) := evenPlaqs ℓ ×ˢ range (2 * ℓ) with hC
  have hCR : ∀ y ∈ C, r * (y.2 + 1) ≤ R := fun y hy ↦ by
    rw [hR, mul_comm]
    exact Nat.mul_le_mul_right r (mem_range.1 (mem_product.1 hy).2)
  have key := LinkHistory.sum_bad_le (X := G) sideSet (Flat (G := G) (L := 2 * ℓ)) (C := C)
    (r := r) (R := R) hs hw hx hΛ hD hO hr flat_congr
    (fun p e he g a a' h h' ↦ holonomy_update_unique two_le p he g a a' h h')
    card_sideSet_eq (fun e ↦ by convert card_plaqs_at_le e) card_nearLinks_le hCR
    fun y hy y' hy' h2 e he he' ↦ Prod.ext (eq_of_mem_sideSet (mem_product.1 hy).1
      (mem_product.1 hy').1 he he') h2
  rw [hcardE] at key
  have hCc : #C = #(evenPlaqs ℓ) * (2 * ℓ) := by rw [hC, card_product, card_range]
  rw [hCc] at key
  refine le_trans ?_ key
  rw [closedSum_eq hx]
  -- a closed history as a path
  set Φ : (Site ℓ r → G) → Fin (R + 1) → E → G := fun g i e ↦ g (e, ((i : ℕ) : ZMod R)) with hΦ
  have hΦs : ∀ g t, t ≤ R → stopped (Φ g) t = conf g (t : ZMod R) := fun g t ht ↦ by
    rw [stopped_of_le _ ht]
    rfl
  have hinj : Injective Φ := fun g g' h ↦ by
    funext ⟨e, t⟩
    have h1 := congrFun (congrFun h ⟨t.val, (ZMod.val_lt t).trans (Nat.lt_succ_self R)⟩) e
    simp only [hΦ, ZMod.natCast_zmod_val] at h1
    exact h1
  have hweight : ∀ g : Site ℓ r → G, ∏ t ∈ range R,
      ((∏ e, (x + if stopped (Φ g) (t + 1) e = stopped (Φ g) t e then 1 else 0)) *
        w ^ (4 * #(univ.filter fun p ↦ Flat p (stopped (Φ g) (t + 1))))) = circleWeight x w g :=
    fun g ↦ by
      have h1 : ∏ t ∈ range R,
          ((∏ e, (x + if stopped (Φ g) (t + 1) e = stopped (Φ g) t e then 1 else 0)) *
            w ^ (4 * #(univ.filter fun p ↦ Flat p (stopped (Φ g) (t + 1))))) =
          ∏ t ∈ range R, (fun t : ZMod R ↦
            (∏ e, (x + if conf g (t + 1) e = conf g t e then 1 else 0)) *
              w ^ (4 * #(univ.filter fun p ↦ Flat p (conf g (t + 1))))) (t : ZMod R) :=
        prod_congr rfl fun t ht ↦ by
          have h2 := mem_range.1 ht
          have h3 : stopped (Φ g) (t + 1) = conf g ((t : ZMod R) + 1) := by
            rw [hΦs g _ h2, Nat.cast_succ]
          rw [hΦs g t h2.le, h3]
      refine h1.trans ((prod_range_eq R fun t : ZMod R ↦
        (∏ e, (x + if conf g (t + 1) e = conf g t e then 1 else 0)) *
          w ^ (4 * #(univ.filter fun p ↦ Flat p (conf g (t + 1))))).trans ?_)
      rw [circleWeight, prod_mul_distrib, prod_mul_distrib]
      congr 1
      exact Equiv.prod_comp (Equiv.addRight (1 : ZMod R)) fun t ↦
        w ^ (4 * #(univ.filter fun p ↦ Flat p (conf g t)))
  set K : (Fin (R + 1) → E → G) → ℝ := fun γ ↦
    if ∀ y ∈ C, LinkHistory.IsBadAt sideSet Flat r (stopped γ) y then
      ∏ t ∈ range R, ((∏ e, (x + if stopped γ (t + 1) e = stopped γ t e then 1 else 0)) *
        w ^ (4 * #(univ.filter fun p ↦ Flat p (stopped γ (t + 1))))) else 0 with hK
  have hK0 : ∀ γ, 0 ≤ K γ := fun γ ↦ by
    simp only [hK]
    split_ifs
    · refine prod_nonneg fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ ?_) (by positivity)
      split_ifs <;> positivity
    · exact le_rfl
  calc _ ≤ ∑ g : Site ℓ r → G, K (Φ g) := sum_le_sum fun g _ ↦ by
        split_ifs with h
        · refine le_of_eq ?_
          simp only [hK]
          rw [ite_eq_left, hweight]
          intro y hy
          have hn := mem_range.1 (mem_product.1 hy).2
          have h1 := h ![y.1.1, y.1.2, (y.2 : ZMod (2 * ℓ))] rfl
          have h2 : slice g ((y.2 : ℕ) : ZMod (2 * ℓ)) 0 = stopped (Φ g) (r * y.2) := by
            rw [hΦs g _ ((Nat.mul_le_mul_left r y.2.le_succ).trans (hCR y hy))]
            funext e
            simp only [slice, conf, slabStart_natCast]
            push_cast
            exact congrArg (fun z ↦ g (e, z)) (by ring)
          have h3 : slice g ((y.2 : ℕ) : ZMod (2 * ℓ)) r = stopped (Φ g) (r * (y.2 + 1)) := by
            rw [hΦs g _ (hCR y hy)]
            funext e
            simp only [slice, conf, slabStart_natCast]
            push_cast
            exact congrArg (fun z ↦ g (e, z)) (by ring)
          change IsBad y.1 (slice g ((y.2 : ℕ) : ZMod (2 * ℓ)) 0)
            (slice g ((y.2 : ℕ) : ZMod (2 * ℓ)) r) at h1
          rw [h2, h3] at h1
          exact h1
        · exact hK0 _
    _ = ∑ γ ∈ univ.image Φ, K γ := (sum_image fun g _ g' _ h ↦ hinj h).symm
    _ ≤ ∑ γ, K γ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun γ _ _ ↦ hK0 γ
    _ ≤ _ := by
        refine le_of_eq (sum_congr rfl fun γ _ ↦ ?_)
        simp only [hK]

end Bound

/-! ### The weight of all histories -/

section Total

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The closed histories of one link. -/
theorem le_sum_link (R : ℕ) [NeZero R] (x : ℝ) : (1 + Fintype.card G * x) ^ R ≤
    ∑ h : ZMod R → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set A : Matrix G G ℝ := Matrix.of fun a b ↦ x + if b = a then 1 else 0 with hA
  have hpow : ∀ k a b, (A ^ k) a b = (if b = a then 1 else 0) + ((1 + q * x) ^ k - 1) / q :=
    fun k ↦ by
      induction k with
      | zero => intro a b; simp [Matrix.one_apply, eq_comm]
      | succ k ih =>
        intro a b
        have hA' : ∀ c, A c b = x + if b = c then 1 else 0 := fun _ ↦ rfl
        rw [pow_succ, Matrix.mul_apply]
        simp only [ih, hA', add_mul, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite,
          mul_one, mul_zero, sum_ite_eq', sum_ite_eq, sum_const, card_univ, nsmul_eq_mul, mem_univ,
          ite_true, ← hq]
        split_ifs <;> field_simp <;> ring
  have h1 : ∑ h : ZMod (n + 1) → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) =
      (A ^ (n + 1)).trace := sum_prod_cyclic_eq_trace_pow A n
  rw [h1, Matrix.trace]
  simp only [Matrix.diag_apply, hpow, ite_true, sum_const, card_univ, nsmul_eq_mul, ← hq]
  have h2 : (1 : ℝ) ≤ q := by
    rw [hq]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fintype.card_ne_zero (α := G))
  have h3 : q * (1 + ((1 + q * x) ^ (n + 1) - 1) / q) = q + ((1 + q * x) ^ (n + 1) - 1) := by
    field_simp
  rw [h3]
  linarith

/-- **The weight of all histories from below.** -/
theorem le_closedSum_false {x w : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) :
    max (w ^ 2) (1 + Fintype.card G * x) ^ (2 * ℓ * r * (2 * (2 * ℓ) ^ 2)) ≤
      closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) := by
  classical
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hcardP : Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) = (2 * ℓ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hcardE : Fintype.card ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) = 2 * (2 * ℓ) ^ 2 := by
    rw [Fintype.card_prod, hcardP, Fintype.card_bool]
    ring
  have h0 : closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) =
      ∑ g : Site ℓ r → G, circleWeight x w g := by
    rw [closedSum_eq hx]
    simp
  rw [h0]
  rcases max_choice (w ^ 2) (1 + Fintype.card G * x) with h | h <;> rw [h]
  · -- all links trivial
    refine le_trans ?_ (single_le_sum (fun g _ ↦ circleWeight_nonneg hx hw0 g)
      (mem_univ (1 : Site ℓ r → G)))
    have h1 : ∀ t p, Flat p (conf (1 : Site ℓ r → G) t) := fun t p ↦ by
      rw [flat_iff]
      simp [conf]
    simp only [circleWeight, h1, filter_true, card_univ, hcardP]
    rw [prod_mul_distrib, prod_const, card_univ, ZMod.card, ← pow_mul, ← pow_mul]
    refine le_trans (le_of_eq (by ring_nf)) (le_mul_of_one_le_left (by positivity)
      (one_le_prod₀ fun t _ ↦ one_le_prod₀ fun e _ ↦ ?_))
    simp [conf, hx]
  · -- without the plaquettes
    have h1 : ∀ g : Site ℓ r → G, ∏ e, ∏ t, (x + if g (e, t + 1) = g (e, t) then 1 else 0) ≤
        circleWeight x w g := fun g ↦ by
      rw [prod_comm, circleWeight]
      refine prod_le_prod₀ (fun t _ ↦ prod_nonneg fun e _ ↦ by split_ifs <;> positivity)
        fun t _ ↦ le_mul_of_one_le_right (prod_nonneg fun e _ ↦ by split_ifs <;> positivity)
          (one_le_pow₀ hw)
    refine le_trans ?_ (sum_le_sum fun g _ ↦ h1 g)
    have h2 : ∑ g : Site ℓ r → G, ∏ e, ∏ t, (x + if g (e, t + 1) = g (e, t) then 1 else 0) =
        ∑ γ : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → ZMod (2 * ℓ * r) → G,
          ∏ e, ∏ t, (x + if γ e (t + 1) = γ e t then 1 else 0) :=
      Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun g ↦ rfl
    have h3 := (prod_univ_sum (fun _ : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool ↦
      (univ : Finset (ZMod (2 * ℓ * r) → G))) fun _ γ ↦
        ∏ t, (x + if γ (t + 1) = γ t then 1 else 0)).symm
    rw [Fintype.piFinset_univ] at h3
    rw [h2, h3, prod_const, card_univ, hcardE, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_sum_link _ x) _

/-- **Bad cells everywhere are improbable**: the ratio of the weights, for `s ^ 56 = |G|`. -/
theorem closedSum_true_le_mul {x w s : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (hq : s ^ 56 = Fintype.card G) :
    closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) *
        ((2 * s ^ 58 * (1 + 11 * x * s ^ 55) ^ (2 * ℓ * r)) ^ (2 * (2 * ℓ) ^ 2) *
          (s⁻¹ + (w ^ r)⁻¹ + 4 * ((1 + Fintype.card G * x) ^ r)⁻¹ + 4 * (s ^ 14)⁻¹) ^
            (#(evenPlaqs ℓ) * (2 * ℓ))) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hw0 : 0 < w := one_pos.trans_le hw
  set q : ℝ := (Fintype.card G : ℝ) with hqd
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set μ := max (w ^ 2) (1 + q * x) with hμ
  have h1 : w ^ 2 ≤ μ := le_max_left _ _
  have h2 : 1 + q * x ≤ μ := le_max_right _ _
  have h3 : 1 ≤ μ := (one_le_pow₀ hw).trans h1
  set ξ := 11 * x * s ^ 55 with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  set y := x * s ^ 55 with hy
  have hy0 : 0 ≤ y := by positivity
  have h4 : s ^ 42 ≤ s ^ 55 := pow_le_pow_right₀ hs (by norm_num)
  have h4' : x * s ^ 42 ≤ y := mul_le_mul_of_nonneg_left h4 hx
  have h5 : x * (q + 3 * s ^ 42) * s⁻¹ ≤ 4 * y := by
    have h6 : s ^ 42 ≤ s ^ 56 := pow_le_pow_right₀ hs (by norm_num)
    rw [← hq, hy, mul_inv_le_iff₀ hs0]
    calc x * (s ^ 56 + 3 * s ^ 42) ≤ x * (s ^ 56 + 3 * s ^ 56) := by gcongr
      _ = _ := by ring
  have h5' : 0 ≤ x * (q + 3 * s ^ 42) * s⁻¹ := by positivity
  have hΛ1 : 1 ≤ μ * (1 + ξ) := one_le_mul_of_one_le_of_one_le h3 (by linarith)
  have hyμ : y ≤ y * μ := le_mul_of_one_le_right hy0 h3
  have hD : 1 + x * (q + 3 * s ^ 42) + x * (q + 3 * s ^ 42) * s⁻¹ * w ^ 2 ≤ μ * (1 + ξ) := by
    have h6 : x * (q + 3 * s ^ 42) * s⁻¹ * w ^ 2 ≤ 4 * y * μ :=
      mul_le_mul h5 h1 (by positivity) (by positivity)
    have h7 : μ * (1 + ξ) = μ + 11 * (y * μ) := by rw [hξ, hy]; ring
    rw [h7]
    have h8 : x * (q + 3 * s ^ 42) = q * x + 3 * (x * s ^ 42) := by ring
    nlinarith
  have hO : w ^ 2 + x * (q + 3 * s ^ 42) * s⁻¹ * w ^ 2 + x * (q + 3 * s ^ 42) * s⁻¹ ≤
      μ * (1 + ξ) := by
    have h6 : x * (q + 3 * s ^ 42) * s⁻¹ * w ^ 2 ≤ 4 * y * μ :=
      mul_le_mul h5 h1 (by positivity) (by positivity)
    have h7 : μ * (1 + ξ) = μ + 11 * (y * μ) := by rw [hξ, hy]; ring
    rw [h7]
    nlinarith
  refine (closedSum_true_le hx hw hs hΛ1 hD hO).trans ?_
  have h6 := le_closedSum_false (G := G) (ℓ := ℓ) (r := r) hx hw
  have h7 : ((μ * (1 + ξ)) ^ r)⁻¹ ≤ ((1 + q * x) ^ r)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
    exact h2.trans (le_mul_of_one_le_right (zero_le_one.trans h3) (by linarith))
  have hμ0 : 0 < μ := one_pos.trans_le h3
  calc _ ≤ (q * s ^ 2 * (2 * (μ * (1 + ξ)) ^ (2 * ℓ * r))) ^ (2 * (2 * ℓ) ^ 2) *
        (s⁻¹ + (w ^ r)⁻¹ + 4 * ((1 + q * x) ^ r)⁻¹ + 4 * (s ^ 14)⁻¹) ^
          (#(evenPlaqs ℓ) * (2 * ℓ)) := by gcongr
    _ = μ ^ (2 * ℓ * r * (2 * (2 * ℓ) ^ 2)) *
        ((2 * s ^ 58 * (1 + ξ) ^ (2 * ℓ * r)) ^ (2 * (2 * ℓ) ^ 2) *
          (s⁻¹ + (w ^ r)⁻¹ + 4 * ((1 + q * x) ^ r)⁻¹ + 4 * (s ^ 14)⁻¹) ^
            (#(evenPlaqs ℓ) * (2 * ℓ))) := by
        have e : q * s ^ 2 * (2 * (μ * (1 + ξ)) ^ (2 * ℓ * r)) =
            μ ^ (2 * ℓ * r) * (2 * s ^ 58 * (1 + ξ) ^ (2 * ℓ * r)) := by
          rw [mul_pow μ, ← hq]
          ring
        rw [e, mul_pow (μ ^ (2 * ℓ * r)), ← pow_mul μ, mul_assoc]
    _ ≤ _ := by gcongr

/-- **Many bad cells are improbable.** Let bad cells everywhere have at most the part `v ^ L³` of
the total weight. Then the histories with bad cells in a set `A` have at most the part `v ^ #A`. -/
theorem closedSum_le_pow_mul {x w v : ℝ} (hv : 0 ≤ v)
    (h : closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) *
        v ^ Fintype.card (Fin 3 → ZMod (2 * ℓ))) (A : Finset (Fin 3 → ZMod (2 * ℓ))) :
    closedSum G r x w (fun b ↦ decide (b ∈ A)) ≤
      closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) * v ^ #A := by
  set z := closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) with hz
  set n := Fintype.card (Fin 3 → ZMod (2 * ℓ)) with hn
  have hz0 : 0 ≤ z := closedSum_nonneg _ _ _
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  refine le_of_pow_le_pow_left₀ hn0 (by positivity) ((closedSum_pow_le x w A).trans ?_)
  calc _ ≤ (z * v ^ n) ^ #A * z ^ #Aᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (closedSum_nonneg _ _ _) h _) (by positivity)
    _ = z ^ (#A + #Aᶜ) * (v ^ #A) ^ n := by
        rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, mul_comm n]
        ring
    _ = _ := by rw [card_add_card_compl, mul_pow]

end Total

end LGT.HistoryCells

end
