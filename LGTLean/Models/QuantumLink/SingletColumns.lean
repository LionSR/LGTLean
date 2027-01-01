/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.ShortSinglets

/-!
# Products of singlets on a ring of columns with two spins

A ring of `M` columns, `M` even, with two spins 1/2 in each column. This is the space of the active
plaquettes of the quantum link model on the `M × 4` torus, see `SingletRank.lean`. There are two
kinds of products of singlets:

* `vertical d e`: the columns are joined in pairs, `x` with `x + 1` for the `x` of the parity `d`,
  by two singlets in one of two ways `e x`;
* `wrapping i j`: every column has one singlet with each of its two neighbours.

Results:

* `finrank_inf`: for `4 ≤ M` the spans of the vertical coverings for `d = 0` and `d = 1` have
  exactly a line in common, spanned by the product of the singlets inside the columns
  (`columnSinglets_mem`);
* `finrank_coveringSpan`: for `6 ≤ M` all these products span a space of dimension
  `3 + 2 ^ (M / 2 + 1)`.

**Proof.** The products for one `d` are linearly independent, since each has a configuration on
which the others vanish (`test`). The exchange of the spins of a column changes one entry of `e`. On
a common vector of both divisions all exchanges act in the same way, so its coefficients depend only
on the parity of `e`, and one more configuration leaves one free number (`eq_zero_of_mem`). Each
of the four wrapping coverings has a configuration on which all other coverings vanish
(`wrappingTest`): opposite spins only in the columns `0` and `3`, which are not neighbours for
`M ≥ 6`.
-/

open Finset Module

noncomputable section

namespace LGT.QuantumLink.Columns

variable {M : ℕ} [NeZero M] [hM : Fact (2 ∣ M)]

/-- The left columns of the strips of width two, for one of the two divisions into strips. -/
abbrev Left (M : ℕ) (d : ZMod 2) : Type := {x : ZMod M // (ZMod.cast x : ZMod 2) = d}

/-- The configurations: two spins in every column. -/
abbrev Config (M : ℕ) : Type := ZMod M → Bool × Bool

/-- `1` for spin up and `0` for spin down. -/
def up (b : Bool) : ℤ := if b then 1 else 0

/-- One of the two spins of a column. -/
def pick (i : ZMod 2) (p : Bool × Bool) : Bool := if i = 0 then p.1 else p.2

/-- The two singlets between two columns; `i` is the way of joining them. -/
def pairing (i : ZMod 2) (p q : Bool × Bool) : ℤ :=
  (up p.1 - up (pick i q)) * (up p.2 - up (pick (i + 1) q))

/-- The product of singlets of a covering in vertical strips. -/
def vertical (d : ZMod 2) (e : Left M d → ZMod 2) (τ : Config M) : ℂ :=
  ((∏ x : Left M d, pairing (e x) (τ x.val) (τ (x.val + 1)) : ℤ) : ℂ)

/-- The product of singlets of a covering that joins every column with both neighbours. -/
def wrapping (i j : ZMod 2) (τ : Config M) : ℂ :=
  ((∏ x : Left M 0, (up (pick i (τ x.val)) - up (pick j (τ (x.val + 1)))) *
    (up (pick (i + 1) (τ x.val)) - up (pick (j + 1) (τ (x.val - 1)))) : ℤ) : ℂ)

/-! ### Vertical coverings of one division -/

/-- The left column of the strip of `x`. -/
def leftOf (d : ZMod 2) (x : ZMod M) : Left M d :=
  if h : (ZMod.cast x : ZMod 2) = d then ⟨x, h⟩ else ⟨x - 1, by
    rw [cast_sub_one]
    revert h
    generalize (ZMod.cast x : ZMod 2) = a
    revert a d
    decide⟩

omit [NeZero M] in
theorem leftOf_left {d : ZMod 2} (x : Left M d) : leftOf d x.val = x := by
  simp [leftOf, x.property]

omit [NeZero M] in
theorem cast_succ_ne {d : ZMod 2} (x : Left M d) : (ZMod.cast (x.val + 1) : ZMod 2) ≠ d := by
  rw [cast_add_one, x.property]
  exact (by decide : ∀ d : ZMod 2, d + 1 ≠ d) d

omit [NeZero M] in
theorem leftOf_right {d : ZMod 2} (x : Left M d) : leftOf d (x.val + 1) = x := by
  simp [leftOf, cast_succ_ne x]

/-- A configuration on which only one vertical covering does not vanish. -/
def test (d : ZMod 2) (e : Left M d → ZMod 2) (x : ZMod M) : Bool × Bool :=
  if (ZMod.cast x : ZMod 2) = d then (true, false)
  else if e (leftOf d x) = 0 then (false, true) else (true, false)

theorem vertical_test (d : ZMod 2) (e e' : Left M d → ZMod 2) :
    vertical d e' (test d e) ≠ 0 ↔ e' = e := by
  have h (x : Left M d) : pairing (e' x) (test d e x.val) (test d e (x.val + 1)) ≠ 0 ↔
      e' x = e x := by
    rw [test, test, ite_eq_left x.property, ite_eq_right (cast_succ_ne x), leftOf_right]
    generalize e x = a
    generalize e' x = b
    revert a b
    decide
  rw [vertical, Int.cast_ne_zero, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, h]
  exact funext_iff.symm

theorem linearIndependent_vertical (d : ZMod 2) :
    LinearIndependent ℂ (vertical (M := M) d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc e
  have h := congrFun hc (test d e)
  rw [Finset.sum_apply, sum_eq_single_of_mem e (mem_univ _) fun e' _ hne ↦ by
    rw [Pi.smul_apply, not_not.1 fun h ↦ hne ((vertical_test d e e').1 h), smul_zero]] at h
  exact (mul_eq_zero.1 h).resolve_right ((vertical_test d e e).2 rfl)

/-! ### The exchange of the two spins of a column -/

/-- The exchange of the spins in the column `x`. -/
def exchange (x : ZMod M) (τ : Config M) : Config M := Function.update τ x (τ x).swap

theorem vertical_exchange (d : ZMod 2) (e : Left M d → ZMod 2) (x : ZMod M) (τ : Config M) :
    vertical d e (exchange x τ) = vertical d (e + Pi.single (leftOf d x) 1) τ := by
  unfold vertical
  congr 1
  refine prod_congr rfl fun y _ ↦ ?_
  have h1 : ∀ (i : ZMod 2) (p q : Bool × Bool), pairing i p.swap q = pairing (i + 1) p q := by
    decide
  have h2 : ∀ (i : ZMod 2) (p q : Bool × Bool), pairing i p q.swap = pairing (i + 1) p q := by
    decide
  have hM1 : y.val + 1 ≠ y.val := fun h ↦ cast_succ_ne y (by rw [h]; exact y.property)
  by_cases a : x = y.val
  · subst a
    rw [leftOf_left, exchange, Function.update_self, Function.update_of_ne hM1, h1]
    simp
  by_cases b : x = y.val + 1
  · subst b
    rw [leftOf_right, exchange, Function.update_self, Function.update_of_ne (Ne.symm hM1), h2]
    simp
  · have hne : leftOf d x ≠ y := by
      rintro rfl
      unfold leftOf at a b
      split_ifs at a b <;> simp at a b
    rw [exchange, Function.update_of_ne (Ne.symm a), Function.update_of_ne (Ne.symm b)]
    simp [Pi.single_eq_of_ne' hne]

/-- The span of the vertical coverings of one division. -/
def verticalSpan (M : ℕ) [NeZero M] [Fact (2 ∣ M)] (d : ZMod 2) : Submodule ℂ (Config M → ℂ) :=
  Submodule.span ℂ (Set.range (vertical d))

theorem exchange_exchange_of_mem {d : ZMod 2} {φ : Config M → ℂ} (h : φ ∈ verticalSpan M d)
    (x : Left M d) (τ : Config M) : φ (exchange (x.val + 1) (exchange x.val τ)) = φ τ := by
  induction h using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨e, rfl⟩ := h
    rw [vertical_exchange, vertical_exchange, leftOf_left, leftOf_right, add_assoc,
      ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero, add_zero]
  | zero => rfl
  | add φ ψ _ _ h1 h2 => rw [Pi.add_apply, Pi.add_apply, h1, h2]
  | smul c φ _ h1 => rw [Pi.smul_apply, Pi.smul_apply, h1]

/-! ### The common vectors of the two divisions -/

omit [NeZero M] in
omit hM in
theorem exchange_exchange (x : ZMod M) (τ : Config M) : exchange x (exchange x τ) = τ := by
  simp [exchange]

/-- On a vector that belongs to both divisions all exchanges act in the same way. -/
theorem exchange_eq_of_mem {φ : Config M → ℂ} (h0 : φ ∈ verticalSpan M 0)
    (h1 : φ ∈ verticalSpan M 1) (x : ZMod M) (τ : Config M) :
    φ (exchange x τ) = φ (exchange 0 τ) := by
  have key (x : ZMod M) (τ : Config M) : φ (exchange (x + 1) τ) = φ (exchange x τ) := by
    have h (d : ZMod 2) (hd : (ZMod.cast x : ZMod 2) = d) (hφ : φ ∈ verticalSpan M d) :
        φ (exchange (x + 1) τ) = φ (exchange x τ) := by
      have := exchange_exchange_of_mem hφ ⟨x, hd⟩ (exchange x τ)
      rwa [exchange_exchange] at this
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (ZMod.cast x) with hd | hd
    · exact h 0 hd h0
    · exact h 1 hd h1
  rw [← ZMod.natCast_zmod_val x]
  induction x.val with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, key, ih]

/-- A function of `e` that changes in the same way for every change of one entry depends only on the
parity. -/
theorem eq_of_parity {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (n : ℕ) :
    ∀ (c : (ι → ZMod 2) → ℂ),
      (∀ (e : ι → ZMod 2) (i : ι), c (e + Pi.single i 1) = c (e + Pi.single k 1)) →
      ∀ e : ι → ZMod 2, #(univ.filter fun i ↦ e i ≠ 0) = n →
        c e = if ∑ i, e i = 0 then c 0 else c (Pi.single k 1) := by
  induction n with
  | zero =>
    intro c _ e he
    have h : e = 0 := funext fun i ↦ by
      by_contra hi
      exact (card_eq_zero.1 he ▸ notMem_empty i : i ∉ univ.filter fun i ↦ e i ≠ 0)
        (mem_filter.2 ⟨mem_univ _, hi⟩)
    simp [h]
  | succ n ih =>
    intro c hc e he
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [he]; exact Nat.succ_pos n)
    have hi1 : e i = 1 := by
      have := (mem_filter.1 hi).2
      revert this
      generalize e i = a
      revert a
      decide
    have h2 : e + Pi.single i 1 + Pi.single i 1 = e := by
      rw [add_assoc, ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero, add_zero]
    have h3 : (univ.filter fun j ↦ (e + Pi.single i 1 : ι → ZMod 2) j ≠ 0) =
        (univ.filter fun j ↦ e j ≠ 0).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hi1, show (1 : ZMod 2) + 1 = 0 by decide]
      · simp [hj]
    have h4 := ih (fun e ↦ c (e + Pi.single k 1))
      (fun e j ↦ by rw [add_right_comm, hc, add_right_comm e]) (e + Pi.single i 1)
      (by rw [h3, card_erase_of_mem hi, he]; rfl)
    have h5 : ∑ j, (e + Pi.single i 1 : ι → ZMod 2) j = ∑ j, e j + 1 := by
      simp [sum_add_distrib]
    have h6 : (Pi.single k 1 + Pi.single k 1 : ι → ZMod 2) = 0 := by
      rw [← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero]
    rw [← h2, hc, h4, h5, h2, zero_add, h6]
    generalize ∑ j, e j = a
    revert a
    intro a
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · simp
    · simp [show (1 : ZMod 2) + 1 = 0 by decide]

omit [NeZero M] in
theorem cast_ofNat' (n : ℕ) : (ZMod.cast (n : ZMod M) : ZMod 2) = n :=
  ZMod.cast_natCast hM.out n

/-- A configuration with equal spins in every column, on which the coverings of the first division
are `1` and those of the second vanish. -/
def aligned (x : ZMod M) : Bool × Bool :=
  let b := xor (decide ((ZMod.cast x : ZMod 2) = 0)) (decide (x = (2 : ℕ) ∨ x = (3 : ℕ)))
  (b, b)

theorem pairing_aligned : ∀ (i : ZMod 2) (b : Bool), pairing i (b, b) (!b, !b) = 1 ∧
    pairing i (b, b) (b, b) = 0 := by decide

omit [NeZero M] in
omit hM in
theorem natCast_ne {a b : ℕ} (ha : a < M) (hb : b < M) (h : a ≠ b) : (a : ZMod M) ≠ b := by
  intro h1
  have := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact h this

theorem vertical_zero_aligned (e : Left M 0 → ZMod 2) : vertical 0 e aligned = 1 := by
  rw [vertical, prod_eq_one fun x _ ↦ ?_, Int.cast_one]
  have h1 := x.property
  have h2 := cast_succ_ne x
  have h3 : x.val ≠ (3 : ℕ) := fun h ↦ by
    rw [h, cast_ofNat'] at h1
    exact absurd h1 (by decide)
  have h4 : x.val + 1 ≠ (2 : ℕ) := fun h ↦ by
    rw [h, cast_ofNat'] at h2
    exact h2 (by decide)
  have h5 : x.val + 1 = (3 : ℕ) ↔ x.val = (2 : ℕ) := by
    rw [show ((3 : ℕ) : ZMod M) = ((2 : ℕ) : ZMod M) + 1 by push_cast; ring]
    exact add_left_inj 1
  simp only [Nat.cast_ofNat] at h3 h4 h5
  have h6 : aligned (x.val + 1) = (!(aligned x.val).1, !(aligned x.val).1) := by
    simp [aligned, h1, h2, h3, h4, h5]
  rw [h6]
  exact (pairing_aligned _ _).1

theorem vertical_one_aligned (hM4 : 4 ≤ M) (e : Left M 1 → ZMod 2) : vertical 1 e aligned = 0 := by
  rw [vertical, prod_eq_zero (mem_univ ⟨((1 : ℕ) : ZMod M), by rw [cast_ofNat']; decide⟩),
    Int.cast_zero]
  have h1 : ((1 : ℕ) : ZMod M) + 1 = (2 : ℕ) := by push_cast; ring
  have h2 : aligned ((1 : ℕ) : ZMod M) = (false, false) := by
    simp only [aligned, cast_ofNat', natCast_ne (by omega : 1 < M) (by omega : 2 < M) (by decide),
      natCast_ne (by omega : 1 < M) (by omega : 3 < M) (by decide)]
    decide
  have h3 : aligned ((2 : ℕ) : ZMod M) = (false, false) := by
    simp only [aligned, cast_ofNat', true_or]
    decide
  rw [h1, h2, h3]
  exact (pairing_aligned _ _).2

/-- A common vector of both divisions is determined by one value. -/
theorem eq_zero_of_mem (hM4 : 4 ≤ M) {φ : Config M → ℂ} (h0 : φ ∈ verticalSpan M 0)
    (h1 : φ ∈ verticalSpan M 1) (h : φ (test 0 0) = 0) : φ = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h0
  have happ (τ : Config M) : φ τ = ∑ e, c e * vertical 0 e τ := by
    rw [← hc, Finset.sum_apply]; rfl
  let k : Left M 0 := ⟨0, by simp⟩
  have hex (x : Left M 0) (τ : Config M) :
      φ (exchange x.val τ) = ∑ e, c (e + Pi.single x 1) * vertical 0 e τ := by
    rw [happ, ← Equiv.sum_comp (Equiv.addRight (Pi.single x 1 : Left M 0 → ZMod 2))]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Equiv.coe_addRight, vertical_exchange, leftOf_left, add_assoc, ← Pi.single_add,
      show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero, add_zero]
  have hpar (e : Left M 0 → ZMod 2) (x : Left M 0) :
      c (e + Pi.single x 1) = c (e + Pi.single k 1) := by
    have h2 := Fintype.linearIndependent_iff.1 (linearIndependent_vertical (M := M) 0)
      (fun e ↦ c (e + Pi.single x 1) - c (e + Pi.single k 1)) (funext fun τ ↦ by
        rw [Finset.sum_apply, Pi.zero_apply]
        have h3 := exchange_eq_of_mem h0 h1 x.val τ
        rw [show (0 : ZMod M) = k.val from rfl, hex, hex, ← sub_eq_zero, ← sum_sub_distrib] at h3
        rw [← h3]
        exact sum_congr rfl fun e _ ↦ by simp [sub_mul]) e
    exact sub_eq_zero.1 h2
  have hc0 : c 0 = 0 := by
    rw [happ, sum_eq_single_of_mem 0 (mem_univ _) fun e _ hne ↦ by
      rw [not_not.1 fun h ↦ hne ((vertical_test 0 0 e).1 h), mul_zero]] at h
    exact (mul_eq_zero.1 h).resolve_right ((vertical_test 0 0 0).2 rfl)
  have hform (e : Left M 0 → ZMod 2) : c e = if ∑ i, e i = 0 then 0 else c (Pi.single k 1) := by
    rw [eq_of_parity k _ c hpar e rfl, hc0]
  have hal : φ aligned = 0 := by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
    rw [← hd, Finset.sum_apply]
    exact sum_eq_zero fun e _ ↦ by rw [Pi.smul_apply, vertical_one_aligned hM4, smul_zero]
  have hk : c (Pi.single k 1) = 0 := by
    rw [happ] at hal
    simp only [vertical_zero_aligned, mul_one] at hal
    rw [sum_congr rfl fun e _ ↦ hform e, sum_ite, sum_const_zero, zero_add, sum_const,
      nsmul_eq_mul] at hal
    refine (mul_eq_zero.1 hal).resolve_left (Nat.cast_ne_zero.2 (card_ne_zero_of_mem
      (mem_filter.2 ⟨mem_univ (Pi.single k 1), ?_⟩)))
    simp
  funext τ
  rw [happ]
  exact sum_eq_zero fun e _ ↦ by rw [hform e, hk, ite_self, zero_mul]

/-! ### The relation -/

/-- The product of the singlets in all columns. -/
def columnSinglets (τ : Config M) : ℂ := ((∏ x, (up (τ x).1 - up (τ x).2) : ℤ) : ℂ)

omit [NeZero M] in
theorem cast_pred_eq {d : ZMod 2} {x : ZMod M} (h : ¬(ZMod.cast x : ZMod 2) = d) :
    (ZMod.cast (x - 1) : ZMod 2) = d := by
  rw [cast_sub_one]
  exact (by decide : ∀ a d : ZMod 2, ¬a = d → a + 1 = d) _ _ h

theorem prod_pairs (d : ZMod 2) (f : ZMod M → ℤ) :
    ∏ x : Left M d, f x.val * f (x.val + 1) = ∏ x, f x := by
  rw [prod_mul_distrib, ← Fintype.prod_subtype_mul_prod_subtype
    (fun x : ZMod M ↦ (ZMod.cast x : ZMod 2) = d) f]
  congr 1
  exact Fintype.prod_equiv ⟨fun x ↦ ⟨x.val + 1, cast_succ_ne x⟩,
    fun x ↦ ⟨x.val - 1, cast_pred_eq x.property⟩, fun x ↦ Subtype.ext (add_sub_cancel_right _ _),
    fun x ↦ Subtype.ext (sub_add_cancel _ _)⟩ _ _ fun x ↦ rfl

/-- **The one relation**: the product of the singlets in the columns belongs to both divisions. -/
theorem columnSinglets_mem (d : ZMod 2) : columnSinglets (M := M) ∈ verticalSpan M d := by
  have h (τ : Config M) : columnSinglets τ =
      ∑ e : Left M d → ZMod 2, ((∏ x, if e x = 0 then 1 else -1 : ℤ) : ℂ) * vertical d e τ := by
    have h1 : ∀ p q : Bool × Bool, (up p.1 - up p.2) * (up q.1 - up q.2) =
        ∑ i : ZMod 2, (if i = 0 then 1 else -1) * pairing i p q := by decide
    rw [columnSinglets, ← prod_pairs d, prod_congr rfl fun x _ ↦ h1 _ _, Finset.prod_univ_sum,
      Fintype.piFinset_univ]
    simp only [vertical, prod_mul_distrib]
    push_cast
    rfl
  rw [show columnSinglets (M := M) = _ from funext h]
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
    ⟨fun e ↦ ((∏ x, if e x = 0 then 1 else -1 : ℤ) : ℂ), funext fun τ ↦ ?_⟩
  rw [Finset.sum_apply]
  rfl

omit hM in
theorem columnSinglets_ne_zero : columnSinglets (M := M) ≠ 0 := by
  intro h
  have h1 := congrFun h fun _ ↦ (true, false)
  simp [columnSinglets, up] at h1

theorem finrank_verticalSpan (d : ZMod 2) :
    finrank ℂ (verticalSpan M d) = 2 ^ (M / 2) := by
  have h : Fintype.card (Left M d) = M / 2 := by
    have h1 : Fintype.card (Left M 0) = M / 2 := card_strip
    rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) d with rfl | rfl
    · exact h1
    · rw [← h1]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.val + 1, ?_⟩, fun x ↦ ⟨x.val - 1, ?_⟩,
        fun x ↦ by simp, fun x ↦ by simp⟩
      · rw [cast_add_one, x.property]; decide
      · rw [cast_sub_one, x.property]; decide
  rw [verticalSpan, finrank_span_eq_card (linearIndependent_vertical d)]
  simp [h, ZMod.card]

theorem finrank_inf (hM4 : 4 ≤ M) :
    finrank ℂ (verticalSpan M 0 ⊓ verticalSpan M 1 : Submodule ℂ (Config M → ℂ)) = 1 := by
  refine le_antisymm ?_ ?_
  · let f : (verticalSpan M 0 ⊓ verticalSpan M 1 : Submodule ℂ (Config M → ℂ)) →ₗ[ℂ] ℂ :=
      (LinearMap.proj (test 0 0)).comp (Submodule.subtype _)
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      exact fun φ h ↦ Subtype.ext (eq_zero_of_mem hM4 φ.property.1 φ.property.2 h)
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  · refine Submodule.one_le_finrank_iff.2 fun h ↦ columnSinglets_ne_zero (M := M) ?_
    rw [← Submodule.mem_bot ℂ, ← h]
    exact ⟨columnSinglets_mem 0, columnSinglets_mem 1⟩

/-- **The rank of the vertical coverings.** -/
theorem finrank_sup (hM4 : 4 ≤ M) :
    finrank ℂ (verticalSpan M 0 ⊔ verticalSpan M 1 : Submodule ℂ (Config M → ℂ)) + 1 =
      2 ^ (M / 2 + 1) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (verticalSpan M 0) (verticalSpan M 1)
  rw [finrank_inf hM4, finrank_verticalSpan, finrank_verticalSpan] at h
  rw [h, pow_succ]; ring

/-! ### Coverings that wind around the torus -/

/-- The pair of spins in the order `i`. -/
def order (i : ZMod 2) (p : Bool × Bool) : Bool × Bool := (pick i p, pick (i + 1) p)

/-- A configuration with opposite spins only in the columns `0` and `3`. All vertical coverings and
all but one of the wrapping coverings vanish on it. -/
def wrappingTest (i j : ZMod 2) (x : ZMod M) : Bool × Bool :=
  if x = (0 : ℕ) then order i (true, false) else if x = (3 : ℕ) then order j (false, true)
  else if x = (1 : ℕ) then (false, false) else if x = (2 : ℕ) then (true, true)
  else if (ZMod.cast x : ZMod 2) = 0 then (false, false) else (true, true)

omit [NeZero M] in
theorem wrappingTest_odd (i j : ZMod 2) {x : ZMod M} (h : (ZMod.cast x : ZMod 2) ≠ 0)
    (h1 : x ≠ (1 : ℕ)) (h3 : x ≠ (3 : ℕ)) : wrappingTest i j x = (true, true) := by
  have h0 : x ≠ (0 : ℕ) := fun e ↦ h (by rw [e, cast_ofNat']; rfl)
  have h2 : x ≠ (2 : ℕ) := fun e ↦ h (by rw [e, cast_ofNat']; rfl)
  rw [wrappingTest, ite_eq_right h0, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h]

omit [NeZero M] in
theorem wrappingTest_even (i j : ZMod 2) {x : ZMod M} (h : (ZMod.cast x : ZMod 2) = 0)
    (h0 : x ≠ (0 : ℕ)) (h2 : x ≠ (2 : ℕ)) : wrappingTest i j x = (false, false) := by
  have h1 : x ≠ (1 : ℕ) := fun e ↦ by
    rw [e, cast_ofNat'] at h; exact absurd h (by decide)
  have h3 : x ≠ (3 : ℕ) := fun e ↦ by
    rw [e, cast_ofNat'] at h; exact absurd h (by decide)
  rw [wrappingTest, ite_eq_right h0, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
    ite_eq_left h]

omit [NeZero M] in
omit hM in
theorem wrappingTest_values (hM6 : 6 ≤ M) (i j : ZMod 2) :
    wrappingTest (M := M) i j (0 : ℕ) = order i (true, false) ∧
    wrappingTest (M := M) i j (1 : ℕ) = (false, false) ∧
    wrappingTest (M := M) i j (2 : ℕ) = (true, true) ∧
    wrappingTest (M := M) i j (3 : ℕ) = order j (false, true) := by
  have h (a b : ℕ) (ha : a < 6) (hb : b < 6) (hab : a ≠ b) : (a : ZMod M) ≠ b :=
    natCast_ne (by omega) (by omega) hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wrappingTest, ite_eq_left rfl]
  · rw [wrappingTest, ite_eq_right (h 1 0 (by decide) (by decide) (by decide)),
      ite_eq_right (h 1 3 (by decide) (by decide) (by decide)), ite_eq_left rfl]
  · rw [wrappingTest, ite_eq_right (h 2 0 (by decide) (by decide) (by decide)),
      ite_eq_right (h 2 3 (by decide) (by decide) (by decide)),
      ite_eq_right (h 2 1 (by decide) (by decide) (by decide)), ite_eq_left rfl]
  · rw [wrappingTest, ite_eq_right (h 3 0 (by decide) (by decide) (by decide)), ite_eq_left rfl]

omit [NeZero M] in
/-- The last column is odd, and neither the first nor the third one. -/
theorem wrappingTest_last (hM6 : 6 ≤ M) (i j : ZMod 2) :
    wrappingTest (M := M) i j ((0 : ℕ) - 1) = (true, true) := by
  refine wrappingTest_odd i j ?_ (fun h ↦ ?_) fun h ↦ ?_
  · rw [cast_sub_one, cast_ofNat']; decide
  · have h1 : ((0 : ℕ) : ZMod M) = (2 : ℕ) := by
      rw [sub_eq_iff_eq_add.1 h]; push_cast; ring
    exact natCast_ne (by omega) (by omega) (by decide) h1
  · have h1 : ((0 : ℕ) : ZMod M) = (4 : ℕ) := by
      rw [sub_eq_iff_eq_add.1 h]; push_cast; ring
    exact natCast_ne (by omega) (by omega) (by decide) h1

theorem wrapping_wrappingTest (hM6 : 6 ≤ M) (i j i' j' : ZMod 2) :
    wrapping i' j' (wrappingTest (M := M) i j) ≠ 0 ↔ i' = i ∧ j' = j := by
  obtain ⟨v0, v1, v2, v3⟩ := wrappingTest_values (M := M) hM6 i j
  have vl := wrappingTest_last (M := M) hM6 i j
  have e0 : ((0 : ℕ) : ZMod M) + 1 = (1 : ℕ) := by push_cast; ring
  have e2 : ((2 : ℕ) : ZMod M) + 1 = (3 : ℕ) := by push_cast; ring
  have e2' : ((2 : ℕ) : ZMod M) - 1 = (1 : ℕ) := by push_cast; ring
  have e4' : ((4 : ℕ) : ZMod M) - 1 = (3 : ℕ) := by push_cast; ring
  rw [wrapping, Int.cast_ne_zero, prod_ne_zero_iff]
  constructor
  · intro h
    have h0 := h ⟨((0 : ℕ) : ZMod M), by rw [cast_ofNat']; rfl⟩ (mem_univ _)
    have h2 := h ⟨((2 : ℕ) : ZMod M), by rw [cast_ofNat']; rfl⟩ (mem_univ _)
    dsimp only at h0 h2
    rw [e0, v0, v1, vl] at h0
    rw [e2, e2', v1, v2, v3] at h2
    clear h v0 v1 v2 v3 vl
    revert i j i' j'
    decide
  · rintro ⟨rfl, rfl⟩ ⟨x, hx⟩ -
    dsimp only
    by_cases h0 : x = (0 : ℕ)
    · rw [h0, e0, v0, v1, vl]
      clear v0 v1 v2 v3 vl
      revert i' j'
      decide
    by_cases h2 : x = (2 : ℕ)
    · rw [h2, e2, e2', v1, v2, v3]
      clear v0 v1 v2 v3 vl
      revert i' j'
      decide
    have hx1 : (ZMod.cast (x + 1) : ZMod 2) ≠ 0 := cast_succ_ne (d := 0) ⟨x, hx⟩
    have hx1' : (ZMod.cast (x - 1) : ZMod 2) ≠ 0 := by rw [cast_sub_one, hx]; decide
    have hn : wrappingTest i' j' (x + 1) = (true, true) :=
      wrappingTest_odd _ _ hx1 (fun h ↦ h0 (add_right_cancel (h.trans e0.symm)))
        fun h ↦ h2 (add_right_cancel (h.trans e2.symm))
    rw [hn, wrappingTest_even _ _ hx h0 h2]
    by_cases h4 : x = (4 : ℕ)
    · rw [h4, e4', v3]
      clear v0 v1 v2 v3 vl hn
      revert i' j'
      decide
    · rw [wrappingTest_odd _ _ hx1' (fun h ↦ h2 (sub_left_injective (h.trans e2'.symm)))
        fun h ↦ h4 (sub_left_injective (h.trans e4'.symm))]
      clear v0 v1 v2 v3 vl hn
      revert i' j'
      decide

theorem vertical_wrappingTest (hM6 : 6 ≤ M) (i j d : ZMod 2) (e : Left M d → ZMod 2) :
    vertical d e (wrappingTest i j) = 0 := by
  obtain ⟨v0, v1, -, -⟩ := wrappingTest_values (M := M) hM6 i j
  have vl := wrappingTest_last (M := M) hM6 i j
  rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) d with rfl | rfl
  · rw [vertical, prod_eq_zero (mem_univ ⟨((0 : ℕ) : ZMod M), by rw [cast_ofNat']; rfl⟩),
      Int.cast_zero]
    dsimp only
    rw [show ((0 : ℕ) : ZMod M) + 1 = (1 : ℕ) by push_cast; ring, v0, v1]
    generalize e _ = a
    clear v0 v1 vl
    revert a i
    decide
  · rw [vertical, prod_eq_zero (mem_univ ⟨((0 : ℕ) : ZMod M) - 1, by
      rw [cast_sub_one, cast_ofNat']; decide⟩), Int.cast_zero]
    dsimp only
    rw [sub_add_cancel, v0, vl]
    generalize e _ = a
    clear v0 v1 vl
    revert a i
    decide

/-- The four wrapping coverings. -/
def wrappingFamily (k : ZMod 2 × ZMod 2) : Config M → ℂ := wrapping k.1 k.2

theorem eval_sum_wrapping (hM6 : 6 ≤ M) (c : ZMod 2 × ZMod 2 → ℂ) (k : ZMod 2 × ZMod 2)
    (h : (∑ l, c l • wrappingFamily (M := M) l) (wrappingTest k.1 k.2) = 0) : c k = 0 := by
  rw [Finset.sum_apply, sum_eq_single_of_mem k (mem_univ _) fun l _ hne ↦ by
    rw [Pi.smul_apply, wrappingFamily, not_not.1 fun h ↦ hne (Prod.ext_iff.2
      ((wrapping_wrappingTest hM6 _ _ _ _).1 h)), smul_zero]] at h
  exact (mul_eq_zero.1 h).resolve_right ((wrapping_wrappingTest hM6 _ _ _ _).2 ⟨rfl, rfl⟩)

/-- The span of all coverings. -/
def coveringSpan (M : ℕ) [NeZero M] [Fact (2 ∣ M)] : Submodule ℂ (Config M → ℂ) :=
  verticalSpan M 0 ⊔ verticalSpan M 1 ⊔ Submodule.span ℂ (Set.range wrappingFamily)

/-- **The rank of all coverings of a torus of width four and even length at least six.** -/
theorem finrank_coveringSpan (hM6 : 6 ≤ M) :
    finrank ℂ (coveringSpan M) = 3 + 2 ^ (M / 2 + 1) := by
  have h1 : finrank ℂ (Submodule.span ℂ (Set.range (wrappingFamily (M := M)))) = 4 := by
    rw [finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c hc k ↦
      eval_sum_wrapping hM6 c k (by rw [hc]; rfl))]
    rfl
  have h2 : ∀ φ ∈ (verticalSpan M 0 ⊔ verticalSpan M 1 : Submodule ℂ (Config M → ℂ)),
      ∀ i j, φ (wrappingTest i j) = 0 := by
    intro φ hφ i j
    have h3 : verticalSpan M 0 ⊔ verticalSpan M 1 ≤
        LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Config M ↦ ℂ) (wrappingTest i j)) := by
      refine sup_le ?_ ?_ <;>
      · rw [verticalSpan, Submodule.span_le]
        rintro _ ⟨e, rfl⟩
        exact vertical_wrappingTest hM6 i j _ e
    exact h3 hφ
  have h4 : (verticalSpan M 0 ⊔ verticalSpan M 1) ⊓
      Submodule.span ℂ (Set.range (wrappingFamily (M := M))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro φ ⟨hφ, hw⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
    exact sum_eq_zero fun k _ ↦ by rw [eval_sum_wrapping hM6 c k (h2 _ hφ _ _), zero_smul]
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (verticalSpan M 0 ⊔ verticalSpan M 1)
    (Submodule.span ℂ (Set.range (wrappingFamily (M := M))))
  rw [h4, finrank_bot, h1] at h5
  have h6 := finrank_sup (M := M) (by omega)
  rw [coveringSpan]
  omega

end LGT.QuantumLink.Columns
