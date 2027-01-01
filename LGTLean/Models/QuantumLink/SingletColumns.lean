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
which the others vanish (`test`). For equal spins in the two columns of one strip only two of them
do not vanish, and the products of the other division do (`halfTest`). So the coefficients of a
common vector of both divisions are determined up to a factor (`eq_zero_of_mem`). Each of the four
wrapping coverings has a configuration on which all other coverings vanish (`wrappingTest`):
opposite spins only in the columns `0` and `3`, which are not neighbours for `M ≥ 6`.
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

/-- The span of the vertical coverings of one division. -/
def verticalSpan (M : ℕ) [NeZero M] [Fact (2 ∣ M)] (d : ZMod 2) : Submodule ℂ (Config M → ℂ) :=
  Submodule.span ℂ (Set.range (vertical d))

omit [NeZero M] in
theorem cast_ofNat' (n : ℕ) : (ZMod.cast (n : ZMod M) : ZMod 2) = n :=
  ZMod.cast_natCast hM.out n

omit [NeZero M] hM in
theorem natCast_ne {a b : ℕ} (ha : a < M) (hb : b < M) (h : a ≠ b) : (a : ZMod M) ≠ b := fun h1 ↦
  h (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, ha, hb] using congrArg ZMod.val h1)

/-! ### The common vectors of the two divisions -/

/-- The configuration `test 0 e`, with equal spins in the columns of the strip `k`. -/
def halfTest (e : Left M 0 → ZMod 2) (k : Left M 0) (x : ZMod M) : Bool × Bool :=
  if leftOf 0 x = k then (decide ((ZMod.cast x : ZMod 2) = 0), decide ((ZMod.cast x : ZMod 2) = 0))
  else test 0 e x

theorem vertical_zero_halfTest (e e' : Left M 0 → ZMod 2) (k : Left M 0) :
    vertical 0 e' (halfTest e k) = ((∏ x ∈ univ.erase k,
      pairing (e' x) (test 0 e x.val) (test 0 e (x.val + 1)) : ℤ) : ℂ) := by
  rw [vertical, ← mul_prod_erase _ _ (mem_univ k)]
  have h : ∀ i : ZMod 2, pairing i (true, true) (false, false) = 1 := by decide
  have h1 : pairing (e' k) (halfTest e k k.val) (halfTest e k (k.val + 1)) = 1 := by
    simp [halfTest, leftOf_left, leftOf_right, k.property, cast_succ_ne k, h]
  rw [h1, one_mul]
  exact congrArg _ (prod_congr rfl fun x hx ↦ by
    simp [halfTest, leftOf_left, leftOf_right, ne_of_mem_erase hx])

theorem vertical_one_halfTest (hM4 : 4 ≤ M) (e : Left M 0 → ZMod 2) (k : Left M 0)
    (e' : Left M 1 → ZMod 2) : vertical 1 e' (halfTest e k) = 0 := by
  have h2 : (ZMod.cast (k.val + 1 + 1) : ZMod 2) = 0 := by
    rw [cast_add_one, cast_add_one, k.property]; decide
  have h3 : leftOf 0 (k.val + 1 + 1) ≠ k := fun h ↦ by
    have h4 : k.val + 1 + 1 = k.val := congrArg Subtype.val ((leftOf_left ⟨_, h2⟩).symm.trans h)
    rw [add_assoc, add_eq_left] at h4
    exact natCast_ne (by omega : 2 < M) (by omega : 0 < M) (by decide)
      (by push_cast; rw [← h4]; ring)
  rw [vertical, prod_eq_zero (mem_univ ⟨k.val + 1, by rw [cast_add_one, k.property]; decide⟩),
    Int.cast_zero]
  simp only [halfTest, leftOf_right, ite_true, cast_succ_ne k, decide_false, h3, ite_false, test,
    h2]
  exact (by decide : ∀ i : ZMod 2, pairing i (false, false) (true, false) = 0) _

/-- A common vector of both divisions is determined by one value. -/
theorem eq_zero_of_mem (hM4 : 4 ≤ M) {φ : Config M → ℂ} (h0 : φ ∈ verticalSpan M 0)
    (h1 : φ ∈ verticalSpan M 1) (h : φ (test 0 0) = 0) : φ = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h0
  have hc0 : c 0 = 0 := by
    rw [Finset.sum_apply, sum_eq_single_of_mem 0 (mem_univ _) fun e _ hne ↦ by
      rw [Pi.smul_apply, not_not.1 fun h ↦ hne ((vertical_test 0 0 e).1 h), smul_zero]] at h
    exact (mul_eq_zero.1 h).resolve_right ((vertical_test 0 0 0).2 rfl)
  have hstep (e : Left M 0 → ZMod 2) (k : Left M 0) : c (e + Pi.single k 1) = -c e := by
    have h2 : (∑ e, c e • vertical 0 e) (halfTest e k) = 0 := by
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
      rw [← hd, Finset.sum_apply]
      exact sum_eq_zero fun e' _ ↦ by rw [Pi.smul_apply, vertical_one_halfTest hM4, smul_zero]
    have hoff (x : Left M 0) (hx : x ≠ k) : (e + Pi.single k 1 : Left M 0 → ZMod 2) x = e x := by
      simp [hx]
    have hne : e ≠ e + Pi.single k 1 := fun h ↦ by simpa using congrFun h k
    have hpair : ∀ i j : ZMod 2, pairing j (true, false)
        (if i = 0 then (false, true) else (true, false)) ≠ 0 ↔ j = i := by decide
    have hf (x : Left M 0) (j : ZMod 2) :
        pairing j (test 0 e x.val) (test 0 e (x.val + 1)) ≠ 0 ↔ j = e x := by
      simpa only [test, x.property, cast_succ_ne x, leftOf_right, ite_true, ite_false] using
        hpair (e x) j
    rw [Finset.sum_apply, sum_eq_add e _ hne (fun e' _ he' ↦ ?_) (by simp) (by simp)] at h2
    · simp only [Pi.smul_apply, smul_eq_mul, vertical_zero_halfTest] at h2
      have hp : ∏ x ∈ univ.erase k, pairing ((e + Pi.single k 1 : Left M 0 → ZMod 2) x)
          (test 0 e x.val) (test 0 e (x.val + 1)) =
            ∏ x ∈ univ.erase k, pairing (e x) (test 0 e x.val) (test 0 e (x.val + 1)) :=
        prod_congr rfl fun x hx ↦ by rw [hoff x (ne_of_mem_erase hx)]
      rw [hp, ← add_mul] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_right (Int.cast_ne_zero.2
        (prod_ne_zero_iff.2 fun x _ ↦ (hf x _).2 rfl))
      linear_combination h3
    · obtain ⟨x, hxk, hx⟩ : ∃ x ≠ k, e' x ≠ e x := by
        by_contra! hall
        have hk : e' k = e k ∨ e' k = e k + 1 :=
          (by decide : ∀ a b : ZMod 2, a = b ∨ a = b + 1) _ _
        rcases hk with hk | hk
        · exact he'.1 (funext fun x ↦ if hx : x = k then hx ▸ hk else hall x hx)
        · refine he'.2 (funext fun x ↦ ?_)
          by_cases hx : x = k
          · subst hx; simp [hk]
          · rw [hoff x hx, hall x hx]
      rw [Pi.smul_apply, vertical_zero_halfTest, prod_eq_zero (mem_erase.2 ⟨hxk, mem_univ x⟩)
        (not_not.1 fun h ↦ hx ((hf x _).1 h)), Int.cast_zero, smul_zero]
  refine sum_eq_zero fun e _ ↦ ?_
  have hs (s : Finset (Left M 0)) : c (∑ i ∈ s, Pi.single i (e i)) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact hc0
    | insert i s hi ih =>
      rw [sum_insert hi, add_comm]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (e i) with h | h <;> simp [h, hstep, ih]
  rw [← univ_sum_single e, hs, zero_smul]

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

omit [NeZero M] hM in
theorem wrappingTest_values (hM6 : 6 ≤ M) (i j : ZMod 2) :
    wrappingTest (M := M) i j (0 : ℕ) = order i (true, false) ∧
    wrappingTest (M := M) i j (1 : ℕ) = (false, false) ∧
    wrappingTest (M := M) i j (2 : ℕ) = (true, true) ∧
    wrappingTest (M := M) i j (3 : ℕ) = order j (false, true) := by
  have h (a b : ℕ) (ha : a < 6) (hb : b < 6) (hab : a ≠ b) : (a : ZMod M) ≠ b :=
    natCast_ne (by omega) (by omega) hab
  simp only [wrappingTest, h 1 0, h 1 3, h 2 0, h 2 3, h 2 1, h 3 0, ite_true, ite_false,
    Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.reduceLT, ne_eq, OfNat.ofNat_ne_zero, one_ne_zero,
    OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, not_false_eq_true, and_self]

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

/-- Vectors that are independent on some configurations on which `S` vanishes. -/
theorem finrank_sup_of_test {X ι : Type*} [Finite X] [Fintype ι] (S : Submodule ℂ (X → ℂ))
    (v : ι → X → ℂ) (t : ι → X) (hS : ∀ φ ∈ S, ∀ i, φ (t i) = 0)
    (hv : ∀ a : ι → ℂ, (∀ i, (∑ l, a l • v l) (t i) = 0) → ∀ l, a l = 0) :
    finrank ℂ (S ⊔ Submodule.span ℂ (Set.range v) : Submodule ℂ (X → ℂ)) =
      finrank ℂ S + Fintype.card ι := by
  have h1 := finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun a ha ↦
    hv a fun i ↦ by rw [ha]; rfl)
  have h2 : S ⊓ Submodule.span ℂ (Set.range v) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro φ ⟨hφ, hw⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
    exact sum_eq_zero fun l _ ↦ by rw [hv a (hS _ hφ) l, zero_smul]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ (Set.range v))
  rwa [h2, finrank_bot, add_zero, h1] at h3

theorem eq_zero_of_mem_sup {τ : Config M} (h : ∀ d e, vertical d e τ = 0) :
    ∀ φ ∈ verticalSpan M 0 ⊔ verticalSpan M 1, φ τ = 0 := by
  have h1 (d : ZMod 2) : verticalSpan M d ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Config M ↦ ℂ) τ) := by
    rw [verticalSpan, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact h d e
  exact fun φ hφ ↦ sup_le (h1 0) (h1 1) hφ

/-- The span of all coverings. -/
def coveringSpan (M : ℕ) [NeZero M] [Fact (2 ∣ M)] : Submodule ℂ (Config M → ℂ) :=
  verticalSpan M 0 ⊔ verticalSpan M 1 ⊔ Submodule.span ℂ (Set.range wrappingFamily)

/-- **The rank of all coverings of a torus of width four and even length at least six.** -/
theorem finrank_coveringSpan (hM6 : 6 ≤ M) :
    finrank ℂ (coveringSpan M) = 3 + 2 ^ (M / 2 + 1) := by
  rw [coveringSpan, finrank_sup_of_test _ _ (fun k : ZMod 2 × ZMod 2 ↦ wrappingTest k.1 k.2)
    (fun φ hφ k ↦ eq_zero_of_mem_sup (vertical_wrappingTest hM6 _ _) φ hφ) fun a h k ↦ ?_]
  · exact (congrArg (· + 3) (finrank_sup (M := M) (by omega))).trans (add_comm _ _)
  · have h1 := h k
    rw [Finset.sum_apply, sum_eq_single_of_mem k (mem_univ _) fun l _ hne ↦ by
      rw [Pi.smul_apply, wrappingFamily, not_not.1 fun h ↦ hne (Prod.ext_iff.2
        ((wrapping_wrappingTest hM6 _ _ _ _).1 h)), smul_zero]] at h1
    exact (mul_eq_zero.1 h1).resolve_right ((wrapping_wrappingTest hM6 _ _ _ _).2 ⟨rfl, rfl⟩)

end LGT.QuantumLink.Columns
