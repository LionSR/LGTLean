/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DipoleChain.LargestFragment
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# The fragments of the three-site dipole-conserving chain

Two values of the electric field of the chain **commute** if they differ by exactly one. A move
exchanges two neighbouring values that commute, so the order of two values that do not commute is
the same in the whole fragment. Conversely, two configurations with the same total charge and the
same orders are connected (`mem_fragment_iff`). This classifies the fragments in variables of this
library; the conserved quantities of arXiv:1910.06341v2 are treated in `Labels.lean`.

**Proof.** Take two configurations with the same orders and the first place where the fields differ:
`c` in the first one and `d` in the second. Nothing stands before the next `c` in the second field
except copies of `d`, and the other way round, and `|c - d| = 1`. Now `c` can be moved to the front
in the second field, unless the value after it is `2 c - d`; and `d` can be moved to the front in
the first one, unless the value after it is `2 d - c`. Both cannot happen, since these two values
do not commute and would stand in different orders.
-/

open Finset Relation

namespace LGT.DipoleChain

/-! ### Words of field values -/

/-- Neighbouring values differ by at most one. -/
def Valid (l : List ℤ) : Prop := l.IsChain fun a b ↦ |a - b| ≤ 1

/-- Two values that do not commute have the same order in both words. -/
def SameOrders (l m : List ℤ) : Prop :=
  ∀ a b : ℤ, |a - b| ≠ 1 → l.filter (fun x ↦ x = a ∨ x = b) = m.filter (fun x ↦ x = a ∨ x = b)

/-- Two neighbouring values of the word `p` after `z` are exchanged, not including the last one. -/
def Swap (z : ℤ) (p q : List ℤ) : Prop :=
  Valid (z :: p) ∧ Valid (z :: q) ∧
    ∃ A x y B, B ≠ [] ∧ p = A ++ x :: y :: B ∧ q = A ++ y :: x :: B

theorem Swap.symm {z : ℤ} {p q : List ℤ} (h : Swap z p q) : Swap z q p := by
  obtain ⟨h1, h2, A, x, y, B, hB, rfl, rfl⟩ := h
  exact ⟨h2, h1, A, y, x, B, hB, rfl, rfl⟩

theorem connected_symm {z : ℤ} {p q : List ℤ} (h : ReflTransGen (Swap z) p q) :
    ReflTransGen (Swap z) q p := by
  have : Std.Symm (Swap z) := ⟨fun _ _ h ↦ h.symm⟩
  exact Std.Symm.symm _ _ h

theorem connected_cons {z c : ℤ} {p q : List ℤ} (hc : |z - c| ≤ 1)
    (h : ReflTransGen (Swap c) p q) : ReflTransGen (Swap z) (c :: p) (c :: q) := by
  refine h.lift (c :: ·) fun p q h ↦ ?_
  obtain ⟨h1, h2, A, x, y, B, hB, rfl, rfl⟩ := h
  exact ⟨List.isChain_cons_cons.2 ⟨hc, h1⟩, List.isChain_cons_cons.2 ⟨hc, h2⟩,
    c :: A, x, y, B, hB, rfl, rfl⟩

theorem SameOrders.symm {l m : List ℤ} (h : SameOrders l m) : SameOrders m l :=
  fun a b hab ↦ (h a b hab).symm

theorem SameOrders.trans {l m n : List ℤ} (h : SameOrders l m) (h' : SameOrders m n) :
    SameOrders l n := fun a b hab ↦ (h a b hab).trans (h' a b hab)

theorem SameOrders.of_cons {c : ℤ} {l m : List ℤ} (h : SameOrders (c :: l) (c :: m)) :
    SameOrders l m := by
  intro a b hab
  have h1 := h a b hab
  by_cases hc : c = a ∨ c = b
  · simpa [List.filter_cons, hc] using h1
  · simpa [List.filter_cons, hc] using h1

/-- Exchanging two values that commute does not change the orders. -/
theorem sameOrders_swap {x y : ℤ} (h : |x - y| = 1) (A B : List ℤ) :
    SameOrders (A ++ x :: y :: B) (A ++ y :: x :: B) := by
  intro a b hab
  have hxy : ¬((x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
    rintro ⟨rfl | rfl, rfl | rfl⟩
    · simp at h
    · exact hab h
    · exact hab (by rw [abs_sub_comm]; exact h)
    · simp at h
  by_cases h1 : x = a ∨ x = b
  · have h2 : ¬(y = a ∨ y = b) := fun h2 ↦ hxy ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : y = a ∨ y = b <;> simp [h1, h2]

theorem SameOrders.count_eq {l m : List ℤ} (h : SameOrders l m) (a : ℤ) :
    l.count a = m.count a := by
  have h1 := congrArg (List.count a) (h a a (by simp))
  simpa [List.count_filter] using h1

theorem SameOrders.perm {l m : List ℤ} (h : SameOrders l m) : l.Perm m :=
  List.perm_iff_count.2 h.count_eq

theorem eq_replicate {c d : ℤ} (hd : |d - c| = 1) : ∀ U : List ℤ, Valid (d :: U) →
    (∀ u ∈ U, |u - c| = 1) → U = List.replicate U.length d
  | [], _, _ => rfl
  | u :: U, h, hU => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have h3 := hU u List.mem_cons_self
    obtain rfl : u = d := by
      rcases (abs_eq zero_le_one).1 hd with h | h <;> rcases (abs_eq zero_le_one).1 h3 with h' | h' <;>
        have := abs_le.1 h1 <;> omega
    rw [List.length_cons, List.replicate_succ]
    exact congrArg _ (eq_replicate hd U h2 fun v hv ↦ hU v (List.mem_cons_of_mem _ hv))

/-- If `c` is the first value of one word, then before the first `c` of the other word there is only
one value, and it commutes with `c`. -/
theorem exists_eq_replicate {c d : ℤ} {p q : List ℤ} (hq : Valid (d :: q))
    (h : SameOrders (c :: p) (d :: q)) (hcd : c ≠ d) :
    |c - d| = 1 ∧ ∃ n w, d :: q = List.replicate (n + 1) d ++ c :: w := by
  have hfirst : ∀ (U V : List ℤ) (u : ℤ), d :: q = U ++ V → c ∉ U → u ∈ U → |u - c| = 1 := by
    intro U V u hUV hcU hu
    by_contra hne
    have h1 := h u c hne
    rw [hUV, List.filter_append] at h1
    have h2 : U.filter (fun x ↦ x = u ∨ x = c) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨hu, by simp⟩)
    obtain ⟨e, r, her⟩ := List.exists_cons_of_ne_nil h2
    have h3 : e ∈ U := (List.mem_filter.1 (her ▸ List.mem_cons_self)).1
    rw [her, List.filter_cons] at h1
    simp only [or_true, decide_true, ite_true, List.cons_append, List.cons.injEq] at h1
    exact hcU (h1.1 ▸ h3)
  have hcq : c ∈ d :: q := h.perm.mem_iff.1 List.mem_cons_self
  obtain ⟨U, w, hU, hcU⟩ := List.eq_append_cons_of_mem hcq
  rcases U with _ | ⟨u, U⟩
  · simp only [List.nil_append, List.cons.injEq] at hU
    exact absurd hU.1.symm hcd
  obtain ⟨rfl, rfl⟩ : u = d ∧ q = U ++ c :: w := by
    simp only [List.cons_append, List.cons.injEq] at hU
    exact ⟨hU.1.symm, hU.2⟩
  have hd := hfirst _ _ u hU hcU List.mem_cons_self
  refine ⟨by rwa [abs_sub_comm], U.length, w, ?_⟩
  have h4 := eq_replicate hd U (List.IsChain.left_of_append (l₁ := u :: U) (l₂ := c :: w) hq)
    fun v hv ↦ hfirst _ _ v hU hcU (List.mem_cons_of_mem _ hv)
  rw [List.replicate_succ, List.cons_append, ← h4]

/-- The value `c` can be moved to the front over copies of `d`, if the next value fits after
`d`. -/
theorem connected_front {c d : ℤ} (hcd : |c - d| = 1) {x : ℤ} {w : List ℤ} (hx : |d - x| ≤ 1) :
    ∀ (n : ℕ) (z : ℤ), |z - c| ≤ 1 → Valid (z :: (List.replicate (n + 1) d ++ c :: x :: w)) →
      ReflTransGen (Swap z) (List.replicate (n + 1) d ++ c :: x :: w)
        (c :: (List.replicate (n + 1) d ++ x :: w)) ∧
        Valid (z :: c :: (List.replicate (n + 1) d ++ x :: w))
  | 0, z, hz, h => by
    simp only [zero_add, List.replicate_one, List.singleton_append] at h ⊢
    have h' : Valid (z :: c :: d :: x :: w) := by
      simp only [Valid, List.isChain_cons_cons] at h ⊢
      exact ⟨hz, hcd.le, hx, h.2.2.2⟩
    exact ⟨ReflTransGen.single ⟨h, h', [], d, c, x :: w, by simp, rfl, rfl⟩, h'⟩
  | n + 1, z, hz, h => by
    rw [List.replicate_succ, List.cons_append] at h ⊢
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    obtain ⟨h3, h4⟩ := connected_front hcd hx n d (by rw [abs_sub_comm]; exact hcd.le) h2
    have h5 : Valid (d :: (List.replicate (n + 1) d ++ x :: w)) := by
      rw [List.replicate_succ, List.cons_append] at h4 ⊢
      simp only [Valid, List.isChain_cons_cons] at h4 ⊢
      exact ⟨by simp, h4.2.2⟩
    have h' : Valid (z :: c :: d :: (List.replicate (n + 1) d ++ x :: w)) :=
      List.isChain_cons_cons.2 ⟨hz, List.isChain_cons_cons.2 ⟨hcd.le, h5⟩⟩
    refine ⟨(connected_cons h1 h3).tail
      ⟨List.isChain_cons_cons.2 ⟨h1, h4⟩, h', [], d, c, _, by simp, rfl, rfl⟩, h'⟩

theorem sameOrders_front {c d : ℤ} (hcd : |c - d| = 1) (w : List ℤ) : ∀ n : ℕ,
    SameOrders (List.replicate n d ++ c :: w) (c :: (List.replicate n d ++ w))
  | 0 => fun _ _ _ ↦ rfl
  | n + 1 => by
    have h1 : SameOrders (d :: (List.replicate n d ++ c :: w))
        (d :: c :: (List.replicate n d ++ w)) := fun a b hab ↦ by
      rw [List.filter_cons, List.filter_cons, sameOrders_front hcd w n a b hab]
    have h2 := sameOrders_swap (x := d) (y := c) (by rw [abs_sub_comm]; exact hcd) []
      (List.replicate n d ++ w)
    rw [List.replicate_succ]
    exact h1.trans h2

/-- The last value is not reached: if all other values are copies of `d`, and the other word ends
with the same value, the value `c` stands first and last there. -/
theorem ne_nil_of_last {c d : ℤ} {p : List ℤ} {n : ℕ} {w : List ℤ} (hcd : c ≠ d)
    (h : SameOrders (c :: p) (List.replicate (n + 1) d ++ c :: w))
    (hlast : (c :: p).getLast? = (List.replicate (n + 1) d ++ c :: w).getLast?) : w ≠ [] := by
  rintro rfl
  have h1 := h.count_eq c
  have h2 := h.perm.length_eq
  have h3 : (List.replicate (n + 1) d).count c = 0 := List.count_eq_zero.2 fun h ↦
    hcd (List.eq_of_mem_replicate h)
  rw [List.count_append, h3] at h1
  simp only [List.count_cons_self, List.count_nil, zero_add, Nat.add_eq_right] at h1
  have h4 : p ≠ [] := by
    rintro rfl
    simp at h2
  have h5 : c ∈ p := by
    rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.getLast?_cons] at hlast
    rcases List.eq_nil_or_concat p with rfl | ⟨p', e, rfl⟩
    · exact absurd rfl h4
    · simp at hlast
      simp [hlast]
  exact List.count_eq_zero.1 h1 h5

/-- **Two words with the same orders and the same last value are connected.** -/
theorem connected_of_sameOrders : ∀ (n : ℕ) (z : ℤ) (p q : List ℤ), p.length = n →
    Valid (z :: p) → Valid (z :: q) → SameOrders p q → p.getLast? = q.getLast? →
      ReflTransGen (Swap z) p q
  | 0, z, p, q, hn, _, _, h, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := List.nil_perm.1 h.perm
    exact ReflTransGen.refl
  | n + 1, z, [], q, hn, _, _, _, _ => by simp at hn
  | n + 1, z, c :: p, [], _, _, _, h, _ => by simpa using h.perm
  | n + 1, z, c :: p, d :: q, hn, hp, hq, h, hlast => by
    have hstep (e : ℤ) (p q : List ℤ) (hn : p.length = n) (hp : Valid (z :: e :: p))
        (hq : Valid (z :: e :: q)) (h : SameOrders (e :: p) (e :: q))
        (hlast : (e :: p).getLast? = (e :: q).getLast?) :
        ReflTransGen (Swap z) (e :: p) (e :: q) := by
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hp
      refine connected_cons h1 (connected_of_sameOrders n e p q hn h2
        (List.isChain_cons_cons.1 hq).2 h.of_cons ?_)
      have hl := h.of_cons.perm.length_eq
      rcases List.eq_nil_or_concat p with rfl | ⟨p', a, rfl⟩ <;>
        rcases List.eq_nil_or_concat q with rfl | ⟨q', b, rfl⟩
      · rfl
      · simp at hl
      · simp at hl
      · simpa [List.getLast?_cons] using hlast
    by_cases hcd : c = d
    · subst hcd
      exact hstep c p q (by simpa using hn) hp hq h hlast
    obtain ⟨hz, hp'⟩ := List.isChain_cons_cons.1 hp
    obtain ⟨hz', hq'⟩ := List.isChain_cons_cons.1 hq
    obtain ⟨h1, k, w, hw⟩ := exists_eq_replicate hq' h hcd
    obtain ⟨h1', k', w', hw'⟩ := exists_eq_replicate hp' h.symm (Ne.symm hcd)
    have hne : w ≠ [] := ne_nil_of_last hcd (hw ▸ h) (hw ▸ hlast)
    have hne' : w' ≠ [] := ne_nil_of_last (Ne.symm hcd) (hw' ▸ h.symm) (hw' ▸ hlast.symm)
    obtain ⟨x, w, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨y, w', rfl⟩ := List.exists_cons_of_ne_nil hne'
    have hlen := h.perm.length_eq
    by_cases hx : |d - x| ≤ 1
    · -- `c` moves to the front in the second word
      obtain ⟨h2, h3⟩ := connected_front h1 hx k z hz (hw ▸ hq)
      have h4 := sameOrders_front h1 (x :: w) (k + 1)
      rw [← hw] at h2 h4
      refine (hstep c p _ (by simpa using hn) hp h3 (h.trans h4) ?_).trans (connected_symm h2)
      rw [hlast, hw]
      simp [List.getLast?_append, List.getLast?_cons]
    by_cases hy : |c - y| ≤ 1
    · -- `d` moves to the front in the first word
      obtain ⟨h2, h3⟩ := connected_front h1' hy k' z hz' (hw' ▸ hp)
      have h4 := sameOrders_front h1' (y :: w') (k' + 1)
      rw [← hw'] at h2 h4
      refine h2.trans (hstep d _ q ?_ h3 hq (h4.symm.trans h) ?_)
      · have := h4.perm.length_eq
        simp only [List.length_cons] at this hn
        omega
      · rw [← hlast, hw']
        simp [List.getLast?_append, List.getLast?_cons]
    · -- both cannot fail
      exfalso
      have v1 : |c - x| ≤ 1 := by
        have := (hw ▸ hq' : Valid _).right_of_append
        exact (List.isChain_cons_cons.1 this).1
      have v2 : |d - y| ≤ 1 := by
        have := (hw' ▸ hp' : Valid _).right_of_append
        exact (List.isChain_cons_cons.1 this).1
      rw [not_le, lt_abs] at hx hy
      rw [abs_le] at v1 v2
      have h2 : (x = 2 * c - d ∧ y = 2 * d - c) := by
        rcases (abs_eq zero_le_one).1 h1 with h | h <;> omega
      have h1'' := (abs_eq zero_le_one).1 h1
      have h3 := h x y (by rw [ne_eq, abs_eq zero_le_one]; omega)
      rw [hw, hw'] at h3
      have hcx : ¬(c = x ∨ c = y) := by omega
      have hdx : ¬(d = x ∨ d = y) := by omega
      simp [List.filter_append, hcx, hdx] at h3
      omega

/-! ### Configurations and words -/

variable {L : ℕ}

/-- The values of the field at the positions `1, …, L`. -/
def word (s : Fin L → SignType) : List ℤ := (List.range L).map fun i ↦ field s (i + 1)

theorem zero_cons_word (s : Fin L → SignType) : 0 :: word s = fieldList s ++ [field s L] := by
  have h1 : (List.range (L + 1)).map (field s) = 0 :: word s := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [← h1, List.range_succ, List.map_append]
  rfl

theorem word_getElem? (s : Fin L → SignType) {i : ℕ} (hi : i < L) :
    (word s)[i]? = some (field s (i + 1)) := by
  simp [word, hi]

theorem valid_word (s : Fin L → SignType) : Valid (0 :: word s) := by
  have h1 : (List.range (L + 1)).map (field s) = 0 :: word s := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [← h1, Valid, List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_map, List.getElem_range, field_succ]
  have := charge_mem s i
  rw [abs_le]
  omega

theorem field_eq_of_word {s : Fin L → SignType} {p : List ℤ} (h : word s = p) {i : ℕ} {a : ℤ}
    (hi : i < L) (ha : p[i]? = some a) : field s (i + 1) = a := by
  rw [← h, word_getElem? s hi] at ha
  exact Option.some.inj ha

/-- Every admissible word belongs to a configuration. -/
theorem exists_word_eq {p : List ℤ} (hp : p.length = L) (hv : Valid (0 :: p)) :
    ∃ s : Fin L → SignType, word s = p := by
  let g (i : ℕ) : ℤ := (0 :: p).getD i 0
  have hg : ∀ i < L, |g i - g (i + 1)| ≤ 1 := by
    intro i hi
    have h1 := List.isChain_iff_getElem.1 hv i (by simp; omega)
    simpa [g, List.getD_eq_getElem?_getD, hp, hi, Nat.lt_succ_of_lt hi] using h1
  let s : Fin L → SignType := fun j ↦ SignType.sign (g (j + 1) - g j)
  have hc : ∀ i < L, charge s i = g (i + 1) - g i := by
    intro i hi
    simp only [charge, hi, dite_true, s]
    have h2 := abs_le.1 (hg i hi)
    have h3 : g (i + 1) - g i = -1 ∨ g (i + 1) - g i = 0 ∨ g (i + 1) - g i = 1 := by omega
    rcases h3 with h | h | h <;> rw [h] <;> decide
  have hf : ∀ i ≤ L, field s i = g i := by
    intro i hi
    induction i with
    | zero => simp [field, g]
    | succ i ih => rw [field_succ, ih (by omega), hc i (by omega)]; ring
  refine ⟨s, List.ext_getElem (by simp [word, hp]) fun i h1 h2 ↦ ?_⟩
  have hi : i < L := hp ▸ h2
  simp only [word, List.getElem_map, List.getElem_range]
  rw [hf (i + 1) hi]
  simp [g, List.getD_eq_getElem?_getD, h2]

/-- An exchange of two neighbouring values is a move. -/
theorem move_of_swap {s t : Fin L → SignType} (h : Swap 0 (word s) (word t)) : Move s t := by
  obtain ⟨-, -, A, x, y, B, hB, hs, ht⟩ := h
  have hlen := congrArg List.length hs
  simp only [word, List.length_map, List.length_range, List.length_append, List.length_cons] at hlen
  have hB' := List.length_pos_iff.2 hB
  have hi : A.length + 2 < L := by omega
  have s1 := field_eq_of_word hs (i := A.length) (a := x) (by omega) (by simp)
  have s2 := field_eq_of_word hs (i := A.length + 1) (a := y) (by omega) (by simp)
  have t1 := field_eq_of_word ht (i := A.length) (a := y) (by omega) (by simp)
  have t2 := field_eq_of_word ht (i := A.length + 1) (a := x) (by omega) (by simp)
  have hout : ∀ j ≤ L, j ≠ A.length + 1 → j ≠ A.length + 2 → field t j = field s j := by
    intro j hj h1 h2
    rcases j with _ | j
    · simp [field]
    have h3 : (word t)[j]? = (word s)[j]? := by
      rw [hs, ht]
      rcases Nat.lt_or_ge j A.length with h | h
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
      · obtain ⟨k, rfl⟩ : ∃ k, j = A.length + (k + 2) := ⟨j - A.length - 2, by omega⟩
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left]
        rfl
    rw [word_getElem? t (by omega), word_getElem? s (by omega)] at h3
    exact Option.some.inj h3
  have hch (u : Fin L → SignType) (j : ℕ) : charge u j = field u (j + 1) - field u j := by
    rw [field_succ]; ring
  have h0 := hout A.length (by omega) (by omega) (by omega)
  have h3 := hout (A.length + 3) (by omega) (by omega) (by omega)
  refine ⟨A.length, hi, fun j h1 h2 h4 ↦ ?_, ?_, ?_⟩
  · by_cases hj : j < L
    · rw [hch, hch, hout j hj.le (by omega) (by omega), hout (j + 1) hj (by omega) (by omega)]
    · simp [charge, hj]
  · rw [hch t, hch t, hch t, hch s, hch s, hch s, h0, h3]; ring
  · rw [hch t, hch t, hch t, hch s, hch s, hch s, h0, h3, s1, s2, t1, t2]; ring

theorem reflTransGen_move_of_word {p q : List ℤ} (h : ReflTransGen (Swap 0) p q) :
    ∀ s t : Fin L → SignType, word s = p → word t = q → ReflTransGen Move s t := by
  induction h with
  | refl =>
    intro s t hs ht
    have h1 : s = t := by
      refine eq_of_field_eq fun i hi ↦ ?_
      rcases i with _ | i
      · simp [field]
      · have h2 := word_getElem? s (i := i) hi
        rw [hs, ← ht, word_getElem? t hi] at h2
        exact (Option.some.inj h2).symm
    rw [h1]
  | @tail p' q h1 h2 ih =>
    intro s t hs ht
    have hlen : p'.length = L := by
      obtain ⟨-, -, A, x, y, B, -, rfl, rfl⟩ := h2
      have := congrArg List.length ht
      simpa [word] using this.symm
    obtain ⟨u, hu⟩ := exists_word_eq hlen h2.1
    exact (ih s u hs hu).tail (move_of_swap (by rw [hu, ht]; exact h2))

/-! ### The classification -/

theorem Move.sameOrders {s t : Fin L → SignType} (h : Move s t) :
    SameOrders (fieldList s) (fieldList t) := by
  rcases h.field_eq with rfl | ⟨i, hi, hd, h1, h2, h3⟩
  · exact fun _ _ _ ↦ rfl
  have ha : (List.range (i + 1)).map (field t) = (List.range (i + 1)).map (field s) :=
    List.map_congr_left fun j hj ↦ by
      have := List.mem_range.1 hj
      exact h3 j (by omega) (by omega)
  have hb : (List.range' (i + 3) (L - (i + 3))).map (field t) =
      (List.range' (i + 3) (L - (i + 3))).map (field s) :=
    List.map_congr_left fun j hj ↦ by
      have := List.mem_range'_1.1 hj
      exact h3 j (by omega) (by omega)
  rw [fieldList_eq s hi, fieldList_eq t hi, ha, hb, h1, h2]
  refine sameOrders_swap ?_ _ _
  rcases hd with hd | hd <;> rw [hd] <;> simp

/-- **The fragments**: two configurations are connected if and only if they have the same total
charge and the same order of every two values of the field that do not differ by exactly one. -/
theorem mem_fragment_iff {s t : Fin L → SignType} :
    t ∈ fragment s ↔ field t L = field s L ∧ SameOrders (fieldList s) (fieldList t) := by
  refine ⟨fun h ↦ ⟨(conserved h).2.2, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · induction (show ReflTransGen Move s t from h) with
    | refl => exact fun _ _ _ ↦ rfl
    | tail h3 h4 ih => exact (ih h3).trans h4.sameOrders
  · have h3 : SameOrders (0 :: word s) (0 :: word t) := by
      intro a b hab
      rw [zero_cons_word, zero_cons_word, List.filter_append, List.filter_append, h2 a b hab, h1]
    have h4 : (word s).getLast? = (word t).getLast? := by
      rcases L with _ | n
      · rfl
      · simp [word, List.range_succ, h1]
    exact reflTransGen_move_of_word (connected_of_sameOrders L 0 _ _ (by simp [word])
      (valid_word s) (valid_word t) h3.of_cons h4) s t rfl rfl

end LGT.DipoleChain
