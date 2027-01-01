/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RydbergChain.Count
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Nat.Choose.Sum

/-!
# The dimensions of the fragments

A fragment of the constrained Rydberg chain with `n` clusters of charges and `k` further pairs of
atoms has `binom (k + 2 (n - 1)) k` configurations (`Fragment.dim_eq`): the pairs are distributed
over the `n` clusters and the `n - 1` vacua between them. This is the formula for
`dim(N_a, N_q, N_0)` of arXiv:2505.18143v1, `main.tex`, lines 710-719.

`fills p k` is the set of the lists of runs with the pattern `p` and `k` further pairs.
-/

open Finset

namespace LGT.RydbergChain

variable {N : ℕ}

/-- Put `i` pairs of the vacuum in front of a list of runs. -/
def gaps (B : ℕ → Finset (List ℕ)) (k : ℕ) : Finset (List ℕ) :=
  (antidiagonal k).biUnion fun x ↦ (B x.2).image (List.replicate x.1 1 ++ ·)

/-- Put a cluster, enlarged by `i` pairs, in front of a list of runs. -/
def starts (c : Bool) (B : ℕ → Finset (List ℕ)) (k : ℕ) : Finset (List ℕ) :=
  (antidiagonal k).biUnion fun x ↦ (B x.2).image ((minRun c + 2 * x.1) :: ·)

/-- The lists of runs with a given pattern of net charges and `k` pairs in excess of the shortest
such list. -/
def fills : List Bool → ℕ → Finset (List ℕ)
  | [], k => if k = 0 then {[]} else ∅
  | [c], k => {[minRun c + 2 * k]}
  | c :: d :: p, k => starts c (gaps (fills (d :: p))) k

theorem mem_gaps {B : ℕ → Finset (List ℕ)} {k : ℕ} {l : List ℕ} :
    l ∈ gaps B k ↔ ∃ i j, i + j = k ∧ ∃ l' ∈ B j, l = List.replicate i 1 ++ l' := by
  simp [gaps, eq_comm]

theorem mem_starts {c : Bool} {B : ℕ → Finset (List ℕ)} {k : ℕ} {l : List ℕ} :
    l ∈ starts c B k ↔ ∃ i j, i + j = k ∧ ∃ l' ∈ B j, l = (minRun c + 2 * i) :: l' := by
  simp [starts, eq_comm]

theorem pattern_replicate_append (i : ℕ) (l : List ℕ) :
    pattern (List.replicate i 1 ++ l) = pattern l := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ, List.cons_append, pattern_one_cons, ih]

theorem runLength_replicate_append (i : ℕ) (l : List ℕ) :
    runLength (List.replicate i 1 ++ l) = 2 * i + runLength l := by
  simp [runLength]; ring

theorem exists_eq_replicate_append (l : List ℕ) (hl : ∀ m ∈ l, 1 ≤ m) :
    ∃ i l', l = List.replicate i 1 ++ l' ∧ ∀ m ∈ l'.head?, 2 ≤ m := by
  induction l with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons m l ih =>
    rcases (hl m (by simp)).eq_or_lt with rfl | hm
    · obtain ⟨i, l', rfl, h⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      exact ⟨i + 1, l', by simp [List.replicate_succ], h⟩
    · exact ⟨0, m :: l, rfl, by simpa using Nat.succ_le_of_lt hm⟩

theorem IsRunList.eq_nil_of_pattern {l : List ℕ} (h : ∀ m ∈ l.getLast?, 2 ≤ m)
    (hp : pattern l = []) : l = [] := by
  rcases List.eq_nil_or_concat' l with rfl | ⟨l, m, rfl⟩
  · rfl
  · have hm : 2 ≤ m := h m (by simp)
    simp [pattern_cons hm] at hp

theorem isRunList_cons_iff {m : ℕ} {l : List ℕ} : IsRunList (m :: l) ↔
    2 ≤ m ∧ (∀ x ∈ l, 1 ≤ x) ∧ ∀ x ∈ l.getLast?, 2 ≤ x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2 m (by simp), fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx), ?_⟩
    rcases eq_or_ne l [] with rfl | h
    · simp
    · rwa [List.getLast?_cons_of_ne_nil h] at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx ↦ ?_, by simpa using h1, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h2 x hx
    · rcases eq_or_ne l [] with rfl | h
      · simpa using h1
      · rwa [List.getLast?_cons_of_ne_nil h]

theorem mem_fills {p : List Bool} {k : ℕ} {l : List ℕ} :
    l ∈ fills p k ↔ IsRunList l ∧ pattern l = p ∧ runLength l = weight p + 2 * k := by
  induction p generalizing k l with
  | nil =>
    constructor
    · intro h
      by_cases hk : k = 0
      · obtain rfl : l = [] := by simpa [fills, hk] using h
        exact ⟨⟨by simp, by simp, by simp⟩, rfl, by simp [hk]⟩
      · simp [fills, hk] at h
    · rintro ⟨hl, hp, hN⟩
      obtain rfl := IsRunList.eq_nil_of_pattern hl.two_le_last hp
      have hk : k = 0 := by simpa using hN.symm
      simp [fills, hk]
  | cons c p ih =>
    have hc := two_le_minRun c
    have hpat (i : ℕ) (l : List ℕ) : pattern ((minRun c + 2 * i) :: l) = c :: pattern l := by
      rw [pattern_cons (by omega), Nat.add_mul_mod_self_left, minRun_mod_two]
    have hrun {l : List ℕ} (hl : IsRunList l) (hp : pattern l = c :: p) :
        ∃ i l', l = (minRun c + 2 * i) :: l' ∧ pattern l' = p := by
      cases l with
      | nil => simp at hp
      | cons m l =>
        have hm := (isRunList_cons_iff.1 hl).1
        rw [pattern_cons hm, List.cons.injEq] at hp
        obtain ⟨i, hi⟩ := exists_eq_minRun_add hm
        rw [hp.1] at hi
        exact ⟨i, l, by rw [hi], hp.2⟩
    cases p with
    | nil =>
      constructor
      · intro h
        obtain rfl : l = [minRun c + 2 * k] := by simpa [fills] using h
        refine ⟨isRunList_cons_iff.2 ⟨by omega, by simp, by simp⟩, hpat k [], ?_⟩
        simp only [runLength_cons, runLength_nil, weight_cons, weight_nil]
        ring
      · rintro ⟨hl, hp, hN⟩
        obtain ⟨i, l', rfl, hp'⟩ := hrun hl hp
        obtain rfl := IsRunList.eq_nil_of_pattern (isRunList_cons_iff.1 hl).2.2 hp'
        simp only [runLength_cons, runLength_nil, weight_cons, weight_nil] at hN
        obtain rfl : i = k := by omega
        simp [fills]
    | cons d p =>
      rw [fills, mem_starts]
      constructor
      · rintro ⟨i, j, rfl, l', hl', rfl⟩
        obtain ⟨a, b, rfl, l, hl, rfl⟩ := mem_gaps.1 hl'
        obtain ⟨h1, h2, h3⟩ := ih.1 hl
        have hne : l ≠ [] := by rintro rfl; simp at h2
        refine ⟨isRunList_cons_iff.2 ⟨by omega, ?_, ?_⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · rw [List.eq_of_mem_replicate hx]
          · exact h1.one_le x hx
        · rw [List.getLast?_append_of_ne_nil _ hne]
          exact h1.two_le_last
        · rw [hpat, pattern_replicate_append, h2]
        · rw [runLength_cons, runLength_replicate_append, h3, weight_cons c]
          ring
      · rintro ⟨hl, hp, hN⟩
        obtain ⟨i, l', rfl, hp'⟩ := hrun hl hp
        obtain ⟨-, h1, h2⟩ := isRunList_cons_iff.1 hl
        obtain ⟨a, l, rfl, h3⟩ := exists_eq_replicate_append l' h1
        rw [pattern_replicate_append] at hp'
        have hne : l ≠ [] := by rintro rfl; simp at hp'
        have h1' : ∀ x ∈ l, 1 ≤ x := fun x hx ↦ h1 x (List.mem_append_right _ hx)
        obtain ⟨b, hb⟩ := exists_runLength_eq h1'
        rw [hp'] at hb
        rw [runLength_cons, runLength_replicate_append, ← hb, weight_cons c] at hN
        refine ⟨i, a + b, by omega, _, mem_gaps.2 ⟨a, b, rfl, l, ih.2 ⟨⟨h1', h3, ?_⟩, hp',
          hb.symm⟩, rfl⟩, rfl⟩
        rwa [List.getLast?_append_of_ne_nil _ hne] at h2

theorem replicate_append_inj {i i' : ℕ} {l l' : List ℕ} (hl : ∀ m ∈ l.head?, 2 ≤ m)
    (hl' : ∀ m ∈ l'.head?, 2 ≤ m)
    (h : List.replicate i 1 ++ l = List.replicate i' 1 ++ l') : i = i' := by
  induction i generalizing i' with
  | zero =>
    cases i' with
    | zero => rfl
    | succ i' =>
      have := hl 1 (by simp only [List.replicate_zero, List.nil_append] at h; simp [h,
        List.replicate_succ])
      omega
  | succ i ih =>
    cases i' with
    | zero =>
      have := hl' 1 (by simp only [List.replicate_zero, List.nil_append] at h; simp [← h,
        List.replicate_succ])
      omega
    | succ i' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      rw [ih h]

theorem card_starts (c : Bool) (B : ℕ → Finset (List ℕ)) (k : ℕ) :
    (starts c B k).card = ∑ x ∈ antidiagonal k, (B x.2).card := by
  rw [starts, card_biUnion]
  · exact sum_congr rfl fun x _ ↦ card_image_of_injective _ List.cons_injective
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨a, _, rfl⟩ := mem_image.1 hl
    obtain ⟨b, _, h⟩ := mem_image.1 hl'
    have h1 := (List.cons.inj h).1
    replace hx := mem_antidiagonal.1 hx
    replace hx' := mem_antidiagonal.1 hx'
    simp only at h1 hx hx'
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))

theorem card_gaps (p : List Bool) (k : ℕ) :
    (gaps (fills p) k).card = ∑ x ∈ antidiagonal k, (fills p x.2).card := by
  rw [gaps, card_biUnion]
  · exact sum_congr rfl fun x _ ↦ card_image_of_injective _ (List.append_right_injective _)
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
    obtain ⟨b, hb, h⟩ := mem_image.1 hl'
    obtain ⟨ha, -⟩ := mem_fills.1 ha
    obtain ⟨hb, -⟩ := mem_fills.1 hb
    have h1 := replicate_append_inj hb.two_le_head ha.two_le_head h
    replace hx := mem_antidiagonal.1 hx
    replace hx' := mem_antidiagonal.1 hx'
    simp only at h1 hx hx'
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))

theorem sum_antidiagonal_choose (d k : ℕ) :
    ∑ x ∈ antidiagonal k, (d + x.2).choose d = (d + 1 + k).choose (d + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.Nat.sum_antidiagonal_succ, ih, show d + 1 + (k + 1) = d + (k + 1) + 1 by ring,
      Nat.choose_succ_succ, show d + 1 + k = d + (k + 1) by ring]

/-- The number of ways to distribute `k` pairs over the clusters and the vacua between them. -/
theorem card_fills (c : Bool) (p : List Bool) (k : ℕ) :
    (fills (c :: p) k).card = (2 * p.length + k).choose (2 * p.length) := by
  induction p generalizing c k with
  | nil => simp [fills]
  | cons d p ih =>
    rw [fills, card_starts]
    simp only [card_gaps, ih, sum_antidiagonal_choose, List.length_cons]
    rfl

/-- The configurations in a fragment are the lists of runs with its pattern. -/
theorem Fragment.dim_eq_card_fills (F : Fragment N) {k : ℕ}
    (hk : weight (fragmentEquiv N F) + 2 * k = N + 5) :
    F.dim = (fills (fragmentEquiv N F) k).card := by
  have hmem (c : Config N) : c ∈ F.supp ↔ runs c ∈ fills (fragmentEquiv N F) k := by
    rw [mem_fills, hk, SimpleGraph.ConnectedComponent.mem_supp_iff,
      ← (fragmentEquiv N).injective.eq_iff, Subtype.ext_iff, fragmentEquiv_mk]
    exact ⟨fun h ↦ ⟨isRunList_runs c, h, runLength_runs c⟩, fun h ↦ h.2.1⟩
  have himg : runs '' F.supp = (fills (fragmentEquiv N F) k : Set (List ℕ)) := by
    ext l
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (hmem c).1 hc
    · intro hl
      obtain ⟨h1, -, h3⟩ := mem_fills.1 (Finset.mem_coe.1 hl)
      obtain ⟨c, rfl⟩ := exists_config h1 (h3.trans hk)
      exact ⟨c, (hmem c).2 hl, rfl⟩
  rw [Fragment.dim, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ runs_injective, himg,
    Set.ncard_coe_finset]

/-- The dimension of a fragment with `n` clusters and `k` pairs in excess is
`binom (k + 2 (n - 1)) k`. -/
theorem Fragment.dim_eq (F : Fragment N) {k : ℕ}
    (hk : weight (fragmentEquiv N F) + 2 * k = N + 5) :
    F.dim = (2 * ((fragmentEquiv N F : List Bool).length - 1) + k).choose
      (2 * ((fragmentEquiv N F : List Bool).length - 1)) := by
  rw [F.dim_eq_card_fills hk]
  obtain ⟨h0, -⟩ := mem_patterns.1 (fragmentEquiv N F).property
  obtain ⟨c, p, h⟩ := List.exists_cons_of_ne_nil h0
  rw [h, card_fills, List.length_cons, Nat.add_sub_cancel]

end LGT.RydbergChain
