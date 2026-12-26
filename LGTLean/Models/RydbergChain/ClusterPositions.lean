/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RydbergChain.BlockMoments
import LGTLean.Models.RydbergChain.StrongFragmentation
import Mathlib.Data.Set.Finite.List

/-!
# The positions of the clusters: splitting off the first block

`clusterStart l k` is the number of atoms before the cluster with the index `k`, for a configuration
given by its list `l` of runs. A configuration with more than `k + 1` clusters is a block, that is,
a cluster with the vacuum behind it, followed by a shorter configuration with more than `k`
clusters. So sums over configurations of functions of `clusterStart` satisfy a recursion in `k`
(`sum_longRunLists_succ`). The number of configurations with `T` atoms, times `φ^{-T}`, lies between
two positive constants for `T ≥ 3` (`mul_card_runLists_le`, `le_mul_card_runLists`). -/

open Finset
open scoped goldenRatio

namespace LGT.RydbergChain

variable {N : ℕ}

/-- The number of atoms before the cluster with the index `k`, for a list of runs. -/
def clusterStart : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: l, 0 => if 2 ≤ m then 0 else m + 1 + clusterStart l 0
  | m :: l, k + 1 => m + 1 + clusterStart l (if 2 ≤ m then k else k + 1)

theorem clusterStart_one_cons (l : List ℕ) (k : ℕ) :
    clusterStart (1 :: l) k = 2 + clusterStart l k := by
  cases k <;> simp [clusterStart]

theorem clusterStart_replicate_append (v : ℕ) (l : List ℕ) (k : ℕ) :
    clusterStart (List.replicate v 1 ++ l) k = 2 * v + clusterStart l k := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.replicate_succ, List.cons_append]
    rw [clusterStart_one_cons, ih]
    ring

/-- The lists of runs of the configurations with `T` atoms, with the padding and the final excited
atom included. -/
noncomputable def runLists (T : ℕ) : Finset (List ℕ) :=
  (show {l : List ℕ | l ≠ [] ∧ IsRunList l ∧ runLength l = T}.Finite from
    Set.Finite.of_finite_image ((List.finite_length_eq Bool T).subset (by
      rintro _ ⟨l, hl, rfl⟩
      exact (length_decode l).trans hl.2.2)) decode_injective.injOn).toFinset

theorem mem_runLists {T : ℕ} {l : List ℕ} :
    l ∈ runLists T ↔ l ≠ [] ∧ IsRunList l ∧ runLength l = T := by
  simp [runLists]

/-- The lists of runs with more than `k` clusters. -/
noncomputable def longRunLists (k T : ℕ) : Finset (List ℕ) :=
  {l ∈ runLists T | k < (pattern l).length}

theorem mem_longRunLists {k T : ℕ} {l : List ℕ} :
    l ∈ longRunLists k T ↔ l ≠ [] ∧ IsRunList l ∧ runLength l = T ∧ k < (pattern l).length := by
  simp [longRunLists, mem_runLists, and_assoc]

theorem longRunLists_zero (T : ℕ) : longRunLists 0 T = runLists T := by
  ext l
  rw [mem_longRunLists, mem_runLists]
  constructor
  · rintro ⟨h0, h1, h2, -⟩
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, h2, ?_⟩
    obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
    simp [pattern_cons (isRunList_cons_iff.1 h1).1]

theorem clusterStart_zero {T : ℕ} {l : List ℕ} (hl : l ∈ runLists T) : clusterStart l 0 = 0 := by
  obtain ⟨h0, h1, -⟩ := mem_runLists.1 hl
  obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  simp [clusterStart, (isRunList_cons_iff.1 h1).1]

/-- The number of atoms of a block: a cluster of `p.1 + 2` atoms, `p.2` further runs of one atom,
and the excited atoms after each run. -/
def blockLength (p : ℕ × ℕ) : ℕ := p.1 + 3 + 2 * p.2

/-- Split off the first block. -/
theorem sum_longRunLists_succ (k T : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ longRunLists (k + 1) T, f (clusterStart l (k + 1)) =
      ∑ p ∈ range T ×ˢ range T, ∑ l ∈ longRunLists k (T - blockLength p),
        f (blockLength p + clusterStart l k) := by
  rw [Finset.sum_sigma']
  symm
  have hhead {l : List ℕ} (hl : IsRunList l) : ∀ m ∈ l.head?, 2 ≤ m := hl.two_le_head
  refine Finset.sum_bij (fun x _ ↦ (x.1.1 + 2) :: (List.replicate x.1.2 1 ++ x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨p, l⟩ hx
    obtain ⟨-, hl⟩ := mem_sigma.1 hx
    obtain ⟨h0, h1, h2, h3⟩ := mem_longRunLists.1 hl
    have hpos : 1 ≤ runLength l := by
      obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
      rw [runLength_cons]; omega
    dsimp only at h2 h3 ⊢
    refine mem_longRunLists.2 ⟨List.cons_ne_nil _ _, isRunList_cons_iff.2 ⟨by omega, ?_, ?_⟩,
      ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]
      · exact h1.one_le x hx
    · rw [List.getLast?_append_of_ne_nil _ h0]
      exact h1.two_le_last
    · rw [runLength_cons, runLength_replicate_append, h2]
      rw [h2] at hpos
      unfold blockLength at *
      omega
    · rw [pattern_cons (by omega), pattern_replicate_append, List.length_cons]
      omega
  · rintro ⟨⟨a, v⟩, l⟩ hx ⟨⟨a', v'⟩, l'⟩ hx' h
    obtain ⟨-, h1, -⟩ := mem_longRunLists.1 (mem_sigma.1 hx).2
    obtain ⟨-, h1', -⟩ := mem_longRunLists.1 (mem_sigma.1 hx').2
    simp only [List.cons.injEq, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := replicate_append_inj (hhead h1) (hhead h1') h
    rw [List.append_right_injective _ h]
  · intro l hl
    obtain ⟨h0, h1, h2, h3⟩ := mem_longRunLists.1 hl
    obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨hm, h4, h5⟩ := isRunList_cons_iff.1 h1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨v, l, rfl, h6⟩ := exists_eq_replicate_append l h4
    rw [pattern_cons hm, pattern_replicate_append, List.length_cons] at h3
    have hne : l ≠ [] := by rintro rfl; simp at h3
    rw [List.getLast?_append_of_ne_nil _ hne] at h5
    rw [runLength_cons, runLength_replicate_append] at h2
    refine ⟨⟨(a, v), l⟩, mem_sigma.2 ⟨?_, mem_longRunLists.2 ⟨hne,
      ⟨fun x hx ↦ h4 x (List.mem_append_right _ hx), h6, h5⟩, ?_, Nat.lt_of_succ_lt_succ h3⟩⟩, rfl⟩
    · simp only [mem_product, mem_range]
      omega
    · simp only [blockLength]
      omega
  · rintro ⟨⟨a, v⟩, l⟩ _
    congr 1
    simp only [clusterStart, clusterStart_replicate_append, blockLength]
    simp
    ring

/-! ### The number of configurations -/

theorem runLists_eq_empty {T : ℕ} (hT : T < 3) : runLists T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨h0, h1, h2⟩ := mem_runLists.1 hl
  obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  have := (isRunList_cons_iff.1 h1).1
  rw [runLength_cons] at h2
  omega

theorem runLists_eq_singleton {m : ℕ} (hm : 2 ≤ m) (hm' : m < 4) : runLists (m + 1) = {[m]} := by
  ext l
  rw [mem_runLists, mem_singleton]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨hx, -, h5⟩ := isRunList_cons_iff.1 h1
    rcases List.eq_nil_or_concat' l with rfl | ⟨l, y, rfl⟩
    · simp only [runLength_cons, runLength_nil] at h2
      rw [show x = m by omega]
    · have := h5 y (by simp)
      simp only [runLength_cons, runLength_append, runLength_nil] at h2
      omega
  · rintro rfl
    exact ⟨by simp, isRunList_cons_iff.2 ⟨hm, by simp, by simp⟩, by simp⟩

/-- The configurations of `N` atoms are the lists of runs with the length `N + 5`. -/
theorem image_runs_univ (N : ℕ) : runs '' (Set.univ : Set (Config N)) = runLists (N + 5) := by
  ext l
  rw [mem_coe, mem_runLists]
  constructor
  · rintro ⟨c, -, rfl⟩
    refine ⟨?_, isRunList_runs c, runLength_runs c⟩
    intro h
    have := runLength_runs c
    simp [h] at this
  · rintro ⟨-, h1, h2⟩
    obtain ⟨c, hc⟩ := exists_config h1 h2
    exact ⟨c, trivial, hc⟩

theorem card_runLists (N : ℕ) : (runLists (N + 5)).card = Nat.fib (N + 2) := by
  rw [← card_config, ← Set.ncard_coe_finset, ← image_runs_univ,
    Set.ncard_image_of_injective _ runs_injective, Set.ncard_univ]

theorem golden_inv_mul (n : ℕ) : φ⁻¹ ^ n * φ ^ n = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]

theorem fib_le_goldenRatio_pow (N : ℕ) : (Nat.fib (N + 2) : ℝ) ≤ φ ^ (N + 1) := by
  have h := Real.goldenRatio_mul_fib_succ_add_fib (N + 1)
  have h0 : (0 : ℝ) ≤ Nat.fib (N + 1) := Nat.cast_nonneg _
  have h1 : φ * Nat.fib (N + 2) ≤ φ * φ ^ (N + 1) := by
    rw [← pow_succ', ← h]; linarith
  exact le_of_mul_le_mul_left h1 Real.goldenRatio_pos

theorem mul_card_runLists_le (T : ℕ) : φ⁻¹ ^ T * (runLists T).card ≤ 1 := by
  have h0 := golden_inv_pos
  have h1 := golden_inv_lt_one
  rcases lt_or_ge T 3 with h | h
  · simp [runLists_eq_empty h]
  · rcases lt_or_ge T 5 with h' | h'
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ T by omega)
      rw [runLists_eq_singleton (by omega) (by omega), card_singleton, Nat.cast_one, mul_one]
      exact pow_le_one₀ h0.le h1.le
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h'
      rw [card_runLists]
      calc φ⁻¹ ^ (N + 5) * (Nat.fib (N + 2) : ℝ) ≤ φ⁻¹ ^ (N + 5) * φ ^ (N + 1) := by
            gcongr; exact fib_le_goldenRatio_pow N
        _ = φ⁻¹ ^ 4 * (φ⁻¹ ^ (N + 1) * φ ^ (N + 1)) := by ring
        _ ≤ 1 := by rw [golden_inv_mul, mul_one]; exact pow_le_one₀ h0.le h1.le

theorem le_mul_card_runLists {T : ℕ} (hT : 3 ≤ T) : φ⁻¹ ^ 5 ≤ φ⁻¹ ^ T * (runLists T).card := by
  have h0 := golden_inv_pos
  have h1 := golden_inv_lt_one
  rcases lt_or_ge T 5 with h' | h'
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ T by omega)
    rw [runLists_eq_singleton (by omega) (by omega), card_singleton, Nat.cast_one, mul_one]
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h'
    rw [card_runLists]
    calc φ⁻¹ ^ 5 = φ⁻¹ ^ (N + 5) * φ ^ N := by
          rw [pow_add, mul_right_comm, golden_inv_mul, one_mul]
      _ ≤ φ⁻¹ ^ (N + 5) * (Nat.fib (N + 2) : ℝ) := by
          gcongr; exact goldenRatio_pow_le_fib N

end LGT.RydbergChain
