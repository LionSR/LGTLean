/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Entropy.RegionEntropyInequalities

/-!
# The chain rule averaged over rotated color orders, for sites of different dimensions

`ManyBody.regionEntropy_biUnion_le_rotations` of QICLean bounds the entropy of a union of disjoint
regions by the sum of their entropies with a discount for the regions that have a buffer of other
colors. It is stated for sites in the plane with the same number `q` of states. The proof uses
neither. Here is the same statement, with the proof of QICLean, for any finite set of sites and
`q v` states at the site `v` (`LGT.SubvolumeLaw.regionEntropy_biUnion_le_rotations`).

The generalization belongs in QICLean, where it replaces the statement for equal dimensions; the
file is then deleted.
-/

noncomputable section

namespace LGT

namespace SubvolumeLaw

open ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {q : V → ℕ}

/-- **The chain rule averaged over rotated color orders.** Let `Ω` be a unit vector, `X_i`
pairwise disjoint regions, and `col i < N` colors. Suppose every `i ∈ good` has a buffer `T_i`
contained in the union of the regions of the other colors, with
`S(X_i | T_i) ≤ S(X_i)/2 + β`. Then
`S(⋃ X_i) ≤ ∑_i S(X_i) - (1/(2N)) ∑_{i ∈ good} S(X_i) + |good| β / N`. -/
theorem regionEntropy_biUnion_le_rotations (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))) (hΩ : ‖Ω‖ = 1)
    {ι : Type*}
    [Fintype ι] (Xs : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (Xs i) (Xs j)) {N : ℕ} (col : ι → ℕ)
    (hcol : ∀ i, col i < N) (good : Finset ι) (T : ι → Finset V) (β : ℝ)
    (hT : ∀ i ∈ good, T i ⊆ (Finset.univ.filter fun j ↦ col j ≠ col i).biUnion Xs)
    (hbuf : ∀ i ∈ good, ManyBody.regionEntropy Ω (Xs i ∪ T i) - ManyBody.regionEntropy Ω (T i) ≤
      ManyBody.regionEntropy Ω (Xs i) / 2 + β) :
    ManyBody.regionEntropy Ω (Finset.univ.biUnion Xs) ≤
      ∑ i, ManyBody.regionEntropy Ω (Xs i) -
        (∑ i ∈ good, ManyBody.regionEntropy Ω (Xs i)) / (2 * N) + good.card * β / N := by
  classical
  -- `N > 0` unless the index set is empty
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain rfl : good = ∅ := Finset.eq_empty_of_isEmpty good
    simp [Finset.univ_eq_empty, ManyBody.regionEntropy_empty _ Ω hΩ]
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hcol (Classical.arbitrary ι))
  set S : Finset V → ℝ := ManyBody.regionEntropy Ω
  -- the key of the `k`-th rotation
  set e := Fintype.equivFin ι
  set κ : ℕ → ι → Lex (ℕ × ℕ) := fun k i ↦ toLex ((col i + k) % N, (e i : ℕ))
  have hκ : ∀ k, Function.Injective (κ k) := fun k i j h ↦ by
    have := congrArg (fun p : Lex (ℕ × ℕ) ↦ (ofLex p).2) h
    simp only [κ, ofLex_toLex] at this
    exact e.injective (Fin.ext this)
  set pre : ℕ → ι → Finset V := fun k i ↦
    (Finset.univ.filter fun j ↦ κ k j < κ k i).biUnion Xs
  set term : ℕ → ι → ℝ := fun k i ↦ S (Xs i ∪ pre k i) - S (pre k i)
  -- the chain rule for each rotation
  have hchain : ∀ k, S (Finset.univ.biUnion Xs) = ∑ i, term k i := by
    intro k
    let U (s : Finset ι) (i : ι) := (s.filter fun j ↦ κ k j < κ k i).biUnion Xs
    have H (s : Finset ι) : S (s.biUnion Xs) =
        ∑ i ∈ s, (S (Xs i ∪ U s i) - S (U s i)) := by
      induction s using Finset.induction_on_max_value (κ k) with
      | empty => simp [S, ManyBody.regionEntropy_empty _ Ω hΩ]
      | insert i s hi hmax ih =>
        have hlt : ∀ j ∈ s, κ k j < κ k i := fun j hj ↦
          lt_of_le_of_ne (hmax j hj) fun h ↦ hi (hκ k h ▸ hj)
        have hlast : U (insert i s) i = s.biUnion Xs := by
          unfold U
          rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_true_of_mem hlt]
        have hprev (j : ι) (hj : j ∈ s) : U (insert i s) j = U s j := by
          simp only [U, Finset.filter_insert, ite_eq_right (not_lt.mpr (hlt j hj).le)]
        rw [Finset.biUnion_insert, Finset.sum_insert hi, hlast,
          Finset.sum_congr rfl fun j hj ↦ by rw [hprev j hj], ← ih, sub_add_cancel]
    exact H Finset.univ
  -- disjointness from the predecessors
  have hpre : ∀ k i, Disjoint (Xs i) (pre k i) := fun k i ↦ by
    refine (Finset.disjoint_biUnion_right _ _ _).mpr fun j hj ↦ hdisj ?_
    rintro rfl
    simp at hj
  have hterm : ∀ k i, term k i ≤ S (Xs i) := fun k i ↦ by
    have := Entropy.regionEntropy_cond_anti (n := q) (hpre k i)
      (Finset.empty_subset (pre k i)) Ω
    simpa [term, S, ManyBody.regionEntropy_empty _ Ω hΩ] using this
  -- the good rotation of a good index
  have hgood : ∀ i ∈ good, term (N - 1 - col i) i ≤ S (Xs i) / 2 + β := by
    intro i hi
    set k := N - 1 - col i
    have hci := hcol i
    have hki : (col i + k) % N = N - 1 := by
      rw [show col i + k = N - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    have hsub : T i ⊆ pre k i := by
      refine (hT i hi).trans (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hcj := hcol j
      have hne : (col j + k) % N ≠ N - 1 := by
        intro h
        have h1 : (col j + k) % N = (col i + k) % N := by rw [h, hki]
        have := Nat.ModEq.add_right_cancel' k h1
        exact hj (by rwa [Nat.ModEq, Nat.mod_eq_of_lt hcj, Nat.mod_eq_of_lt hci] at this)
      have hlt : (col j + k) % N < N - 1 := by
        have := Nat.mod_lt (col j + k) hN; omega
      simp only [κ]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by rw [hki]; exact hlt))
    have hdisjT : Disjoint (Xs i) (pre k i) := hpre k i
    have := Entropy.regionEntropy_cond_anti (n := q) hdisjT hsub Ω
    exact this.trans (hbuf i hi)
  -- sum over the rotations
  have hsumk : (N : ℝ) * S (Finset.univ.biUnion Xs) =
      ∑ i, ∑ k ∈ Finset.range N, term k i := by
    calc (N : ℝ) * S (Finset.univ.biUnion Xs) =
          ∑ k ∈ Finset.range N, S (Finset.univ.biUnion Xs) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range N, ∑ i, term k i := Finset.sum_congr rfl fun k _ ↦ hchain k
      _ = _ := Finset.sum_comm
  have hbound : ∀ i, ∑ k ∈ Finset.range N, term k i ≤
      N * S (Xs i) - (if i ∈ good then S (Xs i) / 2 - β else 0) := by
    intro i
    by_cases hi : i ∈ good
    · rw [ite_eq_left hi]
      have hk : N - 1 - col i ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hk]
      have hrest : ∑ k ∈ (Finset.range N).erase (N - 1 - col i), term k i ≤
          ((N : ℝ) - 1) * S (Xs i) := by
        refine (Finset.sum_le_sum fun k _ ↦ hterm k i).trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
      have := hgood i hi
      linarith
    · rw [ite_eq_right hi, sub_zero]
      refine (Finset.sum_le_sum fun k _ ↦ hterm k i).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbound i
  rw [← hsumk, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div] at htot
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have key : S (Finset.univ.biUnion Xs) ≤ (N * ∑ i, S (Xs i) -
      (∑ i ∈ good, S (Xs i)) / 2 + good.card * β) / N := by
    rw [le_div_iff₀ hNpos]; linarith
  refine key.trans (le_of_eq ?_)
  field_simp

end SubvolumeLaw

end LGT

end
