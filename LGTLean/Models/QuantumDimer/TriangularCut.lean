/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DimerReflection
import LGTLean.Net.DimerStrip
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The boundary configuration without crossing dimers on a triangular cylinder

A half cylinder of the triangular lattice has `n` rows of circumference `L`; the vertex `(x, y)` is
joined to `(x + 1, y)`, `(x, y + 1)` and `(x + 1, y + 1)`, and the cylinder is cut above the row
`0`. Let `Z_n(S)` be the partition function of the dimer coverings without the vertices `S` of the
row `0`. Stéphan, Misguich and Pasquier, arXiv:1108.1699v2, lines 616–629, and Shou, Shah,
Lerner-Brecher, Aggarwal, Borodin and Galitski, arXiv:2601.15377v4, `supplement.tex`, lines 753–757,
use that the boundary configuration `S = ∅` is the most probable one; the second source remarks that
this is not proved.

This file proves `Z_n(S) ≤ Z_n(∅)` for the triangular lattice with equal weights, for every number
of rows and every circumference with an even number of vertices. More generally the weights are
arbitrary, except that the weight `a ≥ 1` in the row `0` is constant and the two kinds of edges
between the rows `0` and `1` have the same weight.

**Scope restriction (weights at the cut):** in the second source the edges between the last two rows
have the weights `α` and `1`, which are covered only for `α = 1`; in the first one they have the
weights `1` and `t`, which are covered for `t = 1`. See
`docs/paper-gaps/smp12_ssla26_dimer_cut_weights.tex`.

The proof removes two neighbouring monomers of the row `0`, by the recursion of
`LGTLean/Net/DimerStrip.lean`.

## Main results

* `LGT.QuantumDimer.Triangular.mul_cutPartition_le` — two neighbouring elements of `S` can be
  removed.
* `LGT.QuantumDimer.Triangular.cutPartition_le` — **`Z_n(S) ≤ Z_n(∅)`.**
-/

noncomputable section

namespace LGT

namespace QuantumDimer

namespace Triangular

attribute [local instance] Classical.propDecidable

variable {L : ℕ}

/-- The vertices: a column and a row. -/
abbrev Vertex (L : ℕ) : Type := ZMod L × ℕ

/-- The edges at the vertices of the rows `0, …, n - 1`. The first component is the kind of the
edge: along the row, vertical, or diagonal. The edges from the last row to the row `n` are not
used by the coverings below, which cover only vertices of the rows `0, …, n - 1`. -/
abbrev Edge (L n : ℕ) : Type := Fin 3 × ZMod L × Fin n

/-- The other end of an edge. -/
def target : Fin 3 → ZMod L → ℕ → Vertex L
  | 0, x, y => (x + 1, y)
  | 1, x, y => (x, y + 1)
  | 2, x, y => (x + 1, y + 1)

/-- The ends of an edge. -/
def ends (L n : ℕ) (e : Edge L n) : Set (Vertex L) :=
  {(e.2.1, e.2.2.val), target e.1 e.2.1 e.2.2.val}

/-- The vertices of the rows `0, …, n - 1` without the vertices `S` of the row `0`. -/
def remaining (n : ℕ) (S : Set (ZMod L)) : Set (Vertex L) :=
  {v | v.2 < n ∧ ¬ (v.2 = 0 ∧ v.1 ∈ S)}

/-- **The partition function `Z_n(S)`.** -/
def cutPartition [NeZero L] (n : ℕ) (w : Edge L n → ℝ) (S : Set (ZMod L)) : ℝ :=
  Dimer.partition (ends L n) w (remaining n S)

/-- The weights allowed here: nonnegative, equal to `a` along the row `0`, and equal to `b` on
all edges between the rows `0` and `1`. -/
structure Weights (n : ℕ) (w : Edge L n → ℝ) (a b : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  row : ∀ x (h : 0 < n), w (0, x, ⟨0, h⟩) = a
  vertical : ∀ x (h : 0 < n), w (1, x, ⟨0, h⟩) = b
  diagonal : ∀ x (h : 0 < n), w (2, x, ⟨0, h⟩) = b

/-! ### The expansion at a vertex of the row `0` -/

/-- The vertices of an arc of the row `0`. -/
def top (x₀ : ZMod L) (i : ℕ) : Vertex L := (x₀ + i, 0)

/-- The vertices of the row `1` below the arc. -/
def bottom (x₀ : ZMod L) (i : ℕ) : Vertex L := (x₀ + i, 1)

theorem top_injOn (x₀ : ZMod L) {i j : ℕ} (hi : i < L) (hj : j < L) (h : top x₀ i = top x₀ j) :
    i = j := by
  have h1 : (i : ZMod L) = j := add_left_cancel (congrArg Prod.fst h)
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h2

theorem top_mem_seg (x₀ : ZMod L) {i m n : ℕ} (hi : i < L) (hn : n ≤ L) :
    top x₀ i ∈ DimerStrip.seg (top x₀) m n ↔ m ≤ i ∧ i < n := by
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩
    obtain rfl := top_injOn x₀ (h2.trans_le hn) hi h3
    exact ⟨h1, h2⟩
  · intro h
    exact ⟨i, h, rfl⟩

theorem bottom_notMem_seg (x₀ : ZMod L) (i m n : ℕ) :
    bottom x₀ i ∉ DimerStrip.seg (top x₀) m n := by
  rintro ⟨j, -, h⟩
  exact zero_ne_one (congrArg Prod.snd h)

variable {n : ℕ} {w : Edge L n → ℝ} {a b : ℝ}

section Arc

variable {x₀ : ZMod L} {k N m : ℕ} {X : Set (Vertex L)}

theorem mem_top_seg_iff (hN : N ≤ L) {i j : ℕ} (hi : i < L) (hj : j ≤ i) :
    top x₀ i ∈ DimerStrip.seg (top x₀) j N ↔ i < N :=
  (top_mem_seg x₀ hi hN).trans (and_iff_right hj)

theorem union_diff_lower (hN : N ≤ L) (hm : m < N) (hX : top x₀ m ∉ X) (j : ℕ) :
    (X ∪ DimerStrip.seg (top x₀) m N) \ {top x₀ m, bottom x₀ j} =
      X \ {bottom x₀ j} ∪ DimerStrip.seg (top x₀) (m + 1) N := by
  ext v
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h | ⟨i, ⟨h1, h2⟩, rfl⟩, h3, h4⟩
    · exact Or.inl ⟨h, h4⟩
    · have h5 : i ≠ m := fun h ↦ h3 (h ▸ rfl)
      exact Or.inr ⟨i, ⟨by omega, h2⟩, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨Or.inl h1, fun h ↦ hX (h ▸ h1), h2⟩
    · refine ⟨Or.inr ⟨i, ⟨by omega, h2⟩, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := top_injOn x₀ (by omega) (by omega) h
        omega
      · exact zero_ne_one (congrArg Prod.snd h)

theorem union_diff_row (hN : N ≤ L) (hm : m + 1 < N) (hX : top x₀ m ∉ X)
    (hX' : top x₀ (m + 1) ∉ X) :
    (X ∪ DimerStrip.seg (top x₀) m N) \ {top x₀ m, top x₀ (m + 1)} =
      X ∪ DimerStrip.seg (top x₀) (m + 2) N := by
  ext v
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h | ⟨i, ⟨h1, h2⟩, rfl⟩, h3, h4⟩
    · exact Or.inl h
    · have h5 : i ≠ m := fun h ↦ h3 (h ▸ rfl)
      have h6 : i ≠ m + 1 := fun h ↦ h4 (h ▸ rfl)
      exact Or.inr ⟨i, ⟨by omega, h2⟩, rfl⟩
  · rintro (h | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨Or.inl h, fun h' ↦ hX (h' ▸ h), fun h' ↦ hX' (h' ▸ h)⟩
    · refine ⟨Or.inr ⟨i, ⟨by omega, h2⟩, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have := top_injOn x₀ (by omega) (by omega) h
        omega

theorem ends_row (h : 0 < n) (i : ℕ) :
    ends L n (0, x₀ + i, ⟨0, h⟩) = {top x₀ i, top x₀ (i + 1)} := by
  simp [ends, target, top, add_assoc]

theorem ends_vertical (h : 0 < n) (i : ℕ) :
    ends L n (1, x₀ + i, ⟨0, h⟩) = {top x₀ i, bottom x₀ i} := by
  simp [ends, target, top, bottom]

theorem ends_diagonal (h : 0 < n) (i : ℕ) :
    ends L n (2, x₀ + i, ⟨0, h⟩) = {top x₀ i, bottom x₀ (i + 1)} := by
  simp [ends, target, top, bottom, add_assoc]

/-- The edges at a vertex of the row `0`. -/
theorem eq_of_top_mem_ends (h : 0 < n) {i : ℕ} {e : Edge L n} (he : top x₀ i ∈ ends L n e) :
    e = (0, x₀ + i, ⟨0, h⟩) ∨ e = (1, x₀ + i, ⟨0, h⟩) ∨ e = (2, x₀ + i, ⟨0, h⟩) ∨
      e = (0, x₀ + i - 1, ⟨0, h⟩) := by
  obtain ⟨j, x, y⟩ := e
  have hy : ∀ y' : ℕ, y.val = y' → y' = 0 → y = ⟨0, h⟩ := fun y' h1 h2 ↦ Fin.ext (h1.trans h2)
  rcases he with he | he
  · have h1 : x₀ + i = x := congrArg Prod.fst he
    have h2 : 0 = y.val := congrArg Prod.snd he
    obtain rfl := hy _ rfl h2.symm
    subst h1
    fin_cases j <;> simp
  · fin_cases j
    · have h1 : x₀ + i = x + 1 := congrArg Prod.fst he
      have h2 : 0 = y.val := congrArg Prod.snd he
      obtain rfl := hy _ rfl h2.symm
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [h1, add_sub_cancel_right]
      rfl
    · exact absurd (congrArg Prod.snd he) (Nat.succ_ne_zero _).symm
    · exact absurd (congrArg Prod.snd he) (Nat.succ_ne_zero _).symm

end Arc

variable [NeZero L]

/-- The summand of the expansion at the vertex `v`. -/
def term (w : Edge L n → ℝ) (W : Set (Vertex L)) (v : Vertex L) (e : Edge L n) : ℝ :=
  if v ∈ ends L n e ∧ ends L n e ⊆ W then w e * Dimer.partition (ends L n) w (W \ ends L n e)
    else 0

theorem term_nonneg (hw : Weights n w a b) (W : Set (Vertex L)) (v : Vertex L) (e : Edge L n) :
    0 ≤ term w W v e := by
  unfold term
  split_ifs
  · exact mul_nonneg (hw.nonneg e) (Dimer.partition_nonneg _ hw.nonneg _)
  · exact le_rfl

section Expansion

variable {x₀ : ZMod L} {k N m : ℕ} {X : Set (Vertex L)}

/-- The partition function as a function of the covered set. -/
def Z (w : Edge L n → ℝ) (W : Set (Vertex L)) : ℝ := Dimer.partition (ends L n) w W

theorem term_vertical (hw : Weights n w a b) (h : 0 < n) (hN : N ≤ L) (hm : m < N)
    (hX : top x₀ m ∉ X) :
    term w (X ∪ DimerStrip.seg (top x₀) m N) (top x₀ m) (1, x₀ + m, ⟨0, h⟩) =
      b * DimerStrip.lowerTerm (Z w) (bottom x₀) m X (DimerStrip.seg (top x₀) (m + 1) N) := by
  have h1 : top x₀ m ∈ DimerStrip.seg (top x₀) m N := ⟨m, ⟨le_rfl, hm⟩, rfl⟩
  rw [term, ends_vertical, DimerStrip.lowerTerm, union_diff_lower hN hm hX, hw.vertical]
  by_cases hu : bottom x₀ m ∈ X
  · rw [ite_eq_left hu, ite_eq_left]
    · rfl
    · refine ⟨Or.inl rfl, ?_⟩
      rintro v (rfl | rfl)
      · exact Or.inr h1
      · exact Or.inl hu
  · rw [ite_eq_right hu, mul_zero, ite_eq_right]
    exact fun h2 ↦ (h2.2 (Or.inr rfl)).elim hu (bottom_notMem_seg x₀ _ _ _)

theorem term_diagonal (hw : Weights n w a b) (h : 0 < n) (hN : N ≤ L) (hm : m < N)
    (hX : top x₀ m ∉ X) :
    term w (X ∪ DimerStrip.seg (top x₀) m N) (top x₀ m) (2, x₀ + m, ⟨0, h⟩) =
      b * DimerStrip.lowerTerm (Z w) (bottom x₀) (m + 1) X
        (DimerStrip.seg (top x₀) (m + 1) N) := by
  have h1 : top x₀ m ∈ DimerStrip.seg (top x₀) m N := ⟨m, ⟨le_rfl, hm⟩, rfl⟩
  rw [term, ends_diagonal, DimerStrip.lowerTerm, union_diff_lower hN hm hX, hw.diagonal]
  by_cases hu : bottom x₀ (m + 1) ∈ X
  · rw [ite_eq_left hu, ite_eq_left]
    · rfl
    · refine ⟨Or.inl rfl, ?_⟩
      rintro v (rfl | rfl)
      · exact Or.inr h1
      · exact Or.inl hu
  · rw [ite_eq_right hu, mul_zero, ite_eq_right]
    exact fun h2 ↦ (h2.2 (Or.inr rfl)).elim hu (bottom_notMem_seg x₀ _ _ _)

theorem term_row (hw : Weights n w a b) (h : 0 < n) (hN : N ≤ L) (hm : m + 1 < N)
    (hX : top x₀ m ∉ X) (hX' : top x₀ (m + 1) ∉ X) :
    term w (X ∪ DimerStrip.seg (top x₀) m N) (top x₀ m) (0, x₀ + m, ⟨0, h⟩) =
      a * Z w (X ∪ DimerStrip.seg (top x₀) (m + 2) N) := by
  rw [term, ends_row, union_diff_row hN hm hX hX', hw.row, ite_eq_left]
  · rfl
  · refine ⟨Or.inl rfl, ?_⟩
    rintro v (rfl | rfl)
    · exact Or.inr ⟨m, ⟨le_rfl, by omega⟩, rfl⟩
    · exact Or.inr ⟨m + 1, ⟨by omega, hm⟩, rfl⟩

theorem term_row_eq_zero (h : 0 < n) (i j : ℕ) (hi : top x₀ i ∉ X ∪ DimerStrip.seg (top x₀) m N)
    (hij : top x₀ i ∈ ends L n (0, x₀ + j, ⟨0, h⟩)) (v : Vertex L) :
    term w (X ∪ DimerStrip.seg (top x₀) m N) v (0, x₀ + j, ⟨0, h⟩) = 0 :=
  ite_eq_right fun h1 ↦ hi (h1.2 hij)

/-- The three edges at a vertex of the row `0` that do not go back. -/
def forward (h : 0 < n) (x : ZMod L) : Finset (Edge L n) :=
  {(0, x, ⟨0, h⟩), (1, x, ⟨0, h⟩), (2, x, ⟨0, h⟩)}

omit [NeZero L] in
theorem sum_forward (h : 0 < n) (x : ZMod L) (g : Edge L n → ℝ) :
    ∑ e ∈ forward h x, g e =
      g (0, x, ⟨0, h⟩) + (g (1, x, ⟨0, h⟩) + g (2, x, ⟨0, h⟩)) := by
  rw [forward, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]

/-- The lower bound of the expansion. -/
theorem expansion_le (hw : Weights n w a b) (h : 0 < n) (hk : k < L)
    (hX : ∀ i ≤ k, top x₀ i ∉ X) (hm : m ≤ k) :
    DimerStrip.expansion (Z w) (top x₀) (bottom x₀) a b m (k + 1) X ≤
      Z w (X ∪ DimerStrip.seg (top x₀) m (k + 1)) := by
  have hv : top x₀ m ∈ X ∪ DimerStrip.seg (top x₀) m (k + 1) :=
    Or.inr ⟨m, ⟨le_rfl, by omega⟩, rfl⟩
  have h1 : Z w (X ∪ DimerStrip.seg (top x₀) m (k + 1)) = ∑ e, term w _ (top x₀ m) e :=
    Dimer.partition_eq_sum_at (ends L n) w hv
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (forward h (x₀ + (m : ZMod L))))
    fun e _ _ ↦ term_nonneg hw (X ∪ DimerStrip.seg (top x₀) m (k + 1)) (top x₀ m) e
  rw [← h1, sum_forward, term_vertical hw h (by omega) (by omega) (hX m hm),
    term_diagonal hw h (by omega) (by omega) (hX m hm)] at h2
  refine le_trans ?_ h2
  rw [DimerStrip.expansion, add_comm]
  refine add_le_add ?_ le_rfl
  split_ifs with h3
  · rw [term_row hw h (by omega) h3 (hX m hm) (hX (m + 1) (by omega))]
  · exact term_nonneg hw _ _ _

/-- The upper bound of the expansion, if the neighbours `m - 1` and `k` are missing. -/
theorem le_expansion (hw : Weights n w a b) (h : 0 < n) (hk : k < L)
    (hX : ∀ i ≤ k, top x₀ i ∉ X) (hm : 1 ≤ m) (hmk : m < k) :
    Z w (X ∪ DimerStrip.seg (top x₀) m k) ≤
      DimerStrip.expansion (Z w) (top x₀) (bottom x₀) a b m k X := by
  have hv : top x₀ m ∈ X ∪ DimerStrip.seg (top x₀) m k := Or.inr ⟨m, ⟨le_rfl, hmk⟩, rfl⟩
  have h1 : Z w (X ∪ DimerStrip.seg (top x₀) m k) = ∑ e, term w _ (top x₀ m) e :=
    Dimer.partition_eq_sum_at (ends L n) w hv
  have h2 : ∑ e, term w (X ∪ DimerStrip.seg (top x₀) m k) (top x₀ m) e =
      ∑ e ∈ forward h (x₀ + (m : ZMod L)),
        term w (X ∪ DimerStrip.seg (top x₀) m k) (top x₀ m) e := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    by_cases h3 : top x₀ m ∈ ends L n e
    · have h5 : x₀ + (m : ZMod L) - 1 = x₀ + ((m - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hm]
        push_cast
        ring
      rcases eq_of_top_mem_ends h h3 with rfl | rfl | rfl | rfl
      · simp [forward] at he
      · simp [forward] at he
      · simp [forward] at he
      · rw [h5]
        refine term_row_eq_zero h (m - 1) (m - 1) ?_ (by rw [ends_row]; exact Or.inl rfl) _
        rintro (h6 | h6)
        · exact hX _ (by omega) h6
        · have := (top_mem_seg x₀ (by omega) (by omega)).mp h6
          omega
    · exact ite_eq_right fun h4 ↦ h3 h4.1
  rw [h1, h2, sum_forward, term_vertical hw h (by omega) hmk (hX m hmk.le),
    term_diagonal hw h (by omega) hmk (hX m hmk.le), DimerStrip.expansion, add_comm]
  refine add_le_add le_rfl ?_
  split_ifs with h3
  · rw [term_row hw h (by omega) h3 (hX m hmk.le) (hX (m + 1) (by omega))]
  · refine le_of_eq (term_row_eq_zero h (m + 1) m ?_ (by rw [ends_row]; exact Or.inr rfl) _)
    rintro (h6 | h6)
    · exact hX _ (by omega) h6
    · have := (top_mem_seg x₀ (by omega) (by omega)).mp h6
      omega

end Expansion

/-! ### Removing monomers -/

/-- **Two neighbouring monomers of the row `0` can be removed**, up to the factor `a`. -/
theorem mul_cutPartition_le (hw : Weights n w a b) (h : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {S : Set (ZMod L)} {x₀ : ZMod L} {k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (h0 : x₀ ∈ S)
    (h1 : x₀ + k ∈ S) (h2 : ∀ i, 1 ≤ i → i < k → x₀ + (i : ZMod L) ∉ S) :
    a * cutPartition n w S ≤ cutPartition n w (S \ {x₀, x₀ + k}) := by
  let X : Set (Vertex L) := {v | v ∈ remaining n S ∧ ∀ i ≤ k, v ≠ top x₀ i}
  have hX : ∀ i ≤ k, top x₀ i ∉ X := fun i hi hv ↦ hv.2 i hi rfl
  have h3 := DimerStrip.mul_le_of_expansion (F := Z w) (t := top x₀) (u := bottom x₀) ha hb
    (fun W ↦ Dimer.partition_nonneg _ hw.nonneg W)
    (fun X hX m hm hmk ↦ le_expansion hw h hkL hX hm hmk)
    (fun X hX m hm ↦ expansion_le hw h hkL hX hm) hk hX
  have h4 : X ∪ DimerStrip.seg (top x₀) 1 k = remaining n S := by
    ext v
    constructor
    · rintro (hv | ⟨i, ⟨hi, hik⟩, rfl⟩)
      · exact hv.1
      · exact ⟨h, fun h6 ↦ h2 i hi hik h6.2⟩
    · intro hv
      by_cases h6 : ∃ i ≤ k, v = top x₀ i
      · obtain ⟨i, hi, rfl⟩ := h6
        refine Or.inr ⟨i, ⟨?_, ?_⟩, rfl⟩
        · refine Nat.one_le_iff_ne_zero.mpr fun h7 ↦ hv.2 ⟨rfl, ?_⟩
          simpa [top, h7] using h0
        · refine lt_of_le_of_ne hi fun h7 ↦ hv.2 ⟨rfl, ?_⟩
          rw [h7]
          exact h1
      · push Not at h6
        exact Or.inl ⟨hv, h6⟩
  have h5 : X ∪ DimerStrip.seg (top x₀) 0 (k + 1) = remaining n (S \ {x₀, x₀ + k}) := by
    ext v
    constructor
    · rintro (hv | ⟨i, ⟨-, hik⟩, rfl⟩)
      · exact ⟨hv.1.1, fun h6 ↦ hv.1.2 ⟨h6.1, h6.2.1⟩⟩
      · refine ⟨h, fun h6 ↦ h6.2.2 ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact Or.inl (by simp [top])
        · rcases Nat.lt_or_ge i k with h7 | h7
          · exact absurd h6.2.1 (h2 i hi h7)
          · obtain rfl : i = k := by omega
            exact Or.inr rfl
    · intro hv
      by_cases h6 : ∃ i ≤ k, v = top x₀ i
      · obtain ⟨i, hi, rfl⟩ := h6
        exact Or.inr ⟨i, ⟨Nat.zero_le i, Nat.lt_succ_of_le hi⟩, rfl⟩
      · push Not at h6
        refine Or.inl ⟨⟨hv.1, fun h7 ↦ hv.2 ⟨h7.1, h7.2, ?_⟩⟩, h6⟩
        rintro (h8 | h8)
        · exact h6 0 (Nat.zero_le k) (Prod.ext (by simp [top, h8]) h7.1)
        · exact h6 k le_rfl (Prod.ext h8 h7.1)
  rw [h4, h5] at h3
  exact h3

/-- A set with at least two elements has two neighbouring ones, which can be removed. -/
theorem exists_removable (hw : Weights n w a b) (h : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (S : Set (ZMod L)) (hS : 1 < S.ncard) : ∃ (x₀ : ZMod L) (k : ℕ),
      a * cutPartition n w S ≤ cutPartition n w (S \ {x₀, x₀ + (k : ZMod L)}) ∧
        (S \ {x₀, x₀ + (k : ZMod L)}).ncard + 2 = S.ncard := by
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨x₀, h0, y, hy, hne⟩ := (Set.one_lt_ncard hfin).mp hS
  have hex : ∃ i : ℕ, 1 ≤ i ∧ x₀ + (i : ZMod L) ∈ S ∧ i < L := by
    refine ⟨(y - x₀).val, ?_, ?_, ZMod.val_lt _⟩
    · refine Nat.one_le_iff_ne_zero.mpr fun h1 ↦ hne ?_
      exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h1)).symm
    · rwa [ZMod.natCast_zmod_val, add_sub_cancel]
  let k := Nat.find hex
  obtain ⟨hk1, hkS, hkL⟩ := Nat.find_spec hex
  have hkmin : ∀ i, 1 ≤ i → i < k → x₀ + (i : ZMod L) ∉ S := fun i hi hik hiS ↦
    Nat.find_min hex hik ⟨hi, hiS, hik.trans hkL⟩
  have h1 := mul_cutPartition_le hw h ha hb hk1 hkL h0 hkS hkmin
  have hne' : x₀ ≠ x₀ + (k : ZMod L) := fun h2 ↦ by
    have h3 : (k : ZMod L) = 0 := by simpa using h2.symm
    have h4 := congrArg ZMod.val h3
    rw [ZMod.val_natCast_of_lt hkL, ZMod.val_zero] at h4
    omega
  have h2 : (S \ {x₀, x₀ + (k : ZMod L)}).ncard + 2 = S.ncard := by
    rw [← Set.ncard_pair hne']
    refine Set.ncard_sdiff_add_ncard_of_subset ?_ hfin
    rintro v (rfl | rfl)
    exacts [h0, hkS]
  exact ⟨x₀, k, h1, h2⟩

/-- An even number of monomers can be removed. -/
theorem cutPartition_le_of_even_ncard (hw : Weights n w a b) (h : 0 < n) (ha : 1 ≤ a)
    (hb : 0 ≤ b) (S : Set (ZMod L)) (hS : Even S.ncard) :
    cutPartition n w S ≤ cutPartition n w ∅ := by
  induction hc : S.ncard using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · rw [(Set.ncard_eq_zero (Set.toFinite S)).mp hc]
    · obtain ⟨m, hm⟩ := hS
      obtain ⟨x₀, k, h1, h2⟩ := exists_removable hw h (zero_le_one.trans ha) hb S (by omega)
      refine le_trans ?_ (ih (S \ {x₀, x₀ + (k : ZMod L)}).ncard (by omega) _
        ⟨m - 1, by omega⟩ rfl)
      refine le_trans (le_mul_of_one_le_left ?_ ha) h1
      exact Dimer.partition_nonneg _ hw.nonneg _

/-! ### Parity -/

/-- The remaining vertices as a finite set. -/
def remainingFinset (n : ℕ) (S : Set (ZMod L)) : Finset (Vertex L) :=
  (Finset.univ ×ˢ Finset.range n).filter fun v ↦ ¬ (v.2 = 0 ∧ v.1 ∈ S)

theorem mem_remainingFinset {S : Set (ZMod L)} {v : Vertex L} :
    v ∈ remainingFinset n S ↔ v ∈ remaining n S := by
  simp [remainingFinset, remaining]

theorem card_remainingFinset (h : 0 < n) (S : Set (ZMod L)) :
    (remainingFinset n S).card + S.ncard = L * n := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod L)) ×ˢ
    Finset.range n) fun v ↦ v.2 = 0 ∧ v.1 ∈ S
  have h2 : ((Finset.univ ×ˢ Finset.range n).filter fun v : Vertex L ↦ v.2 = 0 ∧ v.1 ∈ S) =
      S.toFinset.map ⟨fun x ↦ (x, 0), fun x y h ↦ congrArg Prod.fst h⟩ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_map, Set.mem_toFinset]
    constructor
    · rintro ⟨-, h3, h4⟩
      exact ⟨v.1, h4, Prod.ext rfl h3.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h, rfl, hx⟩
  rw [h2, Finset.card_map, ← Set.ncard_eq_toFinset_card', Finset.card_product, Finset.card_univ,
    ZMod.card, Finset.card_range] at h1
  rw [← h1, add_comm]
  congr!

/-- A covered set has an even number of vertices. -/
theorem even_card_of_isCover (hL : 2 ≤ L) {S : Set (ZMod L)} {M : Finset (Edge L n)}
    (hM : Dimer.IsCover (ends L n) (remaining n S) M) : Even (remainingFinset n S).card := by
  have h1 : ∑ v ∈ remainingFinset n S, Dimer.degree (ends L n) M v =
      (remainingFinset n S).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hM v, ite_eq_left (mem_remainingFinset.mp hv)]
  have h2 : ∀ e ∈ M, ((remainingFinset n S).filter fun v ↦ v ∈ ends L n e).card = 2 := by
    intro e he
    have hne : ((e.2.1, e.2.2.val) : Vertex L) ≠ target e.1 e.2.1 e.2.2.val := by
      obtain ⟨j, x, y⟩ := e
      fin_cases j
      · intro h
        have h3 : (1 : ZMod L) = 0 := by simpa [target] using congrArg Prod.fst h
        have h4 : ((1 : ℕ) : ZMod L).val = 0 := by simp [h3]
        rw [ZMod.val_natCast_of_lt (by omega)] at h4
        exact one_ne_zero h4
      · exact fun h ↦ (Nat.succ_ne_self _).symm (congrArg Prod.snd h)
      · exact fun h ↦ (Nat.succ_ne_self _).symm (congrArg Prod.snd h)
    rw [Finset.card_eq_two]
    refine ⟨_, _, hne, Finset.ext fun v ↦ ?_⟩
    rw [Finset.mem_filter, mem_remainingFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Dimer.not_mem_ends_of_isCover hM he h, h⟩⟩
  rw [← h1]
  unfold Dimer.degree
  rw [show ∑ v ∈ remainingFinset n S, (M.filter fun e ↦ v ∈ ends L n e).card =
    ∑ e ∈ M, ((remainingFinset n S).filter fun v ↦ v ∈ ends L n e).card from
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun v e ↦ v ∈ ends L n e]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  exact even_two.mul_left _

/-- An odd number of monomers is not possible. -/
theorem cutPartition_eq_zero_of_odd (hL : 2 ≤ L) (h : 0 < n) (hLn : Even (L * n))
    {S : Set (ZMod L)} (hS : ¬ Even S.ncard) : cutPartition n w S = 0 := by
  refine Finset.sum_eq_zero fun M _ ↦ ite_eq_right fun hM ↦ hS ?_
  have h1 := even_card_of_isCover hL hM
  have h2 := card_remainingFinset h S
  rw [← h2, Nat.even_add] at hLn
  exact hLn.mp h1

/-- **The boundary configuration without dimers across the cut is the most probable one**, for a
cylinder of the triangular lattice with an even number of vertices: `Z_n(S) ≤ Z_n(∅)`. The weights
are arbitrary up to the conditions at the cut, that the weight along the row `0` is a constant
`a ≥ 1` and that the two kinds of edges between the rows `0` and `1` have the same weight. -/
theorem cutPartition_le (hL : 2 ≤ L) (hw : Weights n w a b) (h : 0 < n) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hLn : Even (L * n)) (S : Set (ZMod L)) : cutPartition n w S ≤ cutPartition n w ∅ := by
  by_cases hS : Even S.ncard
  · exact cutPartition_le_of_even_ncard hw h ha hb S hS
  · rw [cutPartition_eq_zero_of_odd hL h hLn hS]
    exact Dimer.partition_nonneg _ hw.nonneg _

/-- **The triangular lattice with equal weights**: the case `t = 1` of arXiv:1108.1699 and the case
`α = 1` of arXiv:2601.15377. -/
theorem cutPartition_one_le (hL : 2 ≤ L) (h : 0 < n) (hLn : Even (L * n)) (S : Set (ZMod L)) :
    cutPartition n (fun _ ↦ 1) S ≤ cutPartition (L := L) n (fun _ ↦ 1) ∅ :=
  cutPartition_le hL ⟨fun _ ↦ zero_le_one, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ h le_rfl
    zero_le_one hLn S

end Triangular

end QuantumDimer

end LGT
