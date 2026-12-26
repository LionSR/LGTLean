/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterCounting
import LGTLean.Net.PolymerTruncation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic

/-!
# Contours on a periodic square lattice

Let `A` be a set of the vertices of the square lattice `(ℤ/L)²`. Its walls are the links with one
end in `A` and the other end outside. If `A` contains exactly one of the vertices `(a, b)` and
`(a + m, b)`, `m ≤ L`, then a set `Q` of walls exists that

* is connected (two links are neighbours if they belong to the same plaquette), and
* contains a link of the segment from `(a, b)` to `(a + m, b)` at a distance less than `|Q|` from
  one of the two ends (`LGT.exists_contour`).

*Proof.* The set of the walls has an even number of links of every plaquette, and so has every
connected component. The number of the walls on the segment is odd, so a component `Q` has an odd
number of links of the segment. Suppose that `Q`, `|Q| = k`, has none of the first `k` and none of
the last `k` links of the segment; then `k < L`. The set `Q` has a horizontal link, so it has fewer
than `k` vertical links, and one of the first `k + 1` columns, one of the last `k + 1` columns and
one row have no vertical and no horizontal link of `Q`, respectively. The number of the horizontal
links of `Q` between the two columns has the same parity in every row, so it is even, which is a
contradiction. No property of the contours of a torus is used, winding or not.

Hence the bound of Peierls (`LGT.sum_separated_le`): if all links of any set `Q` are walls with a
probability of at most `s^{|Q|}`, `16 e s ≤ 1`, then `(a, b)` and `(a + m, b)` are separated with a
probability of at most `128 e s`, for all `L`, `a`, `b` and `m`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset ManyBody

namespace LGT

variable {L : ℕ}

/-- The links of the periodic square lattice: `((a, b), false)` is the horizontal link from
`(a, b)` to `(a + 1, b)`, and `((a, b), true)` is the vertical link from `(a, b)` to
`(a, b + 1)`. -/
abbrev PlaneLink (L : ℕ) : Type := (ZMod L × ZMod L) × Bool

/-- The second end of a link. -/
def planeDst (l : PlaneLink L) : ZMod L × ZMod L :=
  if l.2 then (l.1.1, l.1.2 + 1) else (l.1.1 + 1, l.1.2)

/-- The two plaquettes of a link; a plaquette is labelled by its vertex with the smallest
coordinates. -/
def linkPlaquettes (l : PlaneLink L) : Finset (ZMod L × ZMod L) :=
  if l.2 then {l.1, (l.1.1 - 1, l.1.2)} else {l.1, (l.1.1, l.1.2 - 1)}

/-- The indicator function of a set of links, modulo two. -/
def linkParity (Q : Finset (PlaneLink L)) (l : PlaneLink L) : ZMod 2 := if l ∈ Q then 1 else 0

theorem linkParity_of_notMem {Q : Finset (PlaneLink L)} {l : PlaneLink L} (h : l ∉ Q) :
    linkParity Q l = 0 := by simp [linkParity, h]

/-- Every plaquette has an even number of links in `Q`. -/
def IsPlaneCocycle (Q : Finset (PlaneLink L)) : Prop :=
  ∀ a b : ZMod L, linkParity Q ((a, b), false) + linkParity Q ((a, b + 1), false) +
    linkParity Q ((a, b), true) + linkParity Q ((a + 1, b), true) = 0

theorem card_linkPlaquettes_le (l : PlaneLink L) : (linkPlaquettes l).card ≤ 2 := by
  unfold linkPlaquettes
  split_ifs <;> exact card_le_two

theorem card_links_le [NeZero L] (p : ZMod L × ZMod L) :
    (univ.filter fun l : PlaneLink L ↦ p ∈ linkPlaquettes l).card ≤ 4 := by
  refine (card_le_card (t := {(p, false), ((p.1, p.2 + 1), false), (p, true),
    ((p.1 + 1, p.2), true)}) ?_).trans card_le_four
  rintro ⟨⟨a, b⟩, c⟩ h
  obtain ⟨p, q⟩ := p
  have h := (mem_filter.1 h).2
  cases c <;> simp only [linkPlaquettes, Bool.false_eq_true, ite_true, ite_false, mem_insert,
    mem_singleton, Prod.mk.injEq] at h ⊢
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A component of a cocycle is a cocycle. -/
theorem IsPlaneCocycle.component {W Q : Finset (PlaneLink L)} (hW : IsPlaneCocycle W)
    (hQ : Q ∈ components linkPlaquettes W) : IsPlaneCocycle Q := by
  obtain ⟨hQW, -, h⟩ := mem_components.1 hQ
  intro a b
  have m1 : (a, b) ∈ linkPlaquettes (((a, b), false) : PlaneLink L) := by simp [linkPlaquettes]
  have m2 : (a, b) ∈ linkPlaquettes (((a, b + 1), false) : PlaneLink L) := by
    simp [linkPlaquettes]
  have m3 : (a, b) ∈ linkPlaquettes (((a, b), true) : PlaneLink L) := by simp [linkPlaquettes]
  have m4 : (a, b) ∈ linkPlaquettes (((a + 1, b), true) : PlaneLink L) := by
    simp [linkPlaquettes]
  by_cases hp : ∃ l ∈ Q, (a, b) ∈ linkPlaquettes l
  · obtain ⟨l, hl, hp⟩ := hp
    have key : ∀ l', (a, b) ∈ linkPlaquettes l' → linkParity Q l' = linkParity W l' := by
      intro l' hl'
      have : l' ∈ Q ↔ l' ∈ W := ⟨fun h ↦ hQW h, fun hW' ↦ by
        by_contra hn
        exact disjoint_left.1 (h l' (mem_sdiff.2 ⟨hW', hn⟩)) hl' (mem_biUnion.2 ⟨l, hl, hp⟩)⟩
      simp [linkParity, this]
    rw [key _ m1, key _ m2, key _ m3, key _ m4]
    exact hW a b
  · have key : ∀ l', (a, b) ∈ linkPlaquettes l' → linkParity Q l' = 0 := fun l' hl' ↦
      linkParity_of_notMem fun h ↦ hp ⟨l', h, hl'⟩
    rw [key _ m1, key _ m2, key _ m3, key _ m4]
    simp

/-- The number of the links of `Q` on a segment, modulo two, is the sum over the components. -/
theorem linkParity_eq_sum (W : Finset (PlaneLink L)) (l : PlaneLink L) :
    linkParity W l = ∑ Q ∈ components linkPlaquettes W, linkParity Q l := by
  classical
  by_cases hl : l ∈ W
  · obtain ⟨Q, hQ, hlQ⟩ := exists_mem_components (J := linkPlaquettes) hl
    rw [sum_eq_single_of_mem (f := fun Q ↦ linkParity Q l) Q hQ fun Q' hQ' hne ↦
      linkParity_of_notMem fun h ↦ disjoint_left.1 (pairwiseDisjoint_components linkPlaquettes W
        (mem_coe.2 hQ') (mem_coe.2 hQ) hne) h hlQ]
    simp [linkParity, hl, hlQ]
  · rw [linkParity_of_notMem hl]
    exact (sum_eq_zero fun Q hQ ↦ linkParity_of_notMem fun h ↦
      hl ((mem_components.1 hQ).1 h)).symm

/-- **The parity between two columns without vertical links** is the same in every row, and it is
even if a row has no horizontal link. -/
theorem IsPlaneCocycle.sum_eq_zero [NeZero L] {Q : Finset (PlaneLink L)} (hQ : IsPlaneCocycle Q)
    {a : ZMod L} {n : ℕ} (h1 : ∀ b, ((a, b), true) ∉ Q) (h2 : ∀ b, ((a + n, b), true) ∉ Q)
    {b₀ : ZMod L} (h3 : ∀ a, ((a, b₀), false) ∉ Q) (b : ZMod L) :
    ∑ i ∈ range n, linkParity Q ((a + i, b), false) = 0 := by
  have hstep : ∀ b, ∑ i ∈ range n, linkParity Q ((a + i, b + 1), false) =
      ∑ i ∈ range n, linkParity Q ((a + i, b), false) := fun b ↦ by
    have key : ∀ i : ℕ, linkParity Q ((a + i, b + 1), false) - linkParity Q ((a + i, b), false) =
        linkParity Q ((a + (i + 1 : ℕ), b), true) - linkParity Q ((a + i, b), true) := fun i ↦ by
      have h := hQ (a + i) b
      have h' : a + (i + 1 : ℕ) = a + i + 1 := by push_cast; ring
      rw [h']
      have two : (2 : ZMod 2) = 0 := rfl
      linear_combination h - (linkParity Q ((a + i, b), false) +
        linkParity Q ((a + i + 1, b), true)) * two
    rw [← sub_eq_zero, ← sum_sub_distrib, sum_congr rfl fun i _ ↦ key i,
      sum_range_sub fun i ↦ linkParity Q ((a + (i : ℕ), b), true)]
    simp [linkParity, h1, h2]
  have hall : ∀ m : ℕ, ∑ i ∈ range n, linkParity Q ((a + i, b₀ + m), false) = 0 := fun m ↦ by
    induction m with
    | zero => simp [linkParity, h3]
    | succ m ih =>
      have h' : b₀ + (m + 1 : ℕ) = b₀ + m + 1 := by push_cast; ring
      rw [h', hstep, ih]
  have h := hall (b - b₀).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

/-- Among more columns than vertical links there is a column without a vertical link. -/
theorem exists_free_column {Q : Finset (PlaneLink L)} {k : ℕ} (hk : k < L)
    (hQ : (Q.filter fun l ↦ l.2 = true).card < k + 1) (a : ZMod L) :
    ∃ i ≤ k, ∀ b, ((a + (i : ℕ), b), true) ∉ Q := by
  by_contra! hcon
  choose! b hb using hcon
  refine absurd (card_le_card_of_injOn (s := range (k + 1)) (t := Q.filter fun l ↦ l.2 = true)
    (fun i ↦ ((a + (i : ℕ), b i), true)) (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_) ?_
  · exact mem_filter.2 ⟨hb i (Nat.lt_succ_iff.1 (mem_range.1 hi)), rfl⟩
  · simp only [Prod.mk.injEq, and_true, add_right_inj] at hij
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hij.1
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  · rw [card_range]
    omega

/-- A set of fewer than `L` links leaves a row without a horizontal link. -/
theorem exists_free_row [NeZero L] {Q : Finset (PlaneLink L)} (hQ : Q.card < L) :
    ∃ b, ∀ a, ((a, b), false) ∉ Q := by
  by_contra! hcon
  choose a ha using hcon
  refine absurd (card_le_card_of_injOn (s := univ) (t := Q) (fun b ↦ ((a b, b), false))
    (fun b _ ↦ ha b) fun b _ b' _ h ↦ ?_) ?_
  · simp only [Prod.mk.injEq, and_true] at h
    exact h.2
  · rw [card_univ, ZMod.card]
    omega

/-- **A cocycle with an odd number of links on a segment has a link of the segment near one of its
ends.** -/
theorem IsPlaneCocycle.exists_near [NeZero L] {Q : Finset (PlaneLink L)} (hQ : IsPlaneCocycle Q)
    {a b : ZMod L} {m : ℕ} (hm : m ≤ L)
    (hodd : ∑ i ∈ range m, linkParity Q ((a + (i : ℕ), b), false) ≠ 0) :
    ∃ i < m, ((a + (i : ℕ), b), false) ∈ Q ∧ (i < Q.card ∨ m ≤ i + Q.card) := by
  obtain ⟨i₀, hi₀, hne⟩ := exists_ne_zero_of_sum_ne_zero hodd
  have hi₀m := mem_range.1 hi₀
  have hi₀Q : ((a + (i₀ : ℕ), b), false) ∈ Q := by
    by_contra h
    exact hne (linkParity_of_notMem h)
  by_contra! hcon
  have h0 := hcon i₀ hi₀m hi₀Q
  set k := Q.card with hk
  have hkL : k < L := by omega
  have hvert : (Q.filter fun l ↦ l.2 = true).card < k + 1 := by
    have := card_filter_le Q fun l ↦ l.2 = true
    omega
  obtain ⟨α, hα, h1⟩ := exists_free_column hkL hvert a
  obtain ⟨β, hβ, h2⟩ := exists_free_column hkL hvert (a + (m - k : ℕ))
  obtain ⟨b₀, h3⟩ := exists_free_row (hk ▸ hkL)
  -- The columns `α` and `m - k + β`.
  have hle : α ≤ m - k + β := by
    omega
  have hge : m - k + β ≤ m := by omega
  have h2' : ∀ b, ((a + (α : ℕ) + (m - k + β - α : ℕ), b), true) ∉ Q := fun b ↦ by
    have h := h2 b
    rwa [add_assoc, ← Nat.cast_add, ← Nat.add_sub_cancel' hle, Nat.cast_add, ← add_assoc] at h
  have hmid := hQ.sum_eq_zero h1 h2' h3 b
  refine hodd ?_
  rw [← sum_subset (s₁ := Ico α (m - k + β)) (fun i hi ↦ ?_) fun i hi hi' ↦ ?_,
    sum_Ico_eq_sum_range, ← hmid]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_add, add_assoc]
  · have := mem_Ico.1 hi
    exact mem_range.2 (by omega)
  · refine linkParity_of_notMem fun h ↦ ?_
    have h4 := hcon i (mem_range.1 hi) h
    have h5 : ¬ (α ≤ i ∧ i < m - k + β) := fun h ↦ hi' (mem_Ico.2 h)
    omega

/-! ### The walls of a set of vertices -/

open scoped Classical in
/-- **The walls** of a set of vertices: the links with exactly one end in the set. -/
noncomputable def planeWalls [NeZero L] (A : ZMod L × ZMod L → Prop) : Finset (PlaneLink L) :=
  univ.filter fun l ↦ ¬ (A l.1 ↔ A (planeDst l))

theorem mem_planeWalls [NeZero L] {A : ZMod L × ZMod L → Prop} {l : PlaneLink L} :
    l ∈ planeWalls A ↔ ¬ (A l.1 ↔ A (planeDst l)) := by simp [planeWalls]

open scoped Classical in
theorem linkParity_planeWalls [NeZero L] (A : ZMod L × ZMod L → Prop) (l : PlaneLink L) :
    linkParity (planeWalls A) l = (if A l.1 then 1 else 0) + if A (planeDst l) then 1 else 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := rfl
  by_cases h1 : A l.1 <;> by_cases h2 : A (planeDst l) <;>
    simp [linkParity, mem_planeWalls, h1, h2, h]

theorem isPlaneCocycle_planeWalls [NeZero L] (A : ZMod L × ZMod L → Prop) :
    IsPlaneCocycle (planeWalls A) := fun a b ↦ by
  classical
  have two : (2 : ZMod 2) = 0 := rfl
  simp only [linkParity_planeWalls, planeDst, Bool.false_eq_true, ite_true, ite_false]
  generalize (if A (a, b) then (1 : ZMod 2) else 0) = x
  generalize (if A (a + 1, b) then (1 : ZMod 2) else 0) = y
  generalize (if A (a, b + 1) then (1 : ZMod 2) else 0) = z
  generalize (if A (a + 1, b + 1) then (1 : ZMod 2) else 0) = w
  linear_combination (x + y + z + w) * two

/-- **A connected set of walls near the ends of a segment.** If a set of vertices contains exactly
one end of a segment of `m ≤ L` links, then a connected set `Q` of its walls contains a link of the
segment that is one of the first `|Q|` or one of the last `|Q|` links. -/
theorem exists_contour [NeZero L] {A : ZMod L × ZMod L → Prop} {a b : ZMod L} {m : ℕ} (hm : m ≤ L)
    (hA : ¬ (A (a, b) ↔ A (a + m, b))) :
    ∃ Q ⊆ planeWalls A, IsConnectedFamily linkPlaquettes Q ∧
      ∃ i < m, ((a + (i : ℕ), b), false) ∈ Q ∧ (i < Q.card ∨ m ≤ i + Q.card) := by
  classical
  have two : (2 : ZMod 2) = 0 := rfl
  have h1 : ∑ i ∈ range m, linkParity (planeWalls A) ((a + (i : ℕ), b), false) =
      (if A (a, b) then 1 else 0) + if A (a + m, b) then 1 else 0 := by
    have key : ∀ i : ℕ, linkParity (planeWalls A) ((a + (i : ℕ), b), false) =
        (if A (a + (i + 1 : ℕ), b) then 1 else 0) - if A (a + (i : ℕ), b) then 1 else 0 :=
      fun i ↦ by
        have h' : a + (i + 1 : ℕ) = a + i + 1 := by push_cast; ring
        simp only [linkParity_planeWalls, planeDst, Bool.false_eq_true, ite_false, h']
        linear_combination (if A (a + (i : ℕ), b) then (1 : ZMod 2) else 0) * two
    rw [sum_congr rfl fun i _ ↦ key i,
      sum_range_sub fun i : ℕ ↦ if A (a + (i : ℕ), b) then (1 : ZMod 2) else 0]
    simp only [Nat.cast_zero, add_zero]
    linear_combination (-if A (a, b) then (1 : ZMod 2) else 0) * two
  have h2 : ∑ i ∈ range m, linkParity (planeWalls A) ((a + (i : ℕ), b), false) ≠ 0 := by
    rw [h1]
    by_cases h3 : A (a, b) <;> by_cases h4 : A (a + m, b) <;> simp_all
  simp only [linkParity_eq_sum (planeWalls A)] at h2
  rw [sum_comm] at h2
  obtain ⟨Q, hQ, hne⟩ := exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨h3, h4, -⟩ := mem_components.1 hQ
  exact ⟨Q, h3, h4, ((isPlaneCocycle_planeWalls A).component hQ).exists_near hm hne⟩

/-! ### The bound of Peierls -/

theorem sum_mul_pow_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) * u ^ k ≤ 4 * u := by
  have hu : ‖u‖ < 1 := by
    rw [Real.norm_of_nonneg h0]
    linarith
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hu
  refine (sum_le_hasSum _ (fun k _ ↦ by positivity) h).trans ?_
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 h0]

open scoped Classical in
/-- **The number of the contours of length `k` near the ends of a segment** is at most
`4 k (8e)^k`. -/
theorem card_contours_le [NeZero L] (a b : ZMod L) (m k : ℕ) :
    (((univ : Finset (Finset (PlaneLink L))).filter fun Q ↦ Q.card = k ∧
      IsConnectedFamily linkPlaquettes Q ∧ ∃ i < m, ((a + (i : ℕ), b), false) ∈ Q ∧
        (i < Q.card ∨ m ≤ i + Q.card)).card : ℝ) ≤ 4 * k * (8 * Real.exp 1) ^ k := by
  set I := (range m).filter fun i ↦ i < k ∨ m ≤ i + k with hI
  set 𝒬 : ℕ → Finset (Finset (PlaneLink L)) := fun i ↦ univ.filter fun Q ↦ Q.card = k ∧
    IsConnectedFamily linkPlaquettes Q ∧ ((a + (i : ℕ), b), false) ∈ Q with h𝒬
  have hIcard : I.card ≤ 2 * k := by
    have h : I ⊆ range k ∪ Ico (m - k) m := fun i hi ↦ by
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      have h1 := mem_range.1 h1
      rw [mem_union, mem_range, mem_Ico]
      omega
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [card_range, Nat.card_Ico]
    omega
  have hcount : ∀ i, ((𝒬 i).card : ℝ) ≤ 2 * (8 * Real.exp 1) ^ k := fun i ↦ by
    have h := card_connected_le (S := linkPlaquettes (L := L)) one_le_two card_linkPlaquettes_le
      (by norm_num : 1 ≤ 4) card_links_le k (a + (i : ℕ), b) (𝒬 := 𝒬 i) fun Q hQ ↦ by
        obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hQ
        exact ⟨h2, mem_biUnion.2 ⟨_, h3, by simp [linkPlaquettes]⟩, h1.le⟩
    refine h.trans_eq ?_
    congr 2
    push_cast
    ring
  have hsub : (univ.filter fun Q : Finset (PlaneLink L) ↦ Q.card = k ∧
      IsConnectedFamily linkPlaquettes Q ∧ ∃ i < m, ((a + (i : ℕ), b), false) ∈ Q ∧
        (i < Q.card ∨ m ≤ i + Q.card)) ⊆ I.biUnion 𝒬 := fun Q hQ ↦ by
    obtain ⟨-, h1, h2, i, h3, h4, h5⟩ := mem_filter.1 hQ
    exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_range.2 h3, h1 ▸ h5⟩,
      mem_filter.2 ⟨mem_univ _, h1, h2, h4⟩⟩
  calc _ ≤ ((I.biUnion 𝒬).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ i ∈ I, ((𝒬 i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ I.card * (2 * (8 * Real.exp 1) ^ k) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun i _ ↦ hcount i
    _ ≤ (2 * k : ℕ) * (2 * (8 * Real.exp 1) ^ k) := by gcongr
    _ = _ := by push_cast; ring

open scoped Classical in
/-- **The bound of Peierls on the periodic square lattice.** Let `ρ ≥ 0` be the weights of a finite
set of configurations `ω`, and let `A ω` be a set of vertices. If for every set `Q` of links the
configurations with all links of `Q` in the walls of `A ω` have a total weight of at most `s^{|Q|}`,
`16 e s ≤ 1`, then the configurations for which `A ω` contains exactly one of the vertices `(a, b)`
and `(a + m, b)`, `m ≤ L`, have a total weight of at most `128 e s`. -/
theorem sum_separated_le [NeZero L] {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {A : Ω → ZMod L × ZMod L → Prop} {s : ℝ} (hs0 : 0 ≤ s) (hs : 16 * Real.exp 1 * s ≤ 1)
    (hP : ∀ Q : Finset (PlaneLink L), ∑ ω with Q ⊆ planeWalls (A ω), ρ ω ≤ s ^ Q.card)
    (a b : ZMod L) {m : ℕ} (hm : m ≤ L) :
    ∑ ω with ¬ (A ω (a, b) ↔ A ω (a + m, b)), ρ ω ≤ 128 * Real.exp 1 * s := by
  set 𝒬 : Finset (Finset (PlaneLink L)) := univ.filter fun Q ↦
    IsConnectedFamily linkPlaquettes Q ∧ ∃ i < m, ((a + (i : ℕ), b), false) ∈ Q ∧
      (i < Q.card ∨ m ≤ i + Q.card) with h𝒬
  set M := Fintype.card (PlaneLink L) + 1
  set u := 8 * Real.exp 1 * s with hu
  have hu0 : 0 ≤ u := by positivity
  have hsub : (univ.filter fun ω ↦ ¬ (A ω (a, b) ↔ A ω (a + m, b))) ⊆
      𝒬.biUnion fun Q ↦ univ.filter fun ω ↦ Q ⊆ planeWalls (A ω) := fun ω hω ↦ by
    obtain ⟨Q, h1, h2, h3⟩ := exists_contour hm (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨Q, mem_filter.2 ⟨mem_univ _, h2, h3⟩, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  calc _ ≤ ∑ ω ∈ 𝒬.biUnion fun Q ↦ univ.filter fun ω ↦ Q ⊆ planeWalls (A ω), ρ ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hρ ω
    _ ≤ ∑ Q ∈ 𝒬, ∑ ω with Q ⊆ planeWalls (A ω), ρ ω := by
        rw [sum_sigma', ← sum_fiberwise_of_maps_to
          (g := fun x : (_ : Finset (PlaneLink L)) × Ω ↦ x.2)
          (t := 𝒬.biUnion fun Q ↦ univ.filter fun ω ↦ Q ⊆ planeWalls (A ω)) fun x hx ↦
            mem_biUnion.2 ⟨x.1, mem_sigma.1 hx⟩]
        refine sum_le_sum fun ω hω ↦ ?_
        obtain ⟨Q, hQ, h⟩ := mem_biUnion.1 hω
        have hmem : (⟨Q, ω⟩ : (_ : Finset (PlaneLink L)) × Ω) ∈
            𝒬.sigma fun Q ↦ univ.filter fun ω ↦ Q ⊆ planeWalls (A ω) := mem_sigma.2 ⟨hQ, h⟩
        refine single_le_sum (f := fun x : (_ : Finset (PlaneLink L)) × Ω ↦ ρ x.2)
          (a := ⟨Q, ω⟩) (fun x _ ↦ hρ x.2) ?_
        exact mem_filter.2 ⟨hmem, rfl⟩
    _ ≤ ∑ Q ∈ 𝒬, s ^ Q.card := sum_le_sum fun Q _ ↦ hP Q
    _ = ∑ k ∈ range M, ∑ Q ∈ 𝒬 with Q.card = k, s ^ Q.card :=
        (sum_fiberwise_of_maps_to (fun Q _ ↦ mem_range.2 (Nat.lt_succ_of_le (card_le_univ Q)))
          _).symm
    _ ≤ ∑ k ∈ range M, 4 * ((k : ℝ) * u ^ k) := sum_le_sum fun k _ ↦ by
        rw [sum_congr rfl fun Q hQ ↦ by rw [(mem_filter.1 hQ).2], sum_const, nsmul_eq_mul]
        have h := card_contours_le a b m k
        rw [show 4 * ((k : ℝ) * u ^ k) = 4 * k * (8 * Real.exp 1) ^ k * s ^ k by
          rw [hu, mul_pow]; ring]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (by positivity)
        refine Nat.cast_le.2 (card_le_card fun Q hQ ↦ ?_)
        obtain ⟨h1, h2⟩ := mem_filter.1 hQ
        exact mem_filter.2 ⟨mem_univ _, h2, (mem_filter.1 h1).2⟩
    _ ≤ 4 * (4 * u) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_mul_pow_le hu0 (by rw [hu]; linarith) M) (by norm_num)
    _ = _ := by rw [hu]; ring

end LGT
