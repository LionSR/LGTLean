/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNetPropagation
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# Balls of overlapping supports and schedules of disjoint gates

Let `S(k)` be the supports of the terms of an interaction. Two terms are neighbours if their
supports meet. This file is about the regions of the terms that are reached from a region in fewer
than `R` steps (`ManyBody.LocalNet.ballRegion`), on which the gates of a circuit act.

* `ManyBody.LocalNet.ballRegion_ballRegion_subset` — balls with respect to balls are contained in
  balls with respect to the original supports.
* `ManyBody.LocalNet.exists_isSchedule` — the gates on the balls of radius `r` can be applied in
  `m + 1` layers of gates on disjoint regions, if every ball meets at most `m` others.
* `ManyBody.LocalNet.card_filter_not_disjoint_ballRegion_le`,
  `ManyBody.LocalNet.card_filter_not_disjoint_ballRegion_le_of_pos` — the number of the balls that
  meet a given one, in general and for supports with positions in `ℤ^d`, where it grows with a power
  of `r` only.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Finset

noncomputable section

namespace ManyBody

namespace LocalNet

section Balls

variable {V K : Type*} [DecidableEq V] [DecidableEq K] {S : K → Finset V} [IsLocallyFinite S]
  {Y : Finset V} {R : ℕ}

/-! ### The region of a ball -/

variable (S) in
/-- **The region of the terms reached from `Y` in fewer than `R` steps** through overlapping
supports, together with `Y`. -/
def ballRegion (Y : Finset V) (R : ℕ) : Finset V :=
  Y ∪ (ball S Y R).biUnion S

theorem subset_ballRegion (Y : Finset V) (R : ℕ) : Y ⊆ ballRegion S Y R :=
  subset_union_left

theorem support_subset_ballRegion {Y : Finset V} {R : ℕ} {k : K}
    (hk : k ∈ ball S Y R) : S k ⊆ ballRegion S Y R :=
  (subset_biUnion_of_mem S hk).trans subset_union_right

/-- A term that is not reached in `R` steps does not meet the region of the terms reached in fewer
than `R` steps. -/
theorem disjoint_ballRegion {Y : Finset V} {R : ℕ} {k : K}
    (hk : R + 1 ≤ depth S Y (R + 1) k) : Disjoint (S k) (ballRegion S Y R) := by
  rw [ballRegion, disjoint_union_right, disjoint_biUnion_right]
  refine ⟨disjoint_of_one_le_depth (R := R + 1) (by omega), fun j hj ↦ ?_⟩
  by_contra h1
  have h2 := depth_le_succ (S := S) (Y := Y) (R := R + 1) (mem_near.2 h1)
  have h3 : depth S Y (R + 1) j < R :=
    (mem_ball.1 hj).elim fun r h ↦ (depth_le_of_mem h.2).trans_lt h.1
  omega

/-! ### Balls that meet -/

omit [DecidableEq V] in
theorem reach_subset_reach_succ (r : ℕ) : reach S Y r ⊆ reach S Y (r + 1) := fun k hk ↦ by
  refine mem_reach_succ.2 ⟨k, hk, mem_near.2 fun h ↦ ?_⟩
  rw [disjoint_self, bot_eq_empty] at h
  cases r with
  | zero => exact mem_reach_zero.1 hk (by rw [h]; exact disjoint_empty_left Y)
  | succ r =>
    obtain ⟨j, -, hj⟩ := mem_reach_succ.1 hk
    exact mem_near.1 hj (by rw [h]; exact disjoint_empty_right _)

omit [DecidableEq V] in
theorem reach_mono {r r' : ℕ} (h : r ≤ r') : reach S Y r ⊆ reach S Y r' :=
  monotone_nat_of_le_succ (f := reach S Y) reach_subset_reach_succ h

omit [DecidableEq V] in
theorem ball_subset_reach (R : ℕ) : ball S Y R ⊆ reach S Y R := fun _ hk ↦
  (mem_ball.1 hk).elim fun _ h ↦ reach_mono h.1.le h.2

/-- A term that meets the region of the ball is reached in `R` steps. -/
theorem mem_reach_of_mem_ballRegion {R : ℕ} {v : V} (hv : v ∈ ballRegion S Y R) {k : K}
    (hk : v ∈ S k) : k ∈ reach S Y R := by
  rcases mem_union.1 hv with h | h
  · exact reach_mono (Nat.zero_le R) (mem_reach_zero.2 (not_disjoint_iff.2 ⟨v, hk, h⟩))
  · obtain ⟨a, ha, hva⟩ := mem_biUnion.1 h
    obtain ⟨r, hr, har⟩ := mem_ball.1 ha
    exact reach_mono hr (mem_reach_succ.2 ⟨a, har, mem_near.2 (not_disjoint_iff.2 ⟨v, hva, hk⟩)⟩)

omit [DecidableEq V] in
/-- The steps can be followed backwards. -/
theorem mem_reach_of_mem_reach {l : K} {r : ℕ} :
    ∀ {a : K} {m : ℕ}, a ∈ reach S (S l) r → a ∈ reach S Y m → l ∈ reach S Y (m + r + 1) := by
  induction r with
  | zero =>
    intro a m h1 h2
    exact mem_reach_succ.2 ⟨a, h2, mem_near.2 (mem_reach_zero.1 h1)⟩
  | succ r ih =>
    intro a m h1 h2
    obtain ⟨b, hb, hab⟩ := mem_reach_succ.1 h1
    have h3 := ih hb (mem_reach_succ.2 ⟨a, h2, mem_near_comm.1 hab⟩)
    rwa [show m + 1 + r + 1 = m + (r + 1) + 1 by ring] at h3

/-- The balls of radius `R` about `S(k)` and `S(l)` meet only if `l` is reached from `S(k)` in `2 R`
steps. -/
theorem mem_reach_of_not_disjoint {R : ℕ} {k l : K}
    (h : ¬Disjoint (ballRegion S (S k) R) (ballRegion S (S l) R)) :
    l ∈ reach S (S k) (2 * R) := by
  obtain ⟨v, hk, hl⟩ := not_disjoint_iff.1 h
  rcases mem_union.1 hl with h1 | h1
  · exact reach_mono (by omega) (mem_reach_of_mem_ballRegion hk h1)
  · obtain ⟨a, ha, hva⟩ := mem_biUnion.1 h1
    obtain ⟨r, hr, har⟩ := mem_ball.1 ha
    exact reach_mono (by omega) (mem_reach_of_mem_reach har (mem_reach_of_mem_ballRegion hk hva))

omit [DecidableEq V] in
theorem card_reach_support_le {b : ℕ} (hb : ∀ j, (near S j).card ≤ b) (k : K) (r : ℕ) :
    (reach S (S k) r).card ≤ b ^ (r + 1) := by
  refine (card_reach_le hb r).trans ?_
  rw [pow_succ']
  refine Nat.mul_le_mul_right _ ((card_le_card fun j hj ↦ ?_).trans (hb k))
  rw [mem_near, disjoint_comm]
  exact mem_reach_zero.1 hj

theorem ballRegion_mono {R R' : ℕ} (h : R ≤ R') : ballRegion S Y R ⊆ ballRegion S Y R' :=
  union_subset_union_right (biUnion_subset_biUnion_of_subset_left S
    (biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 h)))

omit [DecidableEq V] in
/-- Steps can be composed. -/
theorem reach_trans {j : K} {y : ℕ} (hj : j ∈ reach S Y y) {x : ℕ} :
    ∀ {a : K}, a ∈ reach S (S j) x → a ∈ reach S Y (x + y + 1) := by
  induction x with
  | zero =>
    intro a ha
    rw [zero_add]
    exact mem_reach_succ.2 ⟨j, hj, mem_near.2 fun h ↦ mem_reach_zero.1 ha h.symm⟩
  | succ x ih =>
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_reach_succ.1 ha
    rw [show x + 1 + y + 1 = x + y + 1 + 1 by ring]
    exact mem_reach_succ.2 ⟨b, ih hb, hab⟩

theorem ballRegion_support_subset {x R : ℕ} {l : K} (hl : l ∈ reach S Y x) :
    ballRegion S (S l) R ⊆ ballRegion S Y (x + R + 1) := by
  intro v hv
  rcases mem_union.1 hv with h | h
  · exact support_subset_ballRegion (mem_ball.2 ⟨x, by omega, hl⟩) h
  · obtain ⟨a, ha, hva⟩ := mem_biUnion.1 h
    obtain ⟨r, hr, har⟩ := mem_ball.1 ha
    exact support_subset_ballRegion (mem_ball.2 ⟨_, by omega, reach_trans hl har⟩) hva

/-- **Balls of balls.** With the balls of radius `R` about the supports in the place of the
supports, the balls of radius `r` are contained in the balls of radius `(2 R + 1)(r + 1)` of the
original supports. -/
theorem ballRegion_ballRegion_subset [IsLocallyFinite fun k ↦ ballRegion S (S k) R] (k : K)
    (r : ℕ) : ballRegion (fun k ↦ ballRegion S (S k) R) (ballRegion S (S k) R) r ⊆
      ballRegion S (S k) ((2 * R + 1) * (r + 1)) := by
  have h1 : ∀ r, ∀ l ∈ reach (fun k ↦ ballRegion S (S k) R) (ballRegion S (S k) R) r,
      l ∈ reach S (S k) (2 * R + r * (2 * R + 1)) := fun r ↦ by
    induction r with
    | zero =>
      intro l hl
      rw [zero_mul, add_zero]
      exact mem_reach_of_not_disjoint fun h ↦ mem_reach_zero.1 hl h.symm
    | succ r ih =>
      intro l hl
      obtain ⟨j, hj, hlj⟩ := mem_reach_succ.1 hl
      have h2 := reach_trans (ih j hj) (mem_reach_of_not_disjoint (S := S) (R := R)
        (mem_near (S := fun k ↦ ballRegion S (S k) R) |>.1 hlj))
      rwa [show 2 * R + (2 * R + r * (2 * R + 1)) + 1 = 2 * R + (r + 1) * (2 * R + 1) by ring] at h2
  intro v hv
  rcases mem_union.1 hv with h | h
  · refine ballRegion_mono ?_ h
    nlinarith
  · obtain ⟨a, ha, hva⟩ := mem_biUnion.1 h
    obtain ⟨r', hr', har⟩ := mem_ball.1 ha
    refine ballRegion_mono ?_ (ballRegion_support_subset (h1 r' a har) hva)
    have h2 : r' * (2 * R + 1) + (2 * R + 1) ≤ r * (2 * R + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hr'
    nlinarith

end Balls

/-! ### Layers of disjoint gates -/

section Layers

variable {V K : Type*} [DecidableEq V] [DecidableEq K] (S : K → Finset V) [IsLocallyFinite S]

/-- **A schedule of gates**: a list of layers, every term in exactly one layer, such that the
regions of two terms of the same layer are disjoint. The gate of the term `k` acts on the region
reached from its support in fewer than `r` steps; the gates of one layer can be applied in
parallel. -/
structure IsSchedule (r : ℕ) (layers : List (List K)) : Prop where
  /-- no term occurs twice -/
  nodup : layers.flatten.Nodup
  /-- every term occurs -/
  mem : ∀ k, k ∈ layers.flatten
  /-- the gates of a layer act on disjoint regions -/
  disjoint : ∀ l ∈ layers, l.Pairwise fun j k ↦
    Disjoint (ballRegion S (S j) r) (ballRegion S (S k) r)

variable {S} [Fintype K]

/-- **A schedule with few layers**: if the region of every gate meets the regions of at most `m`
gates, `m + 1` layers are enough, whatever the number of terms. -/
theorem exists_isSchedule {r m : ℕ} (hm : ∀ k, (univ.filter fun l ↦
      ¬Disjoint (ballRegion S (S k) r) (ballRegion S (S l) r)).card ≤ m) :
    ∃ layers : List (List K), layers.length = m + 1 ∧ IsSchedule S r layers := by
  classical
  let G : SimpleGraph K := SimpleGraph.fromRel fun j k ↦
    ¬Disjoint (ballRegion S (S j) r) (ballRegion S (S k) r)
  have hd : ∀ k, G.degree k ≤ m := fun k ↦ by
    refine (card_le_card fun l hl ↦ ?_).trans (hm k)
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj] at hl
    rw [mem_filter]
    rcases hl.2 with h | h
    · exact ⟨mem_univ l, h⟩
    · exact ⟨mem_univ l, fun h' ↦ h h'.symm⟩
  obtain ⟨C⟩ := G.colorable_succ_of_forall_degree_le hd
  refine ⟨(List.finRange _).map fun c ↦ (univ.filter fun k ↦ C k = c).toList, by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
      exact nodup_toList _
    · rw [List.pairwise_map]
      refine (List.nodup_finRange _).imp fun {c c'} hcc' ↦ ?_
      intro k hk hk'
      simp only [mem_toList, mem_filter, mem_univ, true_and] at hk hk'
      exact hcc' (hk.symm.trans hk')
  · intro k
    rw [List.mem_flatten]
    exact ⟨_, List.mem_map.2 ⟨C k, List.mem_finRange _, rfl⟩, by simp⟩
  · intro l hl
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
    refine (nodup_toList _).imp_of_mem fun {j k} hj hk hjk ↦ ?_
    simp only [mem_toList, mem_filter, mem_univ, true_and] at hj hk
    by_contra h
    exact C.valid (SimpleGraph.fromRel_adj _ _ _ |>.2 ⟨hjk, .inl h⟩) (hj.trans hk.symm)

/-- The number of the balls that meet a given one is at most `b^(2r+1)`, if every support meets at
most `b` supports. On a lattice the number grows with a power of `r` only. -/
theorem card_filter_not_disjoint_ballRegion_le {b : ℕ} (hb : ∀ j, (near S j).card ≤ b) (r : ℕ)
    (k : K) : (univ.filter fun l ↦
      ¬Disjoint (ballRegion S (S k) r) (ballRegion S (S l) r)).card ≤ b ^ (2 * r + 1) :=
  (card_le_card fun _ hl ↦ mem_reach_of_not_disjoint (mem_filter.1 hl).2).trans
    (card_reach_support_le hb k (2 * r))

/-- **The number of balls that meet a given one on a lattice.** Let the supports have positions in
`ℤ^d`, such that the coordinates of the positions of two supports that meet differ by at most one,
and let at most `N` supports have the same position. Then at most `N (4 r + 3)^d` balls of radius
`r` meet a given one. -/
theorem card_filter_not_disjoint_ballRegion_le_of_pos {ι : Type*} [Fintype ι] (pos : K → ι → ℤ)
    (hpos : ∀ k l, ¬Disjoint (S k) (S l) → ∀ i, |pos k i - pos l i| ≤ 1) {N : ℕ}
    (hN : ∀ x, (univ.filter fun k ↦ pos k = x).card ≤ N) (r : ℕ) (k : K) :
    (univ.filter fun l ↦ ¬Disjoint (ballRegion S (S k) r) (ballRegion S (S l) r)).card ≤
      N * (4 * r + 3) ^ Fintype.card ι := by
  classical
  have h1 : ∀ m : ℕ, ∀ l ∈ reach S (S k) m, ∀ i, |pos k i - pos l i| ≤ m + 1 := fun m ↦ by
    induction m with
    | zero =>
      intro l hl i
      rw [Nat.cast_zero, zero_add]
      exact hpos k l (fun h ↦ mem_reach_zero.1 hl h.symm) i
    | succ m ih =>
      intro l hl i
      obtain ⟨j, hj, hjl⟩ := mem_reach_succ.1 hl
      have h2 := ih j hj i
      have h3 := hpos j l (mem_near.1 hjl) i
      have h4 := abs_sub_le (pos k i) (pos j i) (pos l i)
      push_cast
      linarith
  set B : Finset (ι → ℤ) := Fintype.piFinset fun i ↦
    Icc (pos k i - (2 * r + 1)) (pos k i + (2 * r + 1)) with hB
  have h2 : (univ.filter fun l ↦ ¬Disjoint (ballRegion S (S k) r) (ballRegion S (S l) r)) ⊆
      B.biUnion fun x ↦ univ.filter fun l ↦ pos l = x := fun l hl ↦ by
    refine mem_biUnion.2 ⟨pos l, Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 ?_,
      mem_filter.2 ⟨mem_univ l, rfl⟩⟩
    have h3 := abs_le.1 (h1 (2 * r) l (mem_reach_of_not_disjoint (mem_filter.1 hl).2) i)
    push_cast at h3
    constructor <;> linarith [h3.1, h3.2]
  have h3 : B.card = (4 * r + 3) ^ Fintype.card ι := by
    rw [hB, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ show _ = 4 * r + 3 by
      rw [Int.card_Icc]
      omega, prod_const, card_univ]
  refine (card_le_card h2).trans (card_biUnion_le.trans ((sum_le_sum fun x _ ↦ hN x).trans ?_))
  rw [sum_const, h3, smul_eq_mul, mul_comm]

end Layers

end LocalNet

end ManyBody
