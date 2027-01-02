/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreeRegisters
import LGTLean.Net.UpdateSchedule

/-!
# A parallel order of the updates for the tree coordinates of the torus

Setting: the `L × L` square torus with vertices `(x, y) ∈ (ℤ/L)²` and links `(x, y, false)` to
`(x + 1, y)` and `(x, y, true)` to `(x, y + 1)`, with an element of a group `G` on every link. The
map `unpack` computes the configuration of the links from coordinates adapted to a spanning tree
(`LGTLean/Models/PureGauge/TreeRegisters.lean`). The output at a link `e` depends on the
coordinates of `e` and of the tree links that end at the two ends of `e`; these links form
`reads e`.

To compute all outputs in place, every link gets a time (`clock`). An output may be written only
when no later update needs the old value: if `f ∈ reads e` then `clock e ≤ clock f`. Cut the rows
and columns into `n = ⌈L/r⌉` groups (`chunks`) of at most `r` neighbouring ones. The updates are
done in three passes of `n` steps each:

* the vertical links outside the column `x = 0`, by groups of rows with increasing `y`;
* the horizontal links, by groups of columns with decreasing `x`;
* the vertical links of the column `x = 0`, by groups of rows with decreasing `y`, from the leaves
  of the tree to its root.

Within a step the links are divided into blocks (`slot`) by the group of the other coordinate. Two
links of the same step that read a common coordinate lie in the same block, also across the
periodic boundary, so the blocks of a step can be updated simultaneously. There are `2 n² + n`
blocks in total.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.chunks`, `LGT.QuantumDouble.TreeRegisters.clock`,
  `LGT.QuantumDouble.TreeRegisters.slot`, `LGT.QuantumDouble.TreeRegisters.slots`

## Main results

* `LGT.QuantumDouble.TreeRegisters.clock_mono`, `LGT.QuantumDouble.TreeRegisters.same_slot`,
  `LGT.QuantumDouble.TreeRegisters.slots_sum`
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {r : ℕ}

/-- The number `⌊(L - 1) / r⌋ + 1 = ⌈L / r⌉` of groups of `r` neighbouring rows, for `L, r ≥ 1`.
-/
def chunks (L r : ℕ) := (L - 1) / r + 1

theorem val_div_lt (x : ZMod L) (r : ℕ) : x.val / r < chunks L r :=
  Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt x.val_lt))

/-- The step in which the output at the link `e` is computed. With `n = chunks L r`: `⌊y/r⌋` for
the vertical links with `x ≠ 0`, `n + (n - 1 - ⌊x/r⌋)` for the horizontal links, and
`2 n + (n - 1 - ⌊y/r⌋)` for the vertical links with `x = 0`. -/
def clock (r : ℕ) (e : ℰ) : ℕ :=
  let N := chunks L r
  if e.2 then
    if e.1.1 = 0 then 2 * N + (N - 1 - e.1.2.val / r) else e.1.2.val / r
  else N + (N - 1 - e.1.1.val / r)

/-- The block of a link within its step: the group of columns of a vertical link, and the group of
rows of a horizontal one. -/
def slot (r : ℕ) (e : ℰ) : ℕ := if e.2 then e.1.1.val / r else e.1.2.val / r

/-- The number of blocks in step `t`: `n = chunks L r` in the first two passes, and one in the
last pass, which updates a single column. -/
def slots (L r t : ℕ) := if t < 2 * chunks L r then chunks L r else 1

/-- There are `2 n² + n` blocks in the `3 n` steps together, `n = chunks L r`. -/
theorem slots_sum (L r : ℕ) :
    ∑ t ∈ range (3 * chunks L r), slots L r t = 2 * chunks L r ^ 2 + chunks L r := by
  let N := chunks L r
  rw [show 3 * chunks L r = 2 * N + N by unfold N; omega, sum_range_add]
  have h1 : ∑ i ∈ range (2 * N), slots L r i = ∑ _ ∈ range (2 * N), N :=
    sum_congr rfl fun i hi ↦ ite_eq_left (mem_range.1 hi)
  have h2 : ∑ i ∈ range N, slots L r (2 * N + i) = ∑ _ ∈ range N, 1 :=
    sum_congr rfl fun i _ ↦ ite_eq_right (not_lt_of_ge (Nat.le_add_right ..))
  rw [h1, h2]
  simp only [sum_const, card_range, smul_eq_mul, N]
  ring

private theorem sub_one {x : ZMod L} (hx : x ≠ 0) (r : ℕ) :
    (x - 1).val / r ≤ x.val / r := by
  apply Nat.div_le_div_right
  have h := val_add_one_of_ne_zero (x := x - 1) (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at h
  omega

theorem clock_lt (e : ℰ) (r : ℕ) : clock r e < 3 * chunks L r := by
  have := val_div_lt e.1.2 r
  have := Nat.zero_le (e.1.1.val / r)
  have := Nat.zero_le (e.1.2.val / r)
  dsimp only [clock]
  split_ifs <;> omega

theorem slot_lt (e : ℰ) (r : ℕ) : slot r e < slots L r (clock r e) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  have := val_div_lt x r
  have := val_div_lt y r
  have := Nat.zero_le (x.val / r)
  have := Nat.zero_le (y.val / r)
  cases d
  · simp only [slot, clock, slots, Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  · by_cases hx : x = 0
    · simp [slot, clock, slots, hx]
    · simp [slot, clock, slots, hx]
      split <;> omega

/-- If the output at `e` depends on the coordinate at `f`, then `f` is updated in the same step as
`e` or later, so the old value is still present. -/
theorem clock_mono {e f : ℰ} (hf : f ∈ reads e) (r : ℕ) : clock r e ≤ clock r f := by
  rcases mem_reads.1 hf with rfl | h | h
  · exact le_rfl
  · obtain ⟨hne, rfl⟩ := mem_control.1 h
    rcases e with ⟨⟨x, y⟩, d⟩
    have := val_div_lt x r
    have := val_div_lt y r
    have := Nat.zero_le (x.val / r)
    have := Nat.zero_le (y.val / r)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy ↦ hne (Prod.ext hx hy)
      have := sub_one hy r
      cases d <;> simp [clock, parent, hx] <;> omega
    · have := sub_one hx r
      cases d <;> simp [clock, parent, hx] <;> omega
  · obtain ⟨_, rfl⟩ := mem_control.1 h
    rcases e with ⟨⟨x, y⟩, d⟩
    have := val_div_lt x r
    have := val_div_lt y r
    have := Nat.zero_le (x.val / r)
    have := Nat.zero_le (y.val / r)
    cases d
    · by_cases hx : x + 1 = 0 <;> simp [parent, clock, hx]
      omega
    · by_cases hx : x = 0 <;> simp [parent, clock, hx]
      omega

/-- Two links updated in the same step have the same direction, and lie in the same group of rows
if they are vertical, of columns if they are horizontal. -/
theorem clock_eq {e f : ℰ} (h : clock r e = clock r f) :
    e.2 = f.2 ∧ (if e.2 then e.1.2.val / r = f.1.2.val / r
      else e.1.1.val / r = f.1.1.val / r) := by
  rcases e with ⟨⟨x, y⟩, b⟩
  rcases f with ⟨⟨u, v⟩, c⟩
  have := val_div_lt x r
  have := val_div_lt y r
  have := Nat.zero_le (x.val / r)
  have := Nat.zero_le (y.val / r)
  have := Nat.zero_le (u.val / r)
  have := Nat.zero_le (v.val / r)
  have := val_div_lt u r
  have := val_div_lt v r
  cases b <;> cases c <;> simp only [clock, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    (try split_ifs at h) <;> simp only [true_and, reduceCtorEq, false_and] <;> omega

omit [NeZero L] in
private theorem transverse {e z : ℰ} (h : z ∈ reads e) (r : ℕ) :
    slot r e = if e.2 then ((squareTorus L).dst z).1.val / r
      else ((squareTorus L).dst z).2.val / r := by
  rcases mem_reads.1 h with rfl | h | h
  · rcases z with ⟨v, b⟩
    cases b <;> rfl
  · rw [(mem_control.1 h).2, parent_dst]
    rfl
  · rw [(mem_control.1 h).2, parent_dst]
    rcases e with ⟨v, b⟩
    cases b <;> rfl

/-- If two links are updated in the same step and both outputs depend on the coordinate at `z`,
then they lie in the same block. -/
theorem same_slot {e f z : ℰ} (h : clock r e = clock r f)
    (he : z ∈ reads e) (hf : z ∈ reads f) : slot r e = slot r f := by
  rw [transverse he, transverse hf, (clock_eq h).1]

/-- Two links in the same block of the same step have starting points in the same group of columns
and in the same group of rows. -/
theorem same_tile {e f : ℰ} (h : clock r e = clock r f) (hs : slot r e = slot r f) :
    e.1.1.val / r = f.1.1.val / r ∧ e.1.2.val / r = f.1.2.val / r := by
  obtain ⟨he, hc⟩ := clock_eq h
  simp only [slot, ← he] at hs
  split at hc <;> rename_i h'
  · simp only [h', ↓reduceIte] at hs
    exact ⟨hs, hc⟩
  · simp only [h'] at hs
    exact ⟨hc, hs⟩

end LGT.QuantumDouble.TreeRegisters

end
