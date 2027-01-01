/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorusRows
import LGTLean.Gauge.Lattices.TorusSublattices

/-!
# Rectangular loops on a torus

The horizontal and vertical paths of a rectangular torus, the rectangle of width `w` and height `h`
with a given lower left corner, and the comparison with the rectangles of the cyclic cover
(`LGT.Lattice.Path.rectangle`): in the torus with `N k` rows, as a ring of `N` blocks of `k` rows
(`LGT.rectangularTorusCover`), the rectangle with the lower left corner in the last row of the block
`0` and the height `k T` is the rectangle of the cover over `T` layers.

The torus with `M` columns and `N` rows, for even `M` and `N`, has the chessboard pattern of its
vertices (`LGT.chessboard`), and a block with an even number of rows has the same pattern.

These are the rectangles "of dimensions `l₁ × l₂`" of Zohar, Wahl, Burrello and Cirac,
arXiv:1607.08115, `SU2PEPS.tex`, line 1525.

## Main definitions

* `LGT.rightPath`, `LGT.upPath`, `LGT.rectangleLoop` — the paths.
* `LGT.chessboard` — the pattern of the two sublattices.

## Main results

* `LGT.holonomy_rightPath`, `LGT.holonomy_upPath`, `LGT.holonomy_rectangleLoop` — holonomies.
* `LGT.holonomy_rectangleLoop_eq_rectangle` — the comparison with the cyclic cover.
* `LGT.chessboard_dst`, `LGT.chessboard_blockVertex` — the pattern.
-/

namespace LGT

open Lattice.Path

variable {M N k : ℕ}

/-! ### Straight paths -/

/-- **The horizontal path** of `w` steps to the right from the vertex `x`. -/
def rightPath : ∀ (w : ℕ) (x : ZMod M × ZMod N),
    (rectangularTorus M N).Path x (x.1 + (w : ZMod M), x.2)
  | 0, x => (nil x).cast rfl (by simp)
  | w + 1, x => (forward (Λ := rectangularTorus M N) (x, false)
      (rightPath w (x.1 + 1, x.2))).cast rfl
      (by simp [add_assoc, add_comm (1 : ZMod M)])

/-- **The vertical path** of `h` steps up from the vertex `x`. -/
def upPath : ∀ (h : ℕ) (x : ZMod M × ZMod N),
    (rectangularTorus M N).Path x (x.1, x.2 + (h : ZMod N))
  | 0, x => (nil x).cast rfl (by simp)
  | h + 1, x => (forward (Λ := rectangularTorus M N) (x, true)
      (upPath h (x.1, x.2 + 1))).cast rfl
      (by simp [add_assoc, add_comm (1 : ZMod N)])

/-- **The rectangle** of width `w` and height `h` with the lower left corner `x`, traversed
counterclockwise. -/
def rectangleLoop (x : ZMod M × ZMod N) (w h : ℕ) : (rectangularTorus M N).Path x x :=
  (((rightPath w x).append (upPath h (x.1 + (w : ZMod M), x.2))).append
    (rightPath w (x.1, x.2 + (h : ZMod N))).reverse).append (upPath h x).reverse

theorem steps_rightPath (w : ℕ) (x : ZMod M × ZMod N) :
    (rightPath w x).steps = (List.range w).map fun i : ℕ ↦ (((x.1 + i, x.2), false), false) := by
  induction w generalizing x with
  | zero =>
    rw [rightPath, steps_cast]
    rfl
  | succ w ih =>
    rw [rightPath, steps_cast, steps_forward, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp [Function.comp_def, add_assoc, add_comm (1 : ZMod M)]

theorem steps_upPath (h : ℕ) (x : ZMod M × ZMod N) :
    (upPath h x).steps = (List.range h).map fun i : ℕ ↦ (((x.1, x.2 + i), true), false) := by
  induction h generalizing x with
  | zero =>
    rw [upPath, steps_cast]
    rfl
  | succ h ih =>
    rw [upPath, steps_cast, steps_forward, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp [Function.comp_def, add_assoc, add_comm (1 : ZMod N)]

section Holonomy

variable {G : Type*} [Group G]

/-- The holonomy of a horizontal path is the product of the link variables. -/
theorem holonomy_rightPath (g : (ZMod M × ZMod N) × Bool → G) (w : ℕ) (x : ZMod M × ZMod N) :
    (rightPath w x).holonomy g =
      ((List.range w).map fun i : ℕ ↦ g ((x.1 + i, x.2), false)).prod := by
  induction w generalizing x with
  | zero =>
    rw [rightPath, holonomy_cast]
    rfl
  | succ w ih =>
    rw [rightPath, holonomy_cast, holonomy, ih, List.prod_range_succ']
    simp [add_assoc, add_comm (1 : ZMod M)]

/-- The holonomy of a vertical path is the product of the link variables. -/
theorem holonomy_upPath (g : (ZMod M × ZMod N) × Bool → G) (h : ℕ) (x : ZMod M × ZMod N) :
    (upPath h x).holonomy g =
      ((List.range h).map fun i : ℕ ↦ g ((x.1, x.2 + i), true)).prod := by
  induction h generalizing x with
  | zero =>
    rw [upPath, holonomy_cast]
    rfl
  | succ h ih =>
    rw [upPath, holonomy_cast, holonomy, ih, List.prod_range_succ']
    simp [add_assoc, add_comm (1 : ZMod N)]

/-- A vertical path in two parts. -/
theorem holonomy_upPath_add (g : (ZMod M × ZMod N) × Bool → G) (h h' : ℕ)
    (x : ZMod M × ZMod N) :
    (upPath (h + h') x).holonomy g =
      (upPath h x).holonomy g * (upPath h' (x.1, x.2 + (h : ZMod N))).holonomy g := by
  rw [holonomy_upPath, holonomy_upPath, holonomy_upPath, List.range_add, List.map_append,
    List.prod_append, List.map_map]
  simp [Function.comp_def, add_assoc]

theorem holonomy_rectangleLoop (g : (ZMod M × ZMod N) × Bool → G) (x : ZMod M × ZMod N)
    (w h : ℕ) :
    (rectangleLoop x w h).holonomy g =
      (rightPath w x).holonomy g * (upPath h (x.1 + (w : ZMod M), x.2)).holonomy g *
        ((rightPath w (x.1, x.2 + (h : ZMod N))).holonomy g)⁻¹ * ((upPath h x).holonomy g)⁻¹ := by
  rw [rectangleLoop, holonomy_append, holonomy_append, holonomy_append, holonomy_reverse,
    holonomy_reverse]

end Holonomy

/-! ### The chessboard pattern -/

/-- **The even sublattice of the chessboard pattern** of a torus with even side lengths. -/
def chessboard (M N : ℕ) (x : ZMod M × ZMod N) : Prop :=
  Even (x.1.val + x.2.val)

instance : DecidablePred (chessboard M N) := fun x ↦
  inferInstanceAs (Decidable (Even (x.1.val + x.2.val)))

private theorem even_val_add_one {L : ℕ} [NeZero L] (hL : Even L) (a : ZMod L) :
    Even (a + 1).val ↔ ¬Even a.val := by
  by_cases h : a + 1 = 0
  · have h1 : a.val + 1 = L := by
      refine le_antisymm (ZMod.val_lt a) (Nat.le_of_dvd (Nat.succ_pos _) ?_)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add_one, ZMod.natCast_zmod_val, h]
    have h2 : Even (a.val + 1) := by
      rw [h1]
      exact hL
    rw [h, ZMod.val_zero]
    exact ⟨fun _ ↦ Nat.even_add_one.mp h2, fun _ ↦ Even.zero⟩
  · have h1 : a.val + 1 ≠ L := fun h' ↦ h (by
      rw [← ZMod.natCast_zmod_val a, ← Nat.cast_add_one, h', ZMod.natCast_self])
    have h2 := ZMod.val_lt a
    have h3 : (a + 1).val = a.val + 1 := by
      rw [← ZMod.val_natCast_of_lt (show a.val + 1 < L by omega), Nat.cast_add_one,
        ZMod.natCast_zmod_val]
    rw [h3, Nat.even_add_one]

/-- **Every link of a torus with even side lengths joins the two sublattices.** -/
theorem chessboard_dst [NeZero M] [NeZero N] (hM : Even M) (hN : Even N)
    (e : (ZMod M × ZMod N) × Bool) :
    chessboard M N ((rectangularTorus M N).dst e) ↔
      ¬chessboard M N ((rectangularTorus M N).src e) := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e
  · change Even ((a + 1).val + b.val) ↔ ¬Even (a.val + b.val)
    rw [Nat.even_add, Nat.even_add, even_val_add_one hM]
    tauto
  · change Even (a.val + (b + 1).val) ↔ ¬Even (a.val + b.val)
    rw [Nat.even_add, Nat.even_add, even_val_add_one hN]
    tauto

/-- **A block with an even number of rows has the pattern of the torus.** -/
theorem chessboard_blockVertex [NeZero k] [NeZero N] (hk : Even k)
    (x : (ZMod M × ZMod k) × ZMod N) :
    chessboard M (N * k) (blockVertex M k N x) ↔ chessboard M k x.1 := by
  obtain ⟨⟨a, b⟩, j⟩ := x
  have h1 : (blockRow (b, j) : ZMod (N * k)).val = b.val + k * j.val := by
    refine ZMod.val_natCast_of_lt ?_
    have h1 := ZMod.val_lt b
    have h2 : k * (j.val + 1) ≤ k * N := Nat.mul_le_mul_left k (ZMod.val_lt j)
    rw [mul_comm N k]
    rw [mul_add_one] at h2
    change b.val + k * j.val < k * N
    omega
  change Even (a.val + (blockRow (b, j) : ZMod (N * k)).val) ↔ Even (a.val + b.val)
  rw [h1, ← add_assoc, Nat.even_add]
  simp [hk.mul_right]

/-! ### Comparison with the cyclic cover -/

section Cover

variable [NeZero k]

/-- **The vertical path that closes the last row of a block with the row `0`**: from the target of
the vertical link at the vertex `(a, -1)` up to its source. -/
def closingPath (a : ZMod M) :
    (rectangularTorus M k).Path ((rectangularTorus M k).dst ((a, -1), true))
      ((rectangularTorus M k).src ((a, -1), true)) :=
  (upPath (k - 1) (a, -1 + 1)).cast rfl (by
    rw [Nat.cast_sub NeZero.one_le]
    simp)

omit [NeZero k] in
theorem mem_rowCut (a : ZMod M) : ((a, (-1 : ZMod k)), true) ∈ rowCut M k :=
  ⟨rfl, neg_add_cancel 1⟩

theorem closingPath_notMem (a : ZMod M) :
    ∀ i ∈ (closingPath (k := k) a).steps, i.1 ∉ rowCut M k := by
  intro i hi
  rw [closingPath, steps_cast, steps_upPath] at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rintro ⟨-, h⟩
  have h1 : ((j + 1 : ℕ) : ZMod k) = 0 := by simpa using h
  have h2 := Nat.le_of_dvd (Nat.succ_pos j) ((ZMod.natCast_eq_zero_iff _ _).mp h1)
  have h3 := List.mem_range.mp hj
  omega

omit [NeZero k] in
theorem rightPath_notMem (w : ℕ) (x : ZMod M × ZMod k) :
    ∀ i ∈ (rightPath w x).steps, i.1 ∉ rowCut M k := by
  intro i hi
  rw [steps_rightPath] at hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
  exact fun h ↦ Bool.false_ne_true h.1

variable [NeZero N] {G : Type*} [Group G]

omit [NeZero k] in
private theorem natCast_block (r i : ℕ) :
    ((r + k * (i : ZMod N).val : ℕ) : ZMod (N * k)) = ((r + k * i : ℕ) : ZMod (N * k)) := by
  rw [ZMod.natCast_eq_natCast_iff, mul_comm N k]
  refine Nat.ModEq.add_left _ (Nat.ModEq.mul_left' k ?_)
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

private theorem val_neg_one' : (-1 : ZMod k).val = k - 1 := by
  have h : ((k - 1 : ℕ) : ZMod k) = -1 := by
    rw [Nat.cast_sub NeZero.one_le]
    simp
  rw [← h, ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos k) one_pos)]

/-- One step of a line in the cyclic cover is a vertical path of `k` steps in the torus. -/
theorem holonomy_columnStep_eq_upPath (g : (ZMod M × ZMod (N * k)) × Bool → G) (a : ZMod M)
    (i : ℕ) :
    (forward (Λ := rectangularTorus M k) ((a, -1), true) (closingPath a)).holonomy
        (fun e ↦ g (blockLink M k N (e, (i : ZMod N) + 1))) =
      (upPath k (a, ((k - 1 + k * i : ℕ) : ZMod (N * k)))).holonomy g := by
  have h0 : blockLink M k N (((a, -1), true), (i : ZMod N) + 1) =
      ((a, ((k - 1 + k * i : ℕ) : ZMod (N * k))), true) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    simp only [blockLink, Equiv.coe_fn_mk, ite_eq_left (mem_rowCut a), blockVertex_apply, blockRow,
      add_sub_cancel_right, val_neg_one', natCast_block]
  have h1 : ∀ j ∈ List.range (k - 1),
      g (blockLink M k N (((a, -1 + 1 + (j : ZMod k)), true), (i : ZMod N) + 1)) =
        g ((a, ((k - 1 + k * i : ℕ) : ZMod (N * k)) + ((j + 1 : ℕ) : ZMod (N * k))), true) := by
    intro j hj
    have hj := List.mem_range.mp hj
    have h2 : ((a, (j : ZMod k)), true) ∉ rowCut M k := by
      rintro ⟨-, h⟩
      have h4 := Nat.le_of_dvd (Nat.succ_pos j) ((ZMod.natCast_eq_zero_iff _ _).mp
        ((Nat.cast_add_one j).trans h))
      omega
    rw [neg_add_cancel, zero_add]
    refine congrArg g (Prod.ext (Prod.ext rfl ?_) rfl)
    simp only [blockLink, Equiv.coe_fn_mk, ite_eq_right h2, blockVertex_apply, blockRow,
      ZMod.val_natCast_of_lt (show j < k by omega)]
    rw [← Nat.cast_add_one, natCast_block, ← Nat.cast_add]
    congr 1
    have := NeZero.pos k
    rw [mul_add_one]
    omega
  have h5 : ∀ m : ℕ, 1 ≤ m → ∀ F : ℕ → G, ((List.range m).map F).prod =
      F 0 * ((List.range (m - 1)).map fun j ↦ F (j + 1)).prod := by
    intro m hm F
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [List.prod_range_succ']
    rfl
  rw [holonomy, h0, closingPath, holonomy_cast, holonomy_upPath, List.map_congr_left h1,
    holonomy_upPath]
  rw [h5 k NeZero.one_le]
  simp

/-- A horizontal path in the last row of a layer of the cyclic cover is a horizontal path of the
torus. -/
theorem holonomy_rightPath_eq_rightPath (g : (ZMod M × ZMod (N * k)) × Bool → G) (a : ZMod M)
    (w i : ℕ) :
    (rightPath w (a, (-1 : ZMod k))).holonomy (fun e ↦ g (blockLink M k N (e, (i : ZMod N)))) =
      (rightPath w (a, ((k - 1 + k * i : ℕ) : ZMod (N * k)))).holonomy g := by
  rw [holonomy_rightPath, holonomy_rightPath]
  refine congrArg List.prod (List.map_congr_left fun j _ ↦ congrArg g ?_)
  have h2 : ((a + (j : ZMod M), (-1 : ZMod k)), false) ∉ rowCut M k :=
    fun h ↦ Bool.false_ne_true h.1
  refine Prod.ext (Prod.ext rfl ?_) rfl
  simp only [blockLink, Equiv.coe_fn_mk, ite_eq_right h2, blockVertex_apply, blockRow,
    val_neg_one', natCast_block]

/-- **A line over `T` layers of the cyclic cover is a vertical path of `k T` steps.** -/
theorem prod_holonomy_columnStep (g : (ZMod M × ZMod (N * k)) × Bool → G) (a : ZMod M) (T : ℕ) :
    ((List.range T).map fun i : ℕ ↦
      (forward (Λ := rectangularTorus M k) ((a, -1), true) (closingPath a)).holonomy
        fun e ↦ g (blockLink M k N (e, (i : ZMod N) + 1))).prod =
      (upPath (k * T) (a, ((k - 1 : ℕ) : ZMod (N * k)))).holonomy g := by
  induction T with
  | zero =>
    rw [holonomy_upPath]
    simp
  | succ T ih =>
    have h := holonomy_columnStep_eq_upPath g a T
    rw [Nat.cast_add] at h
    rw [List.prod_range_succ, ih, h, mul_add_one, holonomy_upPath_add]

/-- **The rectangles of the torus with `N k` rows are those of the cyclic cover**: the rectangle of
width `w` and height `k T` with the lower left corner `(a, k - 1)` has the holonomy of the rectangle
over `T` layers with the vertical lines above `a` and `a + w`. -/
theorem holonomy_rectangleLoop_eq_rectangle (g : (ZMod M × ZMod (N * k)) × Bool → G) (a : ZMod M)
    (w T : ℕ) :
    (rectangleLoop (a, ((k - 1 : ℕ) : ZMod (N * k))) w (k * T)).holonomy g =
      (rectangle (mem_rowCut a) (closingPath a) (closingPath_notMem a)
        (mem_rowCut (a + (w : ZMod M))) (closingPath (a + (w : ZMod M)))
        (closingPath_notMem _) (rightPath w (a, -1)) (rightPath w (a, -1))
        (rightPath_notMem w _) (rightPath_notMem w _) N T).holonomy
          fun e ↦ g (blockLink M k N e) := by
  have h0 := holonomy_rightPath_eq_rightPath (k := k) (N := N) g a w 0
  have h1 := holonomy_rightPath_eq_rightPath (k := k) (N := N) g a w T
  rw [Nat.cast_zero, mul_zero, add_zero] at h0
  rw [Nat.cast_add] at h1
  rw [holonomy_rectangle, prod_holonomy_columnStep, prod_holonomy_columnStep, h0, h1,
    holonomy_rectangleLoop]

end Cover

end LGT
