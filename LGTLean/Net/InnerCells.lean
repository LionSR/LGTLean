/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellBoundary

/-!
# The bad cells that are joined to the outside of a box, and what they reveal

The cells of `LGTLean/Net/SpaceTimeCells.lean`, and the box of the cells with a distance of at most
`n` from `x₀`. For a set `O` of open bonds let `S` be the set of the cells that are joined to the
outside of the box by chains of bad cells, the cells outside included (`LGT.SpaceTime.outCells`). A
cell is *free* if it is joined to `x₀` through faces of cells that are not in `S`, and is not next
to `S` (`LGT.SpaceTime.IsFree`). The bonds of the blocks of the free cells are not revealed, all
others are (`LGT.SpaceTime.revealed`).

* `LGT.SpaceTime.outCells_eq`: **`S` is determined by the revealed bonds and the event that every
  cell next to `S` has an open bond to each free neighbour** (`LGT.SpaceTime.Linked`), which is
  increasing.
* `LGT.SpaceTime.eq_on_columns`: **spins that fit the revealed open bonds are equal on the columns
  of the cells next to `S` that are joined to `x₀`**, if the box does not wrap around the torus.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.BadChains Relation

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M N r : ℕ} [NeZero M] [NeZero N] [NeZero r]

/-! ### Neighbours -/

theorem exists_ne_direction (hd : 1 ≤ d) (k : Option (Fin d)) : ∃ l, k ≠ l := by
  cases k with
  | none => exact ⟨some ⟨0, hd⟩, by simp⟩
  | some i => exact ⟨none, by simp⟩

theorem cellAdj_step (hd : 1 ≤ d) (x : Vertex d M N) (k : Option (Fin d)) :
    CellAdj x (x + step k) := by
  obtain ⟨l, hl⟩ := exists_ne_direction hd k
  exact ⟨x, k, l, hl, .inl rfl, .inr (.inl rfl)⟩

theorem cellAdj_self (hd : 1 ≤ d) (x : Vertex d M N) : CellAdj x x := by
  obtain ⟨l, hl⟩ := exists_ne_direction hd none
  exact ⟨x, none, l, hl, .inl rfl, .inl rfl⟩

/-! ### The slabs -/

theorem slabTime_succ (n : ZMod N) (j : ℕ) : slabTime r n (j + 1) = slabTime r n j + 1 := by
  simp [slabTime, add_assoc]

theorem slabTime_inj {n n' : ZMod N} {j j' : ℕ} (hj : j < r) (hj' : j' < r)
    (h : slabTime r n j = slabTime r n' j') : n = n' :=
  ZMod.val_injective N ((slab_eq_of_slabTime hj rfl).trans (slab_eq_of_slabTime hj' h).symm)

/-- The end of a slab is the beginning of the next one. -/
theorem slabTime_end (n : ZMod N) : slabTime r n r = slabTime r (n + 1) 0 := by
  have h1 : (n.val + 1 : ℕ) ≡ (n + 1).val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_succ, ZMod.natCast_zmod_val]
  have h2 := h1.mul_right' r
  rw [slabTime, slabTime, add_zero, ZMod.natCast_eq_natCast_iff]
  rwa [add_mul, one_mul] at h2

/-- Every time is in a slab. -/
theorem exists_slabTime (t : ZMod (N * r)) :
    ∃ (n : ZMod N) (j : ℕ), j < r ∧ t = slabTime r n j := by
  have hr := NeZero.pos r
  have ht := ZMod.val_lt t
  have h1 : t.val / r < N := Nat.div_lt_of_lt_mul (ht.trans_eq (mul_comm _ _))
  refine ⟨((t.val / r : ℕ) : ZMod N), t.val % r, Nat.mod_lt _ hr, ?_⟩
  rw [slabTime, ZMod.val_natCast_of_lt h1, Nat.div_add_mod', ZMod.natCast_zmod_val]

/-- The vertices of a cell, with the first one of the next slab. -/
def cellColumn (r : ℕ) (z : Vertex d M N) : Set (Vertex d M (N * r)) :=
  {v | ∃ j ≤ r, v = (z.1, slabTime r z.2 j)}

theorem time_mem_cellBlock_iff {z z' : Vertex d M N} {j : ℕ} (hj : j < r) :
    (((z.1, slabTime r z.2 j), none) : Bond d M (N * r)) ∈ cellBlock r z' ↔ z' = z := by
  rw [mem_cellBlock]
  constructor
  · rintro ⟨j', hj', h1, h2 | ⟨i, h2, -⟩⟩
    · exact Prod.ext h2.symm (slabTime_inj hj' hj h1.symm)
    · exact absurd h2 (by simp)
  · rintro rfl
    exact ⟨j, hj, rfl, .inl rfl⟩

theorem space_mem_cellBlock_iff {z z' : Vertex d M N} {j : ℕ} (hj : j < r) (k : Fin d) :
    (((z.1, slabTime r z.2 j), some k) : Bond d M (N * r)) ∈ cellBlock r z' ↔
      z' = z ∨ z' = z + step (some k) := by
  rw [mem_cellBlock]
  constructor
  · rintro ⟨j', hj', h1, h2 | ⟨i, h2, h3⟩⟩
    · exact .inl (Prod.ext h2.symm (slabTime_inj hj' hj h1.symm))
    · obtain rfl : k = i := Option.some.inj h2
      refine .inr (Prod.ext ?_ ?_)
      · change z'.1 = z.1 + Pi.single k 1
        change z.1 = z'.1 - Pi.single k 1 at h3
        rw [h3, sub_add_cancel]
      · change z'.2 = z.2 + 0
        rw [add_zero]
        exact slabTime_inj hj' hj h1.symm
  · rintro (rfl | rfl)
    · exact ⟨j, hj, rfl, .inl rfl⟩
    · refine ⟨j, hj, ?_, .inr ⟨k, rfl, ?_⟩⟩
      · change slabTime r z.2 j = slabTime r (z.2 + 0) j
        rw [add_zero]
      · change z.1 = z.1 + Pi.single k 1 - Pi.single k 1
        rw [add_sub_cancel_right]

/-! ### Free cells and revealed bonds -/

/-- The cell is next to `S`, or in `S`. -/
def NextTo (S : Set (Vertex d M N)) (x : Vertex d M N) : Prop := ∃ s ∈ S, CellAdj s x

/-- **A free cell**: joined to `x₀` outside of `S`, and not next to `S`. -/
def IsFree (S : Set (Vertex d M N)) (x₀ x : Vertex d M N) : Prop := Inner S x₀ x ∧ ¬NextTo S x

theorem Inner.notMem {S : Set (Vertex d M N)} {x₀ x : Vertex d M N} (h₀ : x₀ ∉ S)
    (h : Inner S x₀ x) : x ∉ S := by
  induction h with
  | refl => exact h₀
  | tail _ h _ => exact h.1

/-- The neighbours of a free cell are joined to `x₀` as well. -/
theorem IsFree.inner_step {S : Set (Vertex d M N)} {x₀ x y : Vertex d M N} (hd : 1 ≤ d)
    (h : IsFree S x₀ x) (hxy : ∃ k, y = x + step k ∨ x = y + step k) : Inner S x₀ y := by
  refine h.1.tail ⟨fun hy ↦ h.2 ⟨y, hy, ?_⟩, hxy⟩
  obtain ⟨k, rfl | rfl⟩ := hxy
  · exact (cellAdj_step hd x k).symm
  · exact cellAdj_step hd y k

open scoped Classical in
/-- **The revealed bonds**: those that belong to no block of a free cell. -/
def revealed (r : ℕ) [NeZero r] (S : Set (Vertex d M N)) (x₀ : Vertex d M N) :
    Finset (Bond d M (N * r)) :=
  univ.filter fun e ↦ ∀ z, e ∈ cellBlock r z → ¬IsFree S x₀ z

theorem mem_revealed {S : Set (Vertex d M N)} {x₀ : Vertex d M N} {e : Bond d M (N * r)} :
    e ∈ revealed r S x₀ ↔ ∀ z, e ∈ cellBlock r z → ¬IsFree S x₀ z := by simp [revealed]

theorem time_mem_revealed_iff {S : Set (Vertex d M N)} {x₀ z : Vertex d M N} {j : ℕ} (hj : j < r) :
    (((z.1, slabTime r z.2 j), none) : Bond d M (N * r)) ∈ revealed r S x₀ ↔ ¬IsFree S x₀ z := by
  simp only [mem_revealed, time_mem_cellBlock_iff hj, forall_eq]

theorem space_mem_revealed_iff {S : Set (Vertex d M N)} {x₀ z : Vertex d M N} {j : ℕ} (hj : j < r)
    (k : Fin d) : (((z.1, slabTime r z.2 j), some k) : Bond d M (N * r)) ∈ revealed r S x₀ ↔
      ¬IsFree S x₀ z ∧ ¬IsFree S x₀ (z + step (some k)) := by
  simp only [mem_revealed, space_mem_cellBlock_iff hj, forall_eq_or_imp, forall_eq]

/-- **Every cell next to `S` has an open bond to each free neighbour.** -/
def Linked (S : Set (Vertex d M N)) (x₀ : Vertex d M N) (O : Finset (Bond d M (N * r))) : Prop :=
  ∀ z k, (NextTo S z ∧ z ∉ S ∧ IsFree S x₀ (z + step (some k))) ∨
    (NextTo S (z + step (some k)) ∧ z + step (some k) ∉ S ∧ IsFree S x₀ z) →
      ∃ j < r, ((z.1, slabTime r z.2 j), some k) ∈ O

theorem Linked.mono {S : Set (Vertex d M N)} {x₀ : Vertex d M N} {O O' : Finset (Bond d M (N * r))}
    (h : O ⊆ O') (hO : Linked S x₀ O) : Linked S x₀ O' := fun z k hz ↦
  (hO z k hz).imp fun _ hj ↦ ⟨hj.1, h hj.2⟩

/-! ### The cells that are joined to the outside -/

/-- Bad, or outside of the box. -/
def OutBad (r n : ℕ) (x₀ x : Vertex d M N) (O : Finset (Bond d M (N * r))) : Prop :=
  cellDist x₀ x ≤ n → IsBadCell r x O

/-- **The cells that are joined to the outside of the box by chains of bad cells.** -/
def outCells (n : ℕ) (x₀ : Vertex d M N) (O : Finset (Bond d M (N * r))) : Set (Vertex d M N) :=
  {x | BadReach (OutBad r n x₀) CellAdj O {y | n < cellDist x₀ y} x}

variable {n : ℕ} {x₀ : Vertex d M N} {O O' : Finset (Bond d M (N * r))}

theorem mem_outCells_of_lt {x : Vertex d M N} (h : n < cellDist x₀ x) : x ∈ outCells n x₀ O :=
  .start h fun h' ↦ absurd h' (not_le.2 h)

/-- A cell next to `S` that is not in `S` is open. -/
theorem isOpenCell_of_nextTo {x : Vertex d M N} (h : NextTo (outCells n x₀ O) x)
    (hx : x ∉ outCells n x₀ O) : IsOpenCell r x O := by
  obtain ⟨s, hs, hsx⟩ := h
  by_contra h1
  exact hx (BadReach.step hs hsx fun _ ↦ h1)

/-- The chains of cells of `S`. -/
theorem exists_chain_of_mem_outCells {s : Vertex d M N} (hs : s ∈ outCells n x₀ O) :
    ∃ s₀, n < cellDist x₀ s₀ ∧
      ReflTransGen (fun x y ↦ y ∈ outCells n x₀ O ∧ CellAdj x y) s₀ s := by
  change BadReach _ _ _ _ _ at hs
  induction hs with
  | @start x h _ => exact ⟨x, h, .refl⟩
  | step h ha hB ih =>
    obtain ⟨s₀, h1, h2⟩ := ih
    exact ⟨s₀, h1, h2.tail ⟨BadReach.step h ha hB, ha⟩⟩

/-- The bonds to the free neighbours are open. -/
theorem linked_self (n : ℕ) (x₀ : Vertex d M N) (O : Finset (Bond d M (N * r))) :
    Linked (outCells n x₀ O) x₀ O := by
  rintro z k (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
  · exact ((isOpenCell_of_nextTo h1 h2).2 k).1
  · obtain ⟨j, hj, h3⟩ := ((isOpenCell_of_nextTo h1 h2).2 k).2
    refine ⟨j, hj, ?_⟩
    change ((z.1 + Pi.single k 1 - Pi.single k 1, slabTime r (z.2 + 0) j), some k) ∈ O at h3
    rwa [add_sub_cancel_right, add_zero] at h3

theorem sub_step_add (z : Vertex d M N) (k : Fin d) :
    ((z.1 - Pi.single k 1, z.2) : Vertex d M N) + step (some k) = z :=
  Prod.ext (sub_add_cancel _ _) (add_zero _)

/-- **The set `S` is determined by what is revealed.** See the module docstring. -/
theorem outCells_eq (hd : 1 ≤ d)
    (h : O' ∩ revealed r (outCells n x₀ O) x₀ = O ∩ revealed r (outCells n x₀ O) x₀)
    (hL : Linked (outCells n x₀ O) x₀ O') : outCells n x₀ O' = outCells n x₀ O := by
  set S := outCells n x₀ O with hS
  have hmem : ∀ e ∈ revealed r S x₀, (e ∈ O' ↔ e ∈ O) := fun e he ↦ by
    have h1 := Finset.ext_iff.1 h e
    simpa only [mem_inter, he, and_true] using h1
  have hnfree : ∀ {z}, NextTo S z → ¬IsFree S x₀ z := fun h h' ↦ h'.2 h
  -- the cells next to `S` are bad for `O'` if and only if they are for `O`
  have key : ∀ z, NextTo S z → (IsOpenCell r z O' ↔ IsOpenCell r z O) := fun z hz ↦ by
    have htime : (∀ j < r, (((z.1, slabTime r z.2 j), none) : Bond d M (N * r)) ∈ O') ↔
        ∀ j < r, (((z.1, slabTime r z.2 j), none) : Bond d M (N * r)) ∈ O :=
      forall₂_congr fun j hj ↦ hmem _ ((time_mem_revealed_iff hj).2 (hnfree hz))
    by_cases hzS : z ∈ S
    · -- the neighbours are next to `S`
      have h1 : ∀ k, ¬IsFree S x₀ (z + step (some k)) := fun k ↦
        hnfree ⟨z, hzS, cellAdj_step hd z _⟩
      have h2 : ∀ k, ¬IsFree S x₀ ((z.1 - Pi.single k 1, z.2) : Vertex d M N) := fun k ↦ by
        refine hnfree ⟨z, hzS, ?_⟩
        have h3 := cellAdj_step hd ((z.1 - Pi.single k 1, z.2) : Vertex d M N) (some k)
        rw [sub_step_add] at h3
        exact h3.symm
      refine and_congr htime (forall_congr' fun k ↦ and_congr
        (exists_congr fun j ↦ and_congr_right fun hj ↦ hmem _
          ((space_mem_revealed_iff hj k).2 ⟨hnfree hz, h1 k⟩))
        (exists_congr fun j ↦ and_congr_right fun hj ↦ hmem _
          ((space_mem_revealed_iff (z := (z.1 - Pi.single k 1, z.2)) hj k).2
            ⟨h2 k, by rw [sub_step_add]; exact hnfree hz⟩)))
    · -- both are true
      have h1 := isOpenCell_of_nextTo hz hzS
      refine ⟨fun _ ↦ h1, fun _ ↦ ⟨htime.2 h1.1, fun k ↦ ⟨?_, ?_⟩⟩⟩
      · by_cases h2 : IsFree S x₀ (z + step (some k))
        · exact hL z k (.inl ⟨hz, hzS, h2⟩)
        · obtain ⟨j, hj, h3⟩ := (h1.2 k).1
          exact ⟨j, hj, (hmem _ ((space_mem_revealed_iff hj k).2 ⟨hnfree hz, h2⟩)).2 h3⟩
      · by_cases h2 : IsFree S x₀ ((z.1 - Pi.single k 1, z.2) : Vertex d M N)
        · exact hL (z.1 - Pi.single k 1, z.2) k (.inr (by
            rw [sub_step_add]; exact ⟨hz, hzS, h2⟩))
        · obtain ⟨j, hj, h3⟩ := (h1.2 k).2
          exact ⟨j, hj, (hmem _ ((space_mem_revealed_iff (z := (z.1 - Pi.single k 1, z.2)) hj k).2
            ⟨h2, by rw [sub_step_add]; exact hnfree hz⟩)).2 h3⟩
  have key' : ∀ z, NextTo S z → (OutBad r n x₀ z O' ↔ OutBad r n x₀ z O) := fun z hz ↦
    imp_congr_right fun _ ↦ not_congr (key z hz)
  ext x
  constructor
  · intro hx
    change BadReach _ _ _ _ _ at hx
    induction hx with
    | start h _ => exact mem_outCells_of_lt h
    | @step x y _ ha hB ih => exact BadReach.step ih ha ((key' y ⟨x, ih, ha⟩).1 hB)
  · intro hx
    have h1 : BadReach (OutBad r n x₀) CellAdj O {y | n < cellDist x₀ y} x := hx
    clear hx
    induction h1 with
    | start h _ => exact mem_outCells_of_lt h
    | @step x y h1 ha hB ih => exact BadReach.step ih ha ((key' y ⟨x, h1, ha⟩).2 hB)

/-! ### The spins next to `S` -/

section Spins

variable {G : Type*} [CommGroup G] {g : Vertex d M (N * r) → G}

/-- The spins fit the revealed open bonds. -/
def Fits (S : Set (Vertex d M N)) (x₀ : Vertex d M N) (O : Finset (Bond d M (N * r)))
    (g : Vertex d M (N * r) → G) : Prop :=
  ∀ e ∈ O, e ∈ revealed r S x₀ → g e.1 = g (e.1 + step e.2)

/-- The spins in the column of a cell next to `S` are equal. -/
theorem Fits.column_eq (hg : Fits (outCells n x₀ O) x₀ O g) {z : Vertex d M N}
    (hz : NextTo (outCells n x₀ O) z) (hz' : z ∉ outCells n x₀ O) {v : Vertex d M (N * r)}
    (hv : v ∈ cellColumn r z) : g v = g (z.1, slabTime r z.2 0) := by
  obtain ⟨j, hj, rfl⟩ := hv
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)]
    have h1 := hg _ ((isOpenCell_of_nextTo hz hz').1 j hj)
      ((time_mem_revealed_iff hj).2 fun h ↦ h.2 hz)
    rw [h1, slabTime_succ]
    simp [step]

/-- **The spins next to `S` are equal.** See the module docstring. -/
theorem eq_on_columns (hd : 1 ≤ d) (hM : 2 * n + 2 ≤ M) (hN : 2 * n + 2 ≤ N)
    (hx₀ : x₀ ∉ outCells n x₀ O) (hg : Fits (outCells n x₀ O) x₀ O g) {t t' : Vertex d M N}
    (ht : Inner (outCells n x₀ O) x₀ t) (ht' : Inner (outCells n x₀ O) x₀ t')
    (hs : NextTo (outCells n x₀ O) t) (hs' : NextTo (outCells n x₀ O) t')
    {v v' : Vertex d M (N * r)} (hv : v ∈ cellColumn r t) (hv' : v' ∈ cellColumn r t') :
    g v = g v' := by
  rw [hg.column_eq hs (ht.notMem hx₀) hv, hg.column_eq hs' (ht'.notMem hx₀) hv']
  refine eq_of_joined_cells hd hM hN hx₀ (fun x hx ↦ mem_outCells_of_lt hx)
    (fun s hs ↦ exists_chain_of_mem_outCells hs) (F := fun z ↦ g (z.1, slabTime r z.2 0))
    (fun p k h1 h2 h3 h4 ↦ ?_) ht ht' hs hs'
  cases k with
  | none =>
    -- the next slab
    have h5 := hg.column_eq h3 h1 ⟨r, le_rfl, rfl⟩
    rw [← h5, slabTime_end]
    simp [step]
  | some k =>
    obtain ⟨j, hj, h5⟩ := ((isOpenCell_of_nextTo h3 h1).2 k).1
    have h6 := hg _ h5 ((space_mem_revealed_iff hj k).2 ⟨fun h ↦ h.2 h3, fun h ↦ h.2 h4⟩)
    have h7 := hg.column_eq h3 h1 ⟨j, hj.le, rfl⟩
    have h8 := hg.column_eq h4 h2 ⟨j, hj.le, rfl⟩
    rw [← h7, ← h8, h6]
    simp [step]

end Spins

end LGT.SpaceTime

end
