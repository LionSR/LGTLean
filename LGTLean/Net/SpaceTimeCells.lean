/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FreeBadDecay
import LGTLean.Net.PottsMeans
import LGTLean.Net.SpaceTimeFree

/-!
# Cells in space and time, and chains of bad cells

The random clusters of `LGTLean/Net/SpaceTimeTorus.lean` on the torus with `M` sites in each
direction of space and `T = N r` steps in time. A *slab* is a set of `r` steps, and a *cell* is a
site in a slab, so the cells are the points of the torus `SpaceTime.Vertex d M N`.

* `LGT.SpaceTime.IsOpenCell`: **the cell is open** if all its bonds in time are open, so that all
  its vertices are joined, and to each of the `2 d` neighbouring sites there is an open bond in the
  slab. Two open cells with a common face are joined. A cell that is not open is *bad*.
* `LGT.SpaceTime.CellAdj`: two cells are neighbours if they belong to one square of four cells, so
  they have a common face or a common edge. Chains of bad cells with this relation are what
  separates open cells that are joined through common faces.
* `LGT.SpaceTime.isSystem_cells`: this is a system of cells in the sense of
  `LGT.BadChains.IsSystem`, with numbers that do not depend on `M`, `N` and `r`.
* `LGT.SpaceTime.BadDecays`: **bad chains decay exponentially with a free boundary, uniformly in
  the number of the time steps.** A slab is a unit of time, `r = m + 1`. There are `C`, `c > 0`
  and `R` such that for all large `m`, on all tori with `M, N ≥ R`, the probability of a bad chain
  from a given cell to the distance `n`, in the box with the radius `2 n` around the cell and with
  a free boundary, is at most `C e^{-c n}` for all `n`. By `LGT.RandomCluster.boxMean_le_given`
  the free boundary is the worst one, so the bound holds whatever is outside of the box.

* `LGT.SpaceTime.farProb_anti_odds`: bad chains in a free box are less probable for larger odds.
* `LGT.SpaceTime.BadDecaysWith`: the decay with the constants `C`, `c` and `R`;
  `LGT.SpaceTime.BadDecaysWith.mono`: it holds also for a larger coupling in space and a smaller one
  in time, with the same constants.
* `LGT.SpaceTime.BadDecays.mono`, `LGT.SpaceTime.BadDecays.mono_sites`: this holds with more open
  bonds, that is at larger `t`, and at smaller `β` alone.

`BadDecays` is the counterpart of `LGT.SpaceTime.Decays`, for the side of the couplings where there
is one infinite cluster. It is a definition; here it is not shown for any coupling.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset Filter LGT.HomogeneousClusters LGT.BadChains

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M N r : ℕ} [NeZero M] [NeZero N] [NeZero r]

/-! ### Slabs -/

/-- The step `j` of the slab `n`. -/
def slabTime (r : ℕ) (n : ZMod N) (j : ℕ) : ZMod (N * r) := ((n.val * r + j : ℕ) : ZMod (N * r))

theorem slabTime_val (n : ZMod N) {j : ℕ} (hj : j < r) :
    (slabTime r n j).val = n.val * r + j := by
  refine ZMod.val_cast_of_lt ?_
  calc n.val * r + j < n.val * r + r := Nat.add_lt_add_left hj _
    _ = (n.val + 1) * r := by ring
    _ ≤ N * r := Nat.mul_le_mul_right r (ZMod.val_lt n)

/-- A step belongs to one slab. -/
theorem slab_eq_of_slabTime {n : ZMod N} {j : ℕ} (hj : j < r) {t : ZMod (N * r)}
    (h : t = slabTime r n j) : n.val = t.val / r := by
  rw [h, slabTime_val n hj, mul_comm, Nat.mul_add_div (NeZero.pos r), Nat.div_eq_of_lt hj, add_zero]

/-! ### Open cells -/

/-- **The cell is open**: all its bonds in time are open, and in the slab there is an open bond to
each of the neighbouring sites. -/
def IsOpenCell (r : ℕ) (x : Vertex d M N) (O : Finset (Bond d M (N * r))) : Prop :=
  (∀ j < r, ((x.1, slabTime r x.2 j), none) ∈ O) ∧ ∀ i : Fin d,
    (∃ j < r, ((x.1, slabTime r x.2 j), some i) ∈ O) ∧
      ∃ j < r, ((x.1 - Pi.single i 1, slabTime r x.2 j), some i) ∈ O

/-- The cell is bad. -/
def IsBadCell (r : ℕ) (x : Vertex d M N) (O : Finset (Bond d M (N * r))) : Prop :=
  ¬ IsOpenCell r x O

open scoped Classical in
/-- The bonds that a cell depends on. -/
def cellBlock (r : ℕ) [NeZero r] (x : Vertex d M N) : Finset (Bond d M (N * r)) :=
  univ.filter fun e ↦ ∃ j < r, e.1.2 = slabTime r x.2 j ∧
    (e.1.1 = x.1 ∨ ∃ i, e.2 = some i ∧ e.1.1 = x.1 - Pi.single i 1)

theorem mem_cellBlock {x : Vertex d M N} {e : Bond d M (N * r)} : e ∈ cellBlock r x ↔
    ∃ j < r, e.1.2 = slabTime r x.2 j ∧
      (e.1.1 = x.1 ∨ ∃ i, e.2 = some i ∧ e.1.1 = x.1 - Pi.single i 1) := by
  simp [cellBlock]

theorem isOpenCell_mono (x : Vertex d M N) {O O' : Finset (Bond d M (N * r))} (h : O ⊆ O')
    (hO : IsOpenCell r x O) : IsOpenCell r x O' :=
  ⟨fun j hj ↦ h (hO.1 j hj), fun i ↦ ⟨(hO.2 i).1.imp fun _ h1 ↦ ⟨h1.1, h h1.2⟩,
    (hO.2 i).2.imp fun _ h1 ↦ ⟨h1.1, h h1.2⟩⟩⟩

theorem isOpenCell_iff_inter (x : Vertex d M N) (O : Finset (Bond d M (N * r))) :
    IsOpenCell r x O ↔ IsOpenCell r x (O ∩ cellBlock r x) := by
  refine ⟨fun h ↦ ⟨fun j hj ↦ mem_inter.2 ⟨h.1 j hj, mem_cellBlock.2 ⟨j, hj, rfl, .inl rfl⟩⟩,
    fun i ↦ ⟨?_, ?_⟩⟩, isOpenCell_mono x inter_subset_left⟩
  · obtain ⟨j, hj, h1⟩ := (h.2 i).1
    exact ⟨j, hj, mem_inter.2 ⟨h1, mem_cellBlock.2 ⟨j, hj, rfl, .inl rfl⟩⟩⟩
  · obtain ⟨j, hj, h1⟩ := (h.2 i).2
    exact ⟨j, hj, mem_inter.2 ⟨h1, mem_cellBlock.2 ⟨j, hj, rfl, .inr ⟨i, rfl, rfl⟩⟩⟩⟩

/-! ### Distance and neighbours -/

/-- The distance of two cells: the largest difference of the coordinates on the torus. -/
def cellDist (x y : Vertex d M N) : ℕ :=
  max (univ.sup fun i ↦ (x.1 i - y.1 i).valMinAbs.natAbs) (x.2 - y.2).valMinAbs.natAbs

theorem cellDist_le_iff {x y : Vertex d M N} {n : ℕ} : cellDist x y ≤ n ↔
    (∀ i, (x.1 i - y.1 i).valMinAbs.natAbs ≤ n) ∧ (x.2 - y.2).valMinAbs.natAbs ≤ n := by
  rw [cellDist, max_le_iff, Finset.sup_le_iff]
  simp

/-- **Two cells are neighbours** if they belong to one square: `z`, `z + e_k`, `z + e_l` and
`z + e_k + e_l`, where `k ≠ l` are directions of space or time. -/
def CellAdj (x y : Vertex d M N) : Prop :=
  ∃ (z : Vertex d M N) (k l : Option (Fin d)), k ≠ l ∧
    (x = z ∨ x = z + step k ∨ x = z + step l ∨ x = z + step k + step l) ∧
      (y = z ∨ y = z + step k ∨ y = z + step l ∨ y = z + step k + step l)

theorem CellAdj.symm {x y : Vertex d M N} (h : CellAdj x y) : CellAdj y x := by
  obtain ⟨z, k, l, hkl, hx, hy⟩ := h
  exact ⟨z, k, l, hkl, hy, hx⟩

theorem natAbs_valMinAbs_sub_comm {n : ℕ} (a b : ZMod n) :
    (a - b).valMinAbs.natAbs = (b - a).valMinAbs.natAbs := by
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The coordinates of a corner of a square, and of the difference of two of them. -/
theorem CellAdj.diff {x y : Vertex d M N} (h : CellAdj x y) :
    (∀ i, x.1 i - y.1 i = 0 ∨ x.1 i - y.1 i = 1 ∨ x.1 i - y.1 i = -1) ∧
      (x.2 - y.2 = 0 ∨ x.2 - y.2 = 1 ∨ x.2 - y.2 = -1) := by
  obtain ⟨z, k, l, hkl, hx, hy⟩ := h
  have h1 : ∀ x : Vertex d M N,
      (x = z ∨ x = z + step k ∨ x = z + step l ∨ x = z + step k + step l) →
        (∀ i, x.1 i = z.1 i ∨ x.1 i = z.1 i + 1) ∧ (x.2 = z.2 ∨ x.2 = z.2 + 1) := fun x hx ↦ by
    have hs : ∀ k : Option (Fin d),
        (∀ i, (step k : Vertex d M N).1 i = if k = some i then 1 else 0) ∧
          (step k : Vertex d M N).2 = if k = none then 1 else 0 := fun k ↦ by
      cases k with
      | none => simp [step]
      | some i =>
        refine ⟨fun i' ↦ ?_, by simp [step]⟩
        by_cases h : i' = i
        · subst h; simp [step]
        · simp [step, Ne.symm h]
    constructor
    · intro i
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · rw [Prod.fst_add, Pi.add_apply, (hs k).1]
        split_ifs <;> simp
      · rw [Prod.fst_add, Pi.add_apply, (hs l).1]
        split_ifs <;> simp
      · rw [Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply, (hs k).1, (hs l).1]
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hkl
        all_goals simp
    · rcases hx with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · rw [Prod.snd_add, (hs k).2]
        split_ifs <;> simp
      · rw [Prod.snd_add, (hs l).2]
        split_ifs <;> simp
      · rw [Prod.snd_add, Prod.snd_add, (hs k).2, (hs l).2]
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hkl
        all_goals simp
  have key : ∀ {n : ℕ} {a b c : ZMod n}, (a = c ∨ a = c + 1) → (b = c ∨ b = c + 1) →
      a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by
    rintro n a b c (rfl | rfl) (rfl | rfl) <;> simp
  exact ⟨fun i ↦ key ((h1 x hx).1 i) ((h1 y hy).1 i), key (h1 x hx).2 (h1 y hy).2⟩

theorem natAbs_le_one {n : ℕ} {a : ZMod n} (h : a = 0 ∨ a = 1 ∨ a = -1) :
    a.valMinAbs.natAbs ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · simp
  · exact natAbs_valMinAbs_one_le n
  · rw [ZMod.natAbs_valMinAbs_neg]
    exact natAbs_valMinAbs_one_le n

/-- The number of the cells near a given one. -/
theorem card_cells_near_le [NeZero M] [NeZero N] (x₀ : Vertex d M N) (m : ℕ) :
    (univ.filter fun s ↦ cellDist s x₀ ≤ m).card ≤ (2 * m + 1) ^ (d + 1) := by
  have h1 : ((Fintype.piFinset fun _ : Fin d ↦ Icc (-m : ℤ) m) ×ˢ Icc (-m : ℤ) m).card =
      (2 * m + 1) ^ (d + 1) := by
    have h2 : (Icc (-m : ℤ) m).card = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, pow_succ, h2]
  rw [← h1]
  refine card_le_card_of_injOn (fun z ↦ (fun k ↦ (z.1 k - x₀.1 k).valMinAbs,
    (z.2 - x₀.2).valMinAbs)) (fun z hz ↦ ?_) fun z hz w hw h ↦ ?_
  · obtain ⟨h2, h3⟩ := cellDist_le_iff.1 (mem_filter.1 hz).2
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun k ↦ mem_Icc.2 ?_, mem_Icc.2 ?_⟩
    · have := h2 k
      constructor <;> dsimp only <;> omega
    · constructor <;> dsimp only <;> omega
  · refine Prod.ext (funext fun k ↦ ?_) ?_
    · exact sub_left_injective (ZMod.injective_valMinAbs (congrFun (congrArg Prod.fst h) k))
    · exact sub_left_injective (ZMod.injective_valMinAbs (congrArg Prod.snd h))

/-- **The cells in space and time are a system of cells.** -/
theorem isSystem_cells (d M N r : ℕ) [NeZero M] [NeZero N] [NeZero r] :
    IsSystem (cellBlock (d := d) (M := M) (N := N) r) (IsBadCell r) CellAdj cellDist
      (3 ^ d * 3) 2 where
  bad_iff x O := not_congr (isOpenCell_iff_inter x O)
  bad_anti x O O' h hO h1 := hO (isOpenCell_mono x h h1)
  dist_self x := Nat.le_zero.1 (cellDist_le_iff.2 ⟨fun i ↦ by simp, by simp⟩)
  dist_symm x y := by
    simp only [cellDist, natAbs_valMinAbs_sub_comm (x.1 _) (y.1 _),
      natAbs_valMinAbs_sub_comm x.2 y.2]
  dist_triangle x y z := by
    have h1 : ∀ {n : ℕ} (a b c : ZMod n), (a - c).valMinAbs.natAbs ≤
        (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c ↦ by
      rw [← sub_add_sub_cancel a b c]
      exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
    obtain ⟨h2, h3⟩ := cellDist_le_iff.1 (le_refl (cellDist x y))
    obtain ⟨h4, h5⟩ := cellDist_le_iff.1 (le_refl (cellDist y z))
    exact cellDist_le_iff.2 ⟨fun i ↦ (h1 _ _ _).trans (add_le_add (h2 i) (h4 i)),
      (h1 _ _ _).trans (add_le_add h3 h5)⟩
  dist_adj x y h := cellDist_le_iff.2 ⟨fun i ↦ natAbs_le_one (h.diff.1 i), natAbs_le_one h.diff.2⟩
  adj_symm x y h := h.symm
  card_adj x := by
    classical
    set A : ∀ n : ℕ, Finset (ZMod n) := fun n ↦ {0, 1, -1} with hA
    have h1 : univ.filter (fun y ↦ CellAdj y x) ⊆
        ((Fintype.piFinset fun _ : Fin d ↦ A M) ×ˢ A N).image fun u : Vertex d M N ↦ u + x :=
      fun y hy ↦ by
        obtain ⟨h2, h3⟩ := CellAdj.diff (mem_filter.1 hy).2
        refine mem_image.2 ⟨y - x, mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩,
          sub_add_cancel y x⟩
        · simpa [hA] using h2 i
        · simpa [hA] using h3
    have h2 : ∀ n, #(A n) ≤ 3 := fun n ↦ card_le_three
    refine (card_le_card h1).trans (card_image_le.trans ?_)
    rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (h2 M) d) (h2 N)
  card_block e := by
    classical
    -- the slab is that of the bond
    have h0 : ∀ x : Vertex d M N, e ∈ cellBlock r x → x.2 = ((e.1.2.val / r : ℕ) : ZMod N) :=
      fun x hx ↦ by
        obtain ⟨j, hj, h1, -⟩ := mem_cellBlock.1 hx
        rw [← slab_eq_of_slabTime hj h1, ZMod.natCast_zmod_val]
    refine (card_le_card (t := {(e.1.1, ((e.1.2.val / r : ℕ) : ZMod N)),
      (e.1.1 + (e.2.elim 0 fun i ↦ Pi.single i 1), ((e.1.2.val / r : ℕ) : ZMod N))})
        fun x hx ↦ ?_).trans card_le_two
    have hx := (mem_filter.1 hx).2
    obtain ⟨j, hj, -, h1⟩ := mem_cellBlock.1 hx
    rcases h1 with h1 | ⟨i, hi, h1⟩
    · exact mem_insert.2 (.inl (Prod.ext h1.symm (h0 x hx)))
    · refine mem_insert.2 (.inr (mem_singleton.2 (Prod.ext ?_ (h0 x hx))))
      rw [hi, h1]
      simp

/-! ### Exponential decay of bad chains -/

/-- **The probability of a bad chain from the cell `x` to the distance `n`**, in the box with the
radius `2 n` around `x` with a free boundary. `τ` is the number of steps in a unit of time. -/
def badProb (G : Type*) [CommGroup G] [Finite G] (d M N r : ℕ) [NeZero M] [NeZero N] [NeZero r]
    (q α β τ : ℝ) (t : ℝ) (n : ℕ) (x : Vertex d M N) : ℝ :=
  farProb (cellBlock r) (IsBadCell r) CellAdj cellDist (fun e ↦ constOn G (ends e)) (constOn G ∅)
    (odds q (α * Real.exp t) (β * Real.exp (-t)) τ) n x

/-- **Bad chains decay exponentially with a free boundary**, uniformly in the number of the time
steps and in the size of the torus. See the module docstring. -/
def BadDecays (G : Type*) [CommGroup G] [Finite G] (d : ℕ) (q α β t : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ (M N : ℕ) [NeZero M] [NeZero N], R ≤ M → R ≤ N →
    ∀ (n : ℕ) (x : Vertex d M N),
      badProb G d M N (m + 1) q α β (m + 1) t n x ≤ C * Real.exp (-(c * n))

theorem odds_eq_expOdds_apply {T : ℕ} [NeZero T] (q α β τ t : ℝ) (e : Bond d M T) :
    odds q (α * Real.exp t) (β * Real.exp (-t)) τ e =
      RandomCluster.expOdds (odds q α β τ) t e := congrFun (odds_eq_expOdds q α β τ t) e

/-- **Bad chains decay also at larger `t`**, that is with more open bonds. -/
theorem BadDecays.mono {G : Type*} [CommGroup G] [Finite G] {q α β s t : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hst : s ≤ t) (H : BadDecays G d q α β s) :
    BadDecays G d q α β t := by
  obtain ⟨C, c, hc, R, H⟩ := H
  refine ⟨C, c, hc, R, H.mono fun m hm M N _ _ hM hN n x ↦ le_trans ?_ (hm M N hM hN n x)⟩
  have hτ : (0 : ℝ) < m + 1 := by positivity
  have h1 := (isSystem_cells d M N (m + 1)).antitone_farProb (K := fun e ↦ constOn G (ends e))
    (D := constOn G ∅) (odds_pos hq hα hβ hτ) n x hst
  rw [badProb, badProb, funext (odds_eq_expOdds_apply q α β _ t),
    funext (odds_eq_expOdds_apply q α β _ s)]
  exact h1

/-- **Bad chains decay also at smaller `β`**, that is with fewer cuts, for the same `α`. -/
theorem BadDecays.mono_sites {G : Type*} [CommGroup G] [Finite G] {q α β β' t : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ' : 0 < β') (hle : β' ≤ β) (H : BadDecays G d q α β t) :
    BadDecays G d q α β' t := by
  classical
  obtain ⟨C, c, hc, R, H⟩ := H
  refine ⟨C, c, hc, R, H.mono fun m hm M N _ _ hM hN n x ↦ le_trans ?_ (hm M N hM hN n x)⟩
  have hτ : (0 : ℝ) < m + 1 := by positivity
  have hβ : 0 < β := hβ'.trans_le hle
  have ha := odds_pos (d := d) (M := M) (T := N * (m + 1)) hq (mul_pos hα (Real.exp_pos t))
    (mul_pos hβ (Real.exp_pos (-t))) hτ
  have ha' := odds_pos (d := d) (M := M) (T := N * (m + 1)) hq (mul_pos hα (Real.exp_pos t))
    (mul_pos hβ' (Real.exp_pos (-t))) hτ
  have hS := isSystem_cells d M N (m + 1)
  have h1 := LGT.RandomCluster.mean_mono_odds (K := boxSub (fun e ↦ constOn G (ends e))
    (ball (cellBlock (m + 1)) cellDist x (2 * n))) (D := constOn G ∅) ha (fun e ↦ (by
      unfold odds
      split_ifs
      · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hβ' (Real.exp_pos (-t)))
          (mul_le_mul_of_nonneg_right hle (Real.exp_pos (-t)).le)
      · exact le_rfl : odds q (α * Real.exp t) (β * Real.exp (-t)) (m + 1) e ≤
        odds q (α * Real.exp t) (β' * Real.exp (-t)) (m + 1) e))
    (monotone_not_farBad (Adj := CellAdj) (ρ := cellDist) hS.bad_anti x n)
  rw [mean_not (LGT.RandomCluster.weight_pos ha), mean_not (LGT.RandomCluster.weight_pos ha')] at h1
  simp only [badProb, farProb, freeBox]
  linarith

/-! ### Given constants -/

/-- **Bad chains are less probable for larger odds.** -/
theorem farProb_anti_odds {G : Type*} [CommGroup G] [Finite G] {a a' : Bond d M (N * r) → ℝ}
    (ha : ∀ e, 0 < a e) (h : ∀ e, a e ≤ a' e) (n : ℕ)
    (x : Vertex d M N) :
    farProb (cellBlock r) (IsBadCell r) CellAdj cellDist (fun e ↦ constOn G (ends e))
        (constOn G ∅) a' n x ≤
      farProb (cellBlock r) (IsBadCell r) CellAdj cellDist (fun e ↦ constOn G (ends e))
        (constOn G ∅) a n x := by
  classical
  have ha' : ∀ e, 0 < a' e := fun e ↦ (ha e).trans_le (h e)
  have h1 := LGT.RandomCluster.mean_mono_odds (K := boxSub (fun e ↦ constOn G (ends e))
    (ball (cellBlock r) cellDist x (2 * n))) (D := constOn G ∅) ha h
    (monotone_not_farBad (Adj := CellAdj) (ρ := cellDist) (isSystem_cells d M N r).bad_anti x n)
  beta_reduce at h1
  rw [mean_not (LGT.RandomCluster.weight_pos ha),
    mean_not (LGT.RandomCluster.weight_pos ha')] at h1
  simp only [farProb, freeBox]
  linarith

/-- **Bad chains decay with the constants `C`, `c` and `R`** at the couplings `α` in space and `β`
in time. -/
def BadDecaysWith (G : Type*) [CommGroup G] [Finite G] (d : ℕ) (q α β C c : ℝ) (R : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (M N : ℕ) [NeZero M] [NeZero N], R ≤ M → R ≤ N →
    ∀ (n : ℕ) (x : Vertex d M N), farProb (cellBlock (m + 1)) (IsBadCell (m + 1)) CellAdj cellDist
      (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds q α β ((m : ℝ) + 1)) n x ≤
        C * Real.exp (-(c * n))

theorem BadDecays.exists_with {G : Type*} [CommGroup G] [Finite G] {d : ℕ} {q α β t : ℝ}
    (H : BadDecays G d q α β t) : ∃ C c : ℝ, 0 < c ∧ ∃ R : ℕ,
      BadDecaysWith G d q (α * Real.exp t) (β * Real.exp (-t)) C c R := H

theorem BadDecaysWith.mono {G : Type*} [CommGroup G] [Finite G] {d : ℕ} {q α α' β β' C c : ℝ}
    {R : ℕ} (hq : 0 < q) (hα : 0 < α) (h : α ≤ α') (hβ' : 0 < β') (h' : β' ≤ β)
    (H : BadDecaysWith G d q α β C c R) : BadDecaysWith G d q α' β' C c R := by
  refine Eventually.mono H fun m hm M N _ _ hM hN n x ↦ le_trans ?_ (hm M N hM hN n x)
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine farProb_anti_odds (odds_pos hq hα (hβ'.trans_le h') hτ) (fun e ↦ ?_) n x
  unfold odds
  split_ifs
  · exact div_le_div_of_nonneg_left (by positivity) hβ' h'
  · exact div_le_div_of_nonneg_right h hτ.le

end LGT.SpaceTime

end
