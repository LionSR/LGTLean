/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxTransport
import LGTLean.Net.CutBoxes

/-!
# From a torus to a free box, for chains of bad cells

A torus of cells with the side `A P` in all directions is cut into boxes of side `A`, the *tiles*.

* `LGT.SpaceTime.badProb_le_of_torus`: **let a bad chain from a given cell to the distance `n` have
  at most the probability `ε` on the torus at `t₁`. Then at `t₂ > t₁` the probability of a bad chain
  to the distance `A` in a free box is at most `ε + C / (A (t₂ - t₁))`**, with a constant `C` that
  depends on `d`, `n`, `α e^{t₁}` and the number `|G|`, but not on `P` or on the number of the time
  steps.

*Proof.* If the walls between the tiles are removed, the sum over all cells of the probabilities of
a bad chain at `t₂` exceeds that at `t₁` at most by a multiple of the mean number of the open bonds
in the walls (`LGT.RandomCluster.sum_mean_cut_le`). This number is of the order of the volume
divided by `A`: a wall between two times has one bond for each site, and one between two sites has
in the mean at most `α e^{t₁}` open bonds in a unit of time. So for one cell in the middle of a
tile the probability is small with free boundaries of the tile, and more so in the larger free box
around the cell.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

/-! ### One coordinate -/

section Coordinate

variable {A P M : ℕ} [NeZero M]

/-- No wall after `a`. -/
theorem val_add_one_div (hM : M = A * P) {a : ZMod M} (h : (a.val + 1) % A ≠ 0) :
    (a + 1).val / A = a.val / A := by
  have h1 := ZMod.val_lt a
  have h2 : a.val + 1 < M := by
    refine lt_of_le_of_ne h1 fun h2 ↦ h ?_
    have h2 : a.val + 1 = M := h2
    rw [h2, hM, Nat.mul_mod_right]
  have h3 : (a + 1).val = a.val + 1 := by
    have h4 : a + 1 = ((a.val + 1 : ℕ) : ZMod M) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h4, ZMod.val_cast_of_lt h2]
  rw [h3, Nat.succ_div_of_not_dvd fun h5 ↦ h (Nat.mod_eq_zero_of_dvd h5)]

/-- The number of the walls. -/
theorem card_walls_le (hA : 0 < A) (hM : M = A * P) :
    #(univ.filter fun a : ZMod M ↦ (a.val + 1) % A = 0) ≤ P := by
  have h1 := card_le_card_of_injOn (s := univ.filter fun a : ZMod M ↦ (a.val + 1) % A = 0)
    (t := Icc 1 P) (fun a ↦ (a.val + 1) / A) (fun a ha ↦ ?_) fun a ha b hb h ↦ ?_
  · simpa using h1
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (mem_filter.1 ha).2
    have h2 := ZMod.val_lt a
    beta_reduce
    rw [hc, Nat.mul_div_cancel_left _ hA]
    refine mem_coe.2 (mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h ↦ by rw [h] at hc; omega, ?_⟩)
    refine Nat.le_of_mul_le_mul_left ?_ hA
    rw [← hc, ← hM]
    exact h2
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (mem_filter.1 ha).2
    obtain ⟨c', hc'⟩ := Nat.dvd_of_mod_eq_zero (mem_filter.1 hb).2
    beta_reduce at h
    rw [hc, hc', Nat.mul_div_cancel_left _ hA, Nat.mul_div_cancel_left _ hA] at h
    refine ZMod.val_injective M ?_
    rw [h, ← hc'] at hc
    omega

/-- The coordinate is not near a wall. -/
def IsInner (A n : ℕ) (a : ZMod M) : Prop := n + 1 ≤ a.val % A ∧ a.val % A + n + 1 < A

/-- Near an inner coordinate there is no wall. -/
theorem IsInner.div_eq (hM : M = A * P) {n : ℕ} {a b : ZMod M} (ha : IsInner A n a)
    (hab : (a - b).valMinAbs.natAbs ≤ n + 1) : b.val / A = a.val / A := by
  obtain ⟨h1, h2⟩ := ha
  have hA : 0 < A := by omega
  set δ := (a - b).valMinAbs with hδ
  have h3 : b = (((a.val : ℤ) - δ : ℤ) : ZMod M) := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hδ, ZMod.coe_valMinAbs,
      sub_sub_cancel]
  have h4 := Nat.div_add_mod a.val A
  have h5 : a.val / A < P := Nat.div_lt_of_lt_mul (hM ▸ ZMod.val_lt a)
  have h6 : A * (a.val / A) + A ≤ M := by
    refine le_trans (le_of_eq (Nat.mul_succ A _).symm) (le_trans (Nat.mul_le_mul_left A h5) hM.ge)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (a.val : ℤ) - δ = A * (a.val / A : ℕ) + c ∧ c < A := by
    refine ⟨((a.val % A : ℕ) - δ : ℤ).toNat, ?_, ?_⟩
    · have : (0 : ℤ) ≤ (a.val % A : ℕ) - δ := by omega
      rw [Int.toNat_of_nonneg this]
      have h7 : (a.val : ℤ) = A * (a.val / A : ℕ) + (a.val % A : ℕ) := by exact_mod_cast h4.symm
      omega
    · omega
  have h8 : b = ((A * (a.val / A) + c : ℕ) : ZMod M) := by
    rw [h3, hc.1]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  rw [h8, ZMod.val_cast_of_lt (by omega), Nat.mul_add_div hA, Nat.div_eq_of_lt hc.2, add_zero]

open scoped Classical in
/-- Most coordinates are inner. -/
theorem card_inner_ge (hM : M = A * P) {n : ℕ} (hA : 4 * n + 4 ≤ A) :
    M ≤ 2 * #(univ.filter fun a : ZMod M ↦ IsInner A n a) := by
  set B := A - (2 * n + 2) with hB
  have h1 := card_le_card_of_injOn (s := (univ : Finset (Fin P × Fin B)))
    (t := univ.filter fun a : ZMod M ↦ IsInner A n a)
    (fun p ↦ ((A * p.1.val + (n + 1 + p.2.val) : ℕ) : ZMod M)) (fun p _ ↦ ?_) fun p _ p' _ h ↦ ?_
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    calc M = A * P := hM
      _ ≤ 2 * B * P := Nat.mul_le_mul_right P (by omega)
      _ = 2 * (P * B) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 h1
  all_goals
    have hlt : ∀ p : Fin P × Fin B, A * p.1.val + (n + 1 + p.2.val) < M := fun p ↦ by
      have h2 := p.1.isLt
      have h3 := p.2.isLt
      calc _ < A * p.1.val + A := by omega
        _ = A * (p.1.val + 1) := by ring
        _ ≤ A * P := Nat.mul_le_mul_left A h2
        _ = M := hM.symm
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h3 := p.2.isLt
    rw [IsInner, ZMod.val_cast_of_lt (hlt p), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2 := congrArg ZMod.val h
    beta_reduce at h2
    rw [ZMod.val_cast_of_lt (hlt p), ZMod.val_cast_of_lt (hlt p')] at h2
    have h3 := p.2.isLt
    have h4 := p'.2.isLt
    have h5 := congrArg (· / A) h2
    beta_reduce at h5
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega)] at h5
    have h6 : p.1.val = p'.1.val := by omega
    rw [h6] at h2
    exact Prod.ext (Fin.ext h6) (Fin.ext (by omega))

/-- Two coordinates of one tile are near. -/
theorem natAbs_sub_le_of_div_eq (hA : 0 < A) {a b : ZMod M} (h : a.val / A = b.val / A) :
    (a - b).valMinAbs.natAbs ≤ A := by
  have h1 := Nat.div_add_mod a.val A
  have h2 := Nat.div_add_mod b.val A
  have h3 := Nat.mod_lt a.val hA
  have h4 := Nat.mod_lt b.val hA
  rw [h] at h1
  have key : ∀ a b : ZMod M, b.val ≤ a.val → a.val ≤ b.val + A →
      (a - b).valMinAbs.natAbs ≤ A := fun a b h5 h6 ↦ by
    have h7 : a - b = ((a.val - b.val : ℕ) : ZMod M) := by
      rw [Nat.cast_sub h5, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h7]
    have h8 : ∀ k : ℕ, ((k : ZMod M)).valMinAbs.natAbs ≤ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        exact ((ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)).trans
          (Nat.add_le_add ih (natAbs_valMinAbs_one_le M))
    exact (h8 _).trans (by omega)
  rcases le_total a.val b.val with h5 | h5
  · rw [natAbs_valMinAbs_sub_comm]
    exact key b a h5 (by omega)
  · exact key a b h5 (by omega)

end Coordinate

/-! ### The tiles -/

variable {d M r A P : ℕ} [NeZero M] [NeZero r]

/-- The tile of a cell. -/
def tile (A : ℕ) (y : Vertex d M M) : (Fin d → ℕ) × ℕ :=
  (fun i ↦ (y.1 i).val / A, y.2.val / A)

/-- The bonds that do not cross a wall. -/
def tileBonds (d M r A : ℕ) [NeZero M] [NeZero r] : Finset (Bond d M (M * r)) :=
  univ.filter fun e ↦ tile A (toCell r e.1) = tile A (toCell r (e.1 + step e.2))

/-- The bonds in the tile of the cell `y`. -/
def oneTile (r A : ℕ) [NeZero r] (y : Vertex d M M) : Finset (Bond d M (M * r)) :=
  (tileBonds d M r A).filter fun e ↦ tile A (toCell r e.1) = tile A y

theorem toCell_val (v : Vertex d M (M * r)) : (toCell r v).2.val = v.2.val / r :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt v.2) (mul_comm M r)))

/-- Different tiles have no common vertex. -/
theorem disjoint_ends {y : Vertex d M M} {e e' : Bond d M (M * r)} (he : e ∈ oneTile r A y)
    (he' : e' ∈ tileBonds d M r A) (h : e' ∉ oneTile r A y) : Disjoint (ends e) (ends e') := by
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  have h1 := (mem_filter.1 h1).2
  have h3 := (mem_filter.1 he').2
  have h4 : tile A (toCell r e'.1) ≠ tile A y := fun h5 ↦ h (mem_filter.2 ⟨he', h5⟩)
  refine disjoint_left.2 fun v hv hv' ↦ ?_
  have h5 : tile A (toCell r v) = tile A y := by
    rcases mem_ends.1 hv with rfl | rfl
    exacts [h2, h1.symm.trans h2]
  rcases mem_ends.1 hv' with rfl | rfl
  exacts [h4 h5, h4 (h3.trans h5)]

/-- A tile is contained in the ball with the radius `A`. -/
theorem oneTile_subset_ball (hA : 0 < A) (y : Vertex d M M) :
    oneTile r A y ⊆ ball (cellBlock r) cellDist y A := fun e he ↦ by
  have h1 := (mem_filter.1 he).2
  refine mem_biUnion.2 ⟨toCell r e.1, mem_filter.2 ⟨mem_univ _, cellDist_le_iff.2
    ⟨fun i ↦ natAbs_sub_le_of_div_eq hA (congrFun (congrArg Prod.fst h1) i).symm,
      natAbs_sub_le_of_div_eq hA (congrArg Prod.snd h1).symm⟩⟩, ?_⟩
  exact mem_cellBlock_iff.2 ⟨e.1.2.val % r, Nat.mod_lt _ (NeZero.pos r),
    .inl (toVertex_toCell e.1).symm⟩

/-- The cell is not near a wall. -/
def IsInnerCell (A n : ℕ) (y : Vertex d M M) : Prop :=
  (∀ i, IsInner A n (y.1 i)) ∧ IsInner A n y.2

theorem IsInnerCell.tile_eq (hM : M = A * P) {n : ℕ} {y z : Vertex d M M} (hy : IsInnerCell A n y)
    (h : cellDist y z ≤ n + 1) : tile A z = tile A y := by
  obtain ⟨h1, h2⟩ := cellDist_le_iff.1 h
  exact Prod.ext (funext fun i ↦ (hy.1 i).div_eq hM (h1 i)) (hy.2.div_eq hM h2)

/-- The ball around an inner cell is in its tile. -/
theorem ball_subset_oneTile (hM : M = A * P) {n : ℕ} {y : Vertex d M M} (hy : IsInnerCell A n y) :
    ball (cellBlock r) cellDist y n ⊆ oneTile r A y := fun e he ↦ by
  obtain ⟨u, hu, he⟩ := mem_biUnion.1 he
  have hu := (mem_filter.1 hu).2
  obtain ⟨j, hj, h⟩ := mem_cellBlock_iff.1 he
  obtain ⟨z, h1, h2, h3⟩ : ∃ z, e.1 = toVertex r z j ∧ cellDist y z ≤ n + 1 ∧
      cellDist y (z + step e.2) ≤ n + 1 := by
    rcases h with h | ⟨i, z, hi, rfl, h⟩
    · exact ⟨u, h, by omega, by have := (cellDist_step_le y u e.2).1; omega⟩
    · refine ⟨z, h, by have := (cellDist_step_le y z (some i)).2; omega, ?_⟩
      rw [hi]
      omega
  have h4 : tile A (toCell r (e.1 + step e.2)) = tile A y := by
    rw [h1]
    cases hk : e.2 with
    | some i =>
      rw [hk] at h3
      rw [toVertex_add_space, toCell_toVertex _ hj]
      exact hy.tile_eq hM h3
    | none =>
      rw [hk] at h3
      rw [toVertex_add_time]
      rcases Nat.lt_or_ge (j + 1) r with h5 | h5
      · rw [toCell_toVertex _ h5]
        exact hy.tile_eq hM h2
      · obtain rfl : r = j + 1 := by omega
        rw [toVertex_last, toCell_toVertex _ (Nat.succ_pos j)]
        exact hy.tile_eq hM h3
  have h5 : tile A (toCell r e.1) = tile A y := by
    rw [h1, toCell_toVertex _ hj]
    exact hy.tile_eq hM h2
  exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h5.trans h4.symm⟩, h5⟩

/-! ### The numbers -/

open scoped Classical in
/-- The number of the inner cells. -/
theorem card_innerCell_ge (hM : M = A * P) {n : ℕ} (hA : 4 * n + 4 ≤ A) :
    M ^ (d + 1) ≤ 2 ^ (d + 1) * #(univ.filter fun y : Vertex d M M ↦ IsInnerCell A n y) := by
  set I := univ.filter fun a : ZMod M ↦ IsInner A n a with hI
  have h1 : univ.filter (fun y : Vertex d M M ↦ IsInnerCell A n y) =
      (Fintype.piFinset fun _ ↦ I) ×ˢ I := by
    ext y
    refine ⟨fun h ↦ ?_, fun h ↦ mem_filter.2 ⟨mem_univ y, fun i ↦ ?_, ?_⟩⟩
    · obtain ⟨h2, h3⟩ := (mem_filter.1 h).2
      exact mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ mem_filter.2 ⟨mem_univ _, h2 i⟩,
        mem_filter.2 ⟨mem_univ _, h3⟩⟩
    · exact (mem_filter.1 (Fintype.mem_piFinset.1 (mem_product.1 h).1 i)).2
    · exact (mem_filter.1 (mem_product.1 h).2).2
  rw [h1, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← pow_succ,
    ← mul_pow]
  exact Nat.pow_le_pow_left (card_inner_ge hM hA) _

/-- The cells near a given one. -/
theorem card_cells_near_le (z : Vertex d M M) (n : ℕ) :
    #(univ.filter fun y ↦ cellDist y z ≤ n) ≤ (2 * n + 1) ^ (d + 1) := by
  classical
  have h1 : ∀ c : ZMod M, #(univ.filter fun a : ZMod M ↦ (a - c).valMinAbs.natAbs ≤ n) ≤
      2 * n + 1 := fun c ↦ by
    have h2 := card_le_card_of_injOn (s := univ.filter fun a : ZMod M ↦
      (a - c).valMinAbs.natAbs ≤ n) (t := Icc (-(n : ℤ)) n) (fun a ↦ (a - c).valMinAbs)
      (fun a ha ↦ by
        have h3 := (mem_filter.1 ha).2
        refine mem_coe.2 (mem_Icc.2 ?_)
        beta_reduce
        omega) fun a _ b _ h ↦ sub_left_injective (ZMod.injective_valMinAbs h)
    rw [Int.card_Icc] at h2
    omega
  have h2 : univ.filter (fun y ↦ cellDist y z ≤ n) ⊆
      (Fintype.piFinset fun i ↦ univ.filter fun a : ZMod M ↦ (a - z.1 i).valMinAbs.natAbs ≤ n) ×ˢ
        univ.filter fun a : ZMod M ↦ (a - z.2).valMinAbs.natAbs ≤ n := fun y hy ↦ by
    obtain ⟨h3, h4⟩ := cellDist_le_iff.1 (mem_filter.1 hy).2
    exact mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ mem_filter.2 ⟨mem_univ _, h3 i⟩,
      mem_filter.2 ⟨mem_univ _, h4⟩⟩
  refine (card_le_card h2).trans ?_
  rw [card_product, Fintype.card_piFinset, pow_succ]
  refine Nat.mul_le_mul ((prod_le_prod fun i _ ↦ h1 (z.1 i)).trans (le_of_eq ?_)) (h1 z.2)
  rw [prod_const, card_univ, Fintype.card_fin]

/-- The cells whose ball contains a given bond. -/
theorem card_ball_mem_le (e : Bond d M (M * r)) (n : ℕ) :
    #(univ.filter fun y : Vertex d M M ↦ e ∈ ball (cellBlock r) cellDist y n) ≤
      2 * (2 * n + 1) ^ (d + 1) := by
  classical
  have h1 : univ.filter (fun y : Vertex d M M ↦ e ∈ ball (cellBlock r) cellDist y n) ⊆
      (univ.filter fun z ↦ e ∈ cellBlock r z).biUnion fun z ↦
        univ.filter fun y ↦ cellDist y z ≤ n := fun y hy ↦ by
    obtain ⟨z, hz, he⟩ := mem_biUnion.1 (mem_filter.1 hy).2
    exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, he⟩,
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun z _ ↦ card_cells_near_le z n).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) ((isSystem_cells d M M r).card_block e))
  congr!

open scoped Classical in
/-- The bonds in time that cross a wall. -/
theorem card_timeWalls_le (hA : 0 < A) (hM : M = A * P) :
    #((tileBonds d M r A)ᶜ.filter fun e ↦ e.2 = none) ≤ M ^ d * P := by
  have h1 : (tileBonds d M r A)ᶜ.filter (fun e ↦ e.2 = none) ⊆
      ((univ : Finset (Fin d → ZMod M)) ×ˢ univ.filter fun t : ZMod (M * r) ↦
        (t.val + 1) % (A * r) = 0) ×ˢ {none} := fun e he ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    refine mem_product.2 ⟨mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩,
      mem_singleton.2 h2⟩
    by_contra h3
    refine mem_compl.1 h1 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h4 := val_add_one_div (A := A * r) (P := P) (by rw [hM]; ring) h3
    rw [h2]
    refine Prod.ext (funext fun i ↦ by simp [tile, toCell, step]) ?_
    change (toCell r e.1).2.val / A = (toCell r (e.1 + step none)).2.val / A
    rw [toCell_val, toCell_val, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm r A]
    exact h4.symm
  refine (card_le_card h1).trans ?_
  rw [card_product, card_product, card_singleton, mul_one, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_walls_le (Nat.mul_pos hA (NeZero.pos r)) (by rw [hM]; ring))

open scoped Classical in
/-- The bonds in the direction `i` that cross a wall. -/
theorem card_spaceWalls_le (hA : 0 < A) (hM : M = A * P) (i : Fin d) :
    #((tileBonds d M r A)ᶜ.filter fun e ↦ e.2 = some i) ≤ M ^ d * P * r := by
  set W := univ.filter fun a : ZMod M ↦ (a.val + 1) % A = 0 with hW
  have h1 : (tileBonds d M r A)ᶜ.filter (fun e ↦ e.2 = some i) ⊆
      ((Fintype.piFinset fun j ↦ if j = i then W else univ) ×ˢ (univ : Finset (ZMod (M * r)))) ×ˢ
        {some i} := fun e he ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    refine mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun j ↦ ?_, mem_univ _⟩,
      mem_singleton.2 h2⟩
    split_ifs with hj
    swap
    · exact mem_univ _
    subst hj
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra h3
    refine mem_compl.1 h1 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h4 := val_add_one_div hM h3
    rw [h2]
    refine Prod.ext (funext fun l ↦ ?_) (by simp [tile, toCell, step])
    by_cases hl : l = j
    · subst hl
      simpa [tile, toCell, step] using h4.symm
    · simp [tile, toCell, step, hl]
  refine (card_le_card h1).trans ?_
  rw [card_product, card_product, card_singleton, mul_one, card_univ, ZMod.card,
    Fintype.card_piFinset]
  have h2 : (∏ j, #(if j = i then W else univ)) * M ≤ P * M ^ d := by
    rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
    have h3 : ∏ j ∈ univ.erase i, #(if j = i then W else (univ : Finset (ZMod M))) =
        M ^ #(univ.erase i) := by
      rw [← prod_const]
      refine prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (ne_of_mem_erase hj), card_univ, ZMod.card]
    have h4 : #(univ.erase i) + 1 = d := by
      rw [card_erase_add_one (mem_univ i), card_univ, Fintype.card_fin]
    rw [h3, mul_assoc, ← pow_succ, h4]
    exact Nat.mul_le_mul_right _ (card_walls_le hA hM)
  calc _ = (∏ j, #(if j = i then W else univ)) * M * r := by ring
    _ ≤ P * M ^ d * r := Nat.mul_le_mul_right r h2
    _ = _ := by ring

/-! ### From the torus to the free box -/

variable (G : Type*) [CommGroup G] [Finite G] {q α β : ℝ}

/-- The law of the clusters on the torus. -/
theorem mean_walls_le (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hM : M = A * P)
    (t : ℝ) : mean (weight (fun e : Bond d M (M * r) ↦ constOn G (ends e))
      (expOdds (odds q α β r) t) (constOn G ∅)) (fun O ↦ (#(O \ tileBonds d M r A) : ℝ)) ≤
        M ^ d * P * (1 + d * (α * Real.exp t)) := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have ha := expOdds_pos (odds_pos (d := d) (M := M) (T := M * r) hq hα hβ hr) t
  set μ := weight (fun e : Bond d M (M * r) ↦ constOn G (ends e))
    (expOdds (odds q α β r) t) (constOn G ∅) with hμ
  have hpos : ∀ O, 0 < μ O := weight_pos ha
  set F : Option (Fin d) → Finset (Bond d M (M * r)) := fun k ↦
    (tileBonds d M r A)ᶜ.filter fun e ↦ e.2 = k with hF
  have h1 : ∀ O : Finset (Bond d M (M * r)), (#(O \ tileBonds d M r A) : ℝ) ≤
      (∑ i, (#(O ∩ F (some i)) : ℝ)) + #(F none) := fun O ↦ by
    have h2 : O \ tileBonds d M r A ⊆ (univ.biUnion fun i ↦ O ∩ F (some i)) ∪ F none :=
        fun e he ↦ by
      obtain ⟨h3, h4⟩ := mem_sdiff.1 he
      cases hk : e.2 with
      | none => exact mem_union_right _ (mem_filter.2 ⟨mem_compl.2 h4, hk⟩)
      | some i => exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ i,
          mem_inter.2 ⟨h3, mem_filter.2 ⟨mem_compl.2 h4, hk⟩⟩⟩)
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_biUnion_le _))
    exact_mod_cast h3
  refine (mean_mono hpos h1).trans ?_
  rw [mean_add_const hpos, mean_sum]
  have h2 : ∀ i, mean μ (fun O ↦ (#(O ∩ F (some i)) : ℝ)) ≤ M ^ d * P * (α * Real.exp t) :=
    fun i ↦ by
      refine (mean_card_le ha _).trans ?_
      have h3 : ∀ e ∈ F (some i), expOdds (odds q α β r) t e = α * Real.exp t / r := fun e he ↦ by
        rw [expOdds, odds, ite_eq_right (by rw [(mem_filter.1 he).2]; simp)]
        ring
      rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
      have h4 : (#(F (some i)) : ℝ) ≤ M ^ d * P * r := by
        exact_mod_cast card_spaceWalls_le (r := r) hA hM i
      have h5 : 0 ≤ α * Real.exp t / r := by have := Real.exp_pos t; positivity
      refine (mul_le_mul_of_nonneg_right h4 h5).trans (le_of_eq ?_)
      field_simp
  have h3 : (#(F none) : ℝ) ≤ M ^ d * P := by exact_mod_cast card_timeWalls_le (r := r) hA hM
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin d))) ↦ h2 i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  linarith

/-- The constant in `LGT.SpaceTime.badProb_le_of_torus`. -/
def tileConst (d Q n : ℕ) (a : ℝ) : ℝ :=
  2 ^ (d + 1) * (2 * (2 * n + 1) ^ (d + 1)) * (1 + d * a) * Real.log Q

open scoped Classical in
/-- **From the torus to a free box.** See the module docstring. -/
theorem badProb_le_of_torus (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (hA : 4 * n + 4 ≤ A)
    (hM : M = A * P) {t₁ t₂ ε : ℝ} (ht : t₁ < t₂)
    (h : ∀ x : Vertex d M M, mean (weight (fun e : Bond d M (M * r) ↦ constOn G (ends e))
      (expOdds (odds q α β r) t₁) (constOn G ∅))
        (fun O ↦ if FarBad (IsBadCell r) CellAdj cellDist x n O then 1 else 0) ≤ ε)
    (x : Vertex d M M) : badProb G d M M r q α β r t₂ A x ≤
      ε + tileConst d (Nat.card G) n (α * Real.exp t₁) / (A * (t₂ - t₁)) := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hS := isSystem_cells d M M r
  set w := odds (d := d) (M := M) (T := M * r) q α β r with hw
  have hw0 : ∀ e, 0 < w e := odds_pos hq hα hβ hr
  set K : Bond d M (M * r) → Subgroup (Vertex d M (M * r) → G) := fun e ↦ constOn G (ends e) with hK
  set D := constOn G (∅ : Finset (Vertex d M (M * r))) with hD
  set f : Vertex d M M → Finset (Bond d M (M * r)) → ℝ := fun y O ↦
    if ¬ FarBad (IsBadCell r) CellAdj cellDist y n O then 1 else 0 with hf
  have hmono : ∀ y, Monotone (f y) := fun y ↦ monotone_not_farBad hS.bad_anti y n
  have hball : ∀ y O, f y O = f y (O ∩ ball (cellBlock r) cellDist y n) := fun y O ↦ by
    simp only [hf, ← farBad_iff_inter hS.bad_iff (le_refl n) O]
  set Y := univ.filter fun y : Vertex d M M ↦ IsInnerCell A n y with hY
  have hYin : ∀ y ∈ Y, IsInnerCell A n y := fun y hy ↦ (mem_filter.1 hy).2
  have hA0 : 0 < A := by omega
  have hM0 : 0 < M := NeZero.pos M
  have hYc := card_innerCell_ge (d := d) hM hA
  have hY0 : 0 < #Y := by
    by_contra h0
    have h1 : #Y = 0 := by omega
    rw [← hY, h1, mul_zero] at hYc
    exact absurd hYc (not_le.2 (pow_pos hM0 _))
  have hidx : ∀ e, (K e).index ≤ Nat.card G := fun e ↦
    index_constOn_le (u := e.1) (v := e.1 + step e.2) fun x hx ↦ mem_ends.1 hx
  have hQ : 1 ≤ Nat.card G := Nat.card_pos
  have hcut := sum_mean_cut_le (K := K) (D := D) (J := tileBonds d M r A) hw0 hQ hidx ht Y
    (f := f) (fun y _ ↦ hmono y) (fun y _ O ↦ by simp only [hf]; split_ifs <;> norm_num)
    (fun y _ O ↦ by simp only [hf]; split_ifs <;> norm_num)
    (B := fun y ↦ ball (cellBlock r) cellDist y n)
    (fun y hy ↦ (ball_subset_oneTile hM (hYin y hy)).trans (filter_subset _ _))
    (fun y _ O ↦ hball y O) (k := 2 * (2 * n + 1) ^ (d + 1)) fun e ↦
      (card_le_card (filter_subset_filter _ (subset_univ Y))).trans (card_ball_mem_le e n)
  have hwall := mean_walls_le G (d := d) (r := r) hq hα hβ hA0 hM t₁
  -- one cell
  have hpos₁ := weight_pos (K := K) (D := D) (expOdds_pos hw0 t₁)
  have hpos₂ := expOdds_pos hw0 t₂
  have hleft : ∀ y ∈ Y, 1 - ε ≤ mean (weight K (expOdds w t₁) D) (f y) := fun y _ ↦ by
    simp only [hf]
    rw [mean_not hpos₁]
    linarith [h y]
  set θ := badProb G d M M r q α β r t₂ A x with hθ
  have hright : ∀ y ∈ Y, boxMean K D (expOdds w t₂) (tileBonds d M r A) (f y) ≤ 1 - θ :=
    fun y hy ↦ by
      have hsub := ball_subset_oneTile (r := r) hM (hYin y hy)
      have hloc : ∀ O, f y O = f y (O ∩ oneTile r A y) := fun O ↦ by
        rw [hball y O, hball y (O ∩ oneTile r A y), inter_assoc, inter_eq_right.2 hsub]
      have hloc' : ∀ O, f y O = f y (O ∩ tileBonds d M r A) := fun O ↦ by
        rw [hball y O, hball y (O ∩ tileBonds d M r A), inter_assoc,
          inter_eq_right.2 (hsub.trans (filter_subset _ _))]
      rw [← freeBox_eq hpos₂ (hmono y) hloc', freeBox_eq_of_separated (S := ends) hpos₂
        (filter_subset _ _) (fun e he e' he' h' ↦ disjoint_ends he he' h') (hmono y) hloc]
      have hle : ball (cellBlock r) cellDist y A ⊆ ball (cellBlock r) cellDist y (2 * A) :=
        biUnion_subset_biUnion_of_subset_left _ fun z hz ↦
          mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.trans (by omega)⟩
      refine (freeBox_mono hpos₂ ((oneTile_subset_ball hA0 y).trans hle) (hmono y) hloc).trans ?_
      have h1 : θ = badProb G d M M r q α β r t₂ A y := badProb_eq G hq hα hβ hr t₂ A x y
      have h2 : badProb G d M M r q α β r t₂ A y =
          freeBox K D (expOdds w t₂) (ball (cellBlock r) cellDist y (2 * A))
            fun O ↦ if FarBad (IsBadCell r) CellAdj cellDist y A O then 1 else 0 := by
        rw [badProb, funext (odds_eq_expOdds_apply q α β _ t₂)]
        rfl
      have h3 := weight_pos (K := boxSub K (ball (cellBlock r) cellDist y (2 * A))) (D := D) hpos₂
      rw [h1, h2, freeBox, freeBox, ← mean_not h3]
      refine mean_mono h3 fun O ↦ ?_
      simp only [hf]
      by_cases h4 : FarBad (IsBadCell r) CellAdj cellDist y n O
      · rw [ite_eq_right (not_not.2 h4)]
        split_ifs <;> norm_num
      · rw [ite_eq_left h4, ite_eq_left fun h5 : FarBad (IsBadCell r) CellAdj cellDist y A O ↦
          h4 (farBad_anti hS.dist_self hS.dist_triangle hS.dist_adj (by omega) h5)]
  -- the numbers
  have h1 := (sum_le_sum hleft).trans (hcut.trans (add_le_add_left (sum_le_sum hright) _))
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have hdt : 0 < t₂ - t₁ := sub_pos.2 ht
  have hlog : 0 ≤ Real.log (Nat.card G) := Real.log_nonneg (Nat.one_le_cast.2 hQ)
  have hAr : (0 : ℝ) < A := Nat.cast_pos.2 hA0
  have hYr : (0 : ℝ) < #Y := Nat.cast_pos.2 hY0
  set a := α * Real.exp t₁ with ha
  have ha0 : 0 ≤ a := by have := Real.exp_pos t₁; positivity
  set k : ℝ := ((2 * (2 * n + 1) ^ (d + 1) : ℕ) : ℝ) with hk
  have h2 : (M : ℝ) ^ d * P * A ≤ 2 ^ (d + 1) * #Y := by
    have h3 : M ^ d * P * A ≤ 2 ^ (d + 1) * #Y := by
      refine le_trans (le_of_eq ?_) hYc
      rw [pow_succ, mul_assoc, mul_comm P A, ← hM]
    exact_mod_cast h3
  have h4 : k * (mean (weight K (expOdds w t₁) D) (fun O ↦ (#(O \ tileBonds d M r A) : ℝ)) *
      Real.log (Nat.card G) / (t₂ - t₁)) ≤
        #Y * (tileConst d (Nat.card G) n a / (A * (t₂ - t₁))) := by
    have h5 : k * (M ^ d * P * (1 + d * a) * Real.log (Nat.card G) / (t₂ - t₁)) ≤
        #Y * (tileConst d (Nat.card G) n a / (A * (t₂ - t₁))) := by
      have h6 : #Y * (tileConst d (Nat.card G) n a / (A * (t₂ - t₁))) =
          2 ^ (d + 1) * #Y * (k * ((1 + d * a) * Real.log (Nat.card G)) / (A * (t₂ - t₁))) := by
        rw [tileConst, hk]
        push_cast
        ring
      have h7 : k * (M ^ d * P * (1 + d * a) * Real.log (Nat.card G) / (t₂ - t₁)) =
          M ^ d * P * A * (k * ((1 + d * a) * Real.log (Nat.card G)) / (A * (t₂ - t₁))) := by
        field_simp
      rw [h6, h7]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    refine le_trans ?_ h5
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hwall hlog) hdt.le) (by positivity)
  have h5 : (#Y : ℝ) * (1 - ε) ≤
      #Y * (1 - θ + tileConst d (Nat.card G) n a / (A * (t₂ - t₁))) := by
    rw [mul_add]
    linarith
  have h6 := le_of_mul_le_mul_left h5 hYr
  linarith

end LGT.SpaceTime

end
