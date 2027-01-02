/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CubeDecay
import LGTLean.Net.FieldCells
import LGTLean.Net.FieldCellScale
import LGTLean.Net.SpaceTimeCells

/-!
# Chains of bad cells at one scale, for all outsides

The cells of `LGTLean/Net/FieldCells.lean` in a box and those of the quantum Potts model on the
space-time torus (`LGT.SpaceTime.IsOpenCell`).

* `LGT.HomogeneousClusters.boxMean_eq_outer`: the free box in terms of probabilities.
* `LGT.CubicCells.good_of_isOpenCell`: an open cell of the torus is a good cell of the box, if its
  links in space are not open. Here closed plaquettes are open bonds.
* `LGT.CubicCells.CellDecay`: chains of bad cells decay exponentially on the torus with a free
  boundary, for a given number of steps in a unit of time.
* `LGT.CubicCells.mean_farBad_le`: **then for every outside of a sub-box the probability of a chain
  of `N` bad cells is at most `C e^{-c N}` plus twice the bound `LGT.CubicCells.columnBound`** for
  an open link in space or an open column of links in time in the sub-box.

*Proof of the last.* Being bad is increasing in the open elements, so the outside with all elements
open is the worst one. Without open links in space and without open columns the links in time are
removed by gauge transformations of the sub-box, and the closed plaquettes are the open bonds of
Potts clusters with a free boundary. The interior of the sub-box is a part of a large torus.
-/

open Finset

noncomputable section

namespace LGT

namespace HomogeneousClusters

open Clusters RandomCluster

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Type*} [CommGroup G] [Finite G]
  {S : E → Finset V}

/-- **The free box** in terms of probabilities: all elements outside are closed. -/
theorem boxMean_eq_outer {a : E → ℝ} (ha : ∀ e, 0 < a e) (J : Finset E) (F : Finset E → ℝ) :
    boxMean (fun e ↦ constOn G (S e)) (constOn G (∅ : Finset V)) a J F =
      FactorClusters.mean (clusterFactor G S ∅) (SpinClusters.outerValues J (oddsProb a) ∅) F := by
  set c : ℝ := ∏ e ∈ J, (1 + a e) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ by linarith [ha e]
  have key : ∀ F : Finset E → ℝ, ∑ I : Finset J, F (ofBox I) *
      weight (fun e : J ↦ constOn G (S e)) (fun e : J ↦ a e) (constOn G (∅ : Finset V)) I =
        c * ∑ O, F O * FactorClusters.weight (clusterFactor G S ∅)
          (SpinClusters.outerValues J (oddsProb a) ∅) O := fun F ↦ by
    rw [FactorClusters.sum_outerValues, mul_sum]
    refine sum_bij (fun I _ ↦ ofBox I) (fun I _ ↦ mem_powerset.2 fun e he ↦ (mem_ofBox.1 he).1)
      (fun I _ I' _ h ↦ map_injective _ h) (fun A hA ↦ ?_) fun I _ ↦ ?_
    · refine ⟨univ.filter fun e : J ↦ (e : E) ∈ A, mem_univ _, ?_⟩
      ext e
      simp only [mem_ofBox, mem_filter, mem_univ, true_and, exists_prop]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_powerset.1 hA h, h⟩⟩
    · have h1 := weight_union (K := fun e ↦ constOn G (S e)) (a := a)
        (D := constOn G (∅ : Finset V)) (O := ∅) (J := J) (disjoint_empty_left _) I
      have h2 : comp (fun e ↦ constOn G (S e)) (constOn G (∅ : Finset V)) (∅ : Finset E) =
          constOn G (∅ : Finset V) := by simp [comp]
      rw [h2, empty_union, prod_empty, one_mul] at h1
      have h3 : (∏ e ∈ J, if e ∈ ofBox I then oddsProb a e else 1 - oddsProb a e) * c =
          ∏ e ∈ ofBox I, a e := by
        have h4 : ofBox I = J.filter fun e ↦ e ∈ ofBox I := by
          ext e
          rw [mem_filter]
          exact ⟨fun h ↦ ⟨(mem_ofBox.1 h).1, h⟩, fun h ↦ h.2⟩
        rw [hc, ← prod_mul_distrib]
        conv_rhs => rw [h4, prod_filter]
        refine prod_congr rfl fun e _ ↦ ?_
        have := ha e
        rw [oddsProb]
        split_ifs <;> field_simp
        ring
      have h5 : clusterFactor G S ∅ (ofBox I) =
          (Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G (∅ : Finset V)) (ofBox I)) : ℝ) :=
        rfl
      simp only [empty_sdiff, union_empty]
      rw [← h1, weight, h5, ← h3]
      ring
  have h1 := key fun _ ↦ 1
  simp only [one_mul] at h1
  rw [boxMean, DecisionTree.mean, FactorClusters.mean, key, h1, mul_div_mul_left _ _ hc0]

end HomogeneousClusters

namespace CubicCells

open Clusters HomogeneousClusters SpaceTime BadChains FactorClusters

variable {n : Fin 3 → ℕ} {m M N' : ℕ}

/-! ### Cells of the box and cells of the torus -/

/-- The distance of two cells. -/
def boxCellDist (a b : Fin 3 → ℤ) : ℕ := univ.sup fun j ↦ (a j - b j).natAbs

theorem boxCellDist_le_iff {a b : Fin 3 → ℤ} {k : ℕ} :
    boxCellDist a b ≤ k ↔ ∀ j, (a j - b j).natAbs ≤ k := by simp [boxCellDist, Finset.sup_le_iff]

/-- The bond of the torus that belongs to a plaquette. -/
def plaqBond (M T : ℕ) (q : (Fin 3 → ℤ) × Fin 3) : Bond 2 M T :=
  (cubeTorusPoint 2 M T (q.1 - unit q.2), (dirEquiv 2).symm q.2)

theorem dirEquiv_symm : (dirEquiv 2).symm 2 = none ∧ (dirEquiv 2).symm 0 = some 0 ∧
    (dirEquiv 2).symm 1 = some 1 :=
  ⟨(Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl⟩

theorem plaqBond_inj {T L : ℕ} (hM : L + 1 < M) (hT : L + 1 < T) {q q' : (Fin 3 → ℤ) × Fin 3}
    (hq : ∀ j, 0 ≤ q.1 j ∧ q.1 j ≤ L) (hq' : ∀ j, 0 ≤ q'.1 j ∧ q'.1 j ≤ L)
    (h : plaqBond M T q = plaqBond M T q') : q = q' := by
  obtain ⟨x, k⟩ := q
  obtain ⟨x', k'⟩ := q'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : k = k' := (dirEquiv 2).symm.injective h2
  have h3 := cubeTorusPoint_inj (fun j ↦ by
    have := hq j; have := hq' j
    rw [Pi.sub_apply, Pi.sub_apply, abs_lt]; dsimp only at *; omega) (fun j ↦ by
    have := hq j; have := hq' j
    rw [Pi.sub_apply, Pi.sub_apply, abs_lt]; dsimp only at *; omega) h1
  exact Prod.ext (sub_left_injective h3) rfl

/-- The steps of a slab. -/
theorem slab_cell [NeZero N'] (a : Fin 3 → ℤ) (h0 : 0 ≤ a 2) (h1 : a 2 < N') (j : ℕ) :
    ((cubeTorusPoint 2 M N' a).1, slabTime m (cubeTorusPoint 2 M N' a).2 j) =
      cubeTorusPoint 2 M (N' * m) ![a 0, a 1, a 2 * m + j] := by
  refine Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) ?_
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le h0
  have h2 : ((a 2 : ℤ) : ZMod N').val = u := by
    rw [hu, Int.cast_natCast, ZMod.val_cast_of_lt (by omega)]
  change ((((a 2 : ℤ) : ZMod N').val * m + j : ℕ) : ZMod (N' * m)) =
    ((a 2 * m + j : ℤ) : ZMod (N' * m))
  rw [h2, hu]
  push_cast
  rfl

/-- **An open cell of the torus is a good cell of the box**, apart from the links. -/
theorem good_of_isOpenCell [NeZero M] [NeZero N'] [NeZero m] {L : ℕ} (hn : ∀ j, n j ≤ L)
    (hM : L + 1 < M) (hN : L + 1 < N') {ι : BoxPlaq n ↪ Bond 2 M (N' * m)}
    (hι : ∀ p, ι p = plaqBond M (N' * m) (cellPoint p)) {a : Fin 3 → ℤ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : a 0 < L ∧ a 1 < L ∧ (a 2 + 1) * m ≤ L)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)} {C : Finset (BoxPlaq n)} (hC : C ⊆ closedPart O)
    (h : IsOpenCell m (cubeTorusPoint 2 M N' a) (C.map ι)) :
    (∀ t, a 2 * m < t → t ≤ (a 2 + 1) * m → ClosedAt O (![a 0, a 1, t], 2)) ∧
    (∀ s : ℤ, s = 0 ∨ s = 1 →
      ∃ t, a 2 * m ≤ t ∧ t < (a 2 + 1) * m ∧ ClosedAt O (![a 0 + s, a 1, t], 0)) ∧
    ∀ s : ℤ, s = 0 ∨ s = 1 →
      ∃ t, a 2 * m ≤ t ∧ t < (a 2 + 1) * m ∧ ClosedAt O (![a 0, a 1 + s, t], 1) := by
  have hm : 1 ≤ m := NeZero.pos m
  have hT : L + 1 < N' * m := hN.trans_le (Nat.le_mul_of_pos_right _ hm)
  have h00 := ha0 0
  have h01 := ha0 1
  have h02 := mul_nonneg (ha0 2) (Nat.cast_nonneg (α := ℤ) m)
  have h2 : a 2 < N' := by
    have h3 : a 2 + 1 ≤ (a 2 + 1) * m := le_mul_of_one_le_right (by linarith [ha0 2])
      (by exact_mod_cast hm)
    have := ha1.2.2
    omega
  have e1 : (a 2 + 1) * m = a 2 * m + m := by ring
  have hr := ha1.2.2
  rw [e1] at hr
  -- a bond that is open comes from a closed plaquette
  have key : ∀ q : (Fin 3 → ℤ) × Fin 3, (∀ j, 0 ≤ q.1 j ∧ q.1 j ≤ L) →
      plaqBond M (N' * m) q ∈ C.map ι → ClosedAt O q := fun q hq h3 ↦ by
    obtain ⟨p, hp, h4⟩ := mem_map.1 h3
    rw [hι] at h4
    refine ⟨p, plaqBond_inj hM hT (fun j ↦ ?_) hq h4, ?_⟩
    · have h5 := (p.val.1 j).isLt
      have h6 := hn j
      simp only [cellPoint]
      omega
    · simpa [closedPart] using hC hp
  obtain ⟨d2, d0, d1⟩ := dirEquiv_symm
  have hu := fun x y z ↦ vec_sub_unit x y z
  have hpt : ∀ (i : Fin 2) (j : ℕ), ((cubeTorusPoint 2 M N' a).1 - Pi.single i 1,
      slabTime m (cubeTorusPoint 2 M N' a).2 j) = cubeTorusPoint 2 M (N' * m)
        (![a 0, a 1, a 2 * m + j] - unit (if i = 0 then 0 else 1)) := fun i j ↦ by
    have h3 := slab_cell (M := M) (m := m) a (ha0 2) h2 j
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    refine Prod.ext (funext fun i' ↦ ?_) (h5.trans ?_)
    · fin_cases i <;> fin_cases i' <;> simp [cubeTorusPoint, dirOf, unit]
    · fin_cases i <;> simp [cubeTorusPoint, unit]
  refine ⟨fun t h3 h4 ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [e1] at h4
    obtain ⟨j, hj⟩ : ∃ j : ℕ, t = a 2 * m + j + 1 := ⟨(t - a 2 * m - 1).toNat, by omega⟩
    refine key _ (fun i ↦ by fin_cases i <;> simp <;> omega) ?_
    convert h.1 j (by omega) using 1
    rw [slab_cell a (ha0 2) h2 j, plaqBond, d2, (hu _ _ _).2.2, hj, add_sub_cancel_right]
  · rcases hs with rfl | rfl
    · obtain ⟨j, hj, h3⟩ := (h.2 0).2
      refine ⟨a 2 * m + j, by omega, by omega, key _ (fun i ↦ by
        fin_cases i <;> simp <;> omega) ?_⟩
      rw [hpt 0 j] at h3
      rw [plaqBond, d0, add_zero]
      exact h3
    · obtain ⟨j, hj, h3⟩ := (h.2 0).1
      refine ⟨a 2 * m + j, by omega, by omega, key _ (fun i ↦ by
        fin_cases i <;> simp <;> omega) ?_⟩
      rw [slab_cell a (ha0 2) h2 j] at h3
      rw [plaqBond, d0, (hu _ _ _).1, add_sub_cancel_right]
      exact h3
  · rcases hs with rfl | rfl
    · obtain ⟨j, hj, h3⟩ := (h.2 1).2
      refine ⟨a 2 * m + j, by omega, by omega, key _ (fun i ↦ by
        fin_cases i <;> simp <;> omega) ?_⟩
      rw [hpt 1 j] at h3
      rw [plaqBond, d1, add_zero]
      exact h3
    · obtain ⟨j, hj, h3⟩ := (h.2 1).1
      refine ⟨a 2 * m + j, by omega, by omega, key _ (fun i ↦ by
        fin_cases i <;> simp <;> omega) ?_⟩
      rw [slab_cell a (ha0 2) h2 j] at h3
      rw [plaqBond, d1, (hu _ _ _).2.1, add_sub_cancel_right]
      exact h3

/-! ### The sub-box around a cell -/

/-- The lower corner of the sub-box with `K` cells to each side of a cell. -/
def cellLo (m : ℕ) (y : Fin 3 → ℤ) (K : ℕ) (j : Fin 3) : ℕ := (blockSide 2 m j * (y j - K)).toNat

/-- The upper corner. -/
def cellHi (m : ℕ) (y : Fin 3 → ℤ) (K : ℕ) (j : Fin 3) : ℕ :=
  (blockSide 2 m j * (y j + K + 1)).toNat

/-- This sub-box is in the box. -/
def IsDeepCell (n : Fin 3 → ℕ) (m : ℕ) (y : Fin 3 → ℤ) (K : ℕ) : Prop :=
  ∀ j, K ≤ y j ∧ blockSide 2 m j * (y j + K + 1) ≤ n j

theorem cell_corners {y : Fin 3 → ℤ} {K : ℕ} (h : IsDeepCell n m y K) (j : Fin 3) :
    (cellLo m y K j : ℤ) = blockSide 2 m j * (y j - K) ∧
      (cellHi m y K j : ℤ) = blockSide 2 m j * (y j + K + 1) := by
  have := (h j).1
  have h1 : (0 : ℤ) ≤ blockSide 2 m j := Nat.cast_nonneg _
  exact ⟨Int.toNat_of_nonneg (mul_nonneg h1 (by omega)),
    Int.toNat_of_nonneg (mul_nonneg h1 (by omega))⟩

/-- The coordinates of a unit of time inside of the sub-box. -/
theorem time_bounds (hm : 0 < m) {y a : Fin 3 → ℤ} {K : ℕ} (ha : (y 2 - a 2).natAbs ≤ K) :
    (m : ℤ) * (y 2 - (K + 1 : ℕ)) + 1 ≤ a 2 * m ∧
      (a 2 + 1) * m + 1 ≤ m * (y 2 + (K + 1 : ℕ) + 1) := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  push_cast
  constructor <;> nlinarith [show y 2 - K ≤ a 2 by omega, show a 2 ≤ y 2 + K by omega]

theorem innerPlaq_of_cell (hm : 0 < m) {y a : Fin 3 → ℤ} {K : ℕ}
    (hy : IsDeepCell n m y (K + 1)) (ha : boxCellDist y a ≤ K) {p : BoxPlaq n}
    (hp : PlaqCell m (cellPoint p) a) :
    InnerPlaq (cellLo m y (K + 1)) (cellHi m y (K + 1)) p := by
  have hd := boxCellDist_le_iff.1 ha
  obtain ⟨h0, h1, h2⟩ := hp
  obtain ⟨t1, t2⟩ := time_bounds hm (hd 2)
  obtain ⟨u1, u2⟩ := unit_of_div hm (if (cellPoint p).2 = 2 then (cellPoint p).1 2 - 1 else
    (cellPoint p).1 2)
  rw [← h2] at u1 u2
  have c := cell_corners hy
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  have d0 := hd 0; have d1 := hd 1
  rw [show blockSide 2 m 0 = 1 from rfl, Nat.cast_one, one_mul, one_mul] at c0
  rw [show blockSide 2 m 1 = 1 from rfl, Nat.cast_one, one_mul, one_mul] at c1
  rw [show blockSide 2 m 2 = m from rfl] at c2
  rw [← c2.1] at t1
  rw [← c2.2] at t2
  push_cast at c0 c1
  have e : ∀ j, (cellPoint p).1 j = ((p.val.1 j : ℕ) : ℤ) := fun _ ↦ rfl
  have e' : (cellPoint p).2 = p.val.2 := rfl
  rw [e'] at h0 h1 u1 u2
  rw [e] at h0 h1
  rw [e] at u1 u2
  unfold InnerPlaq plaqsIn
  rw [Set.mem_ofPred_eq]
  generalize p.val.2 = k at *
  constructor
  · intro j
    fin_cases k <;> fin_cases j <;> simp at h0 h1 u1 u2 ⊢ <;> omega
  · fin_cases k <;> simp at h0 h1 u1 u2 ⊢ <;> omega

theorem innerLink_of_cell (hm : 0 < m) {y a : Fin 3 → ℤ} {K : ℕ}
    (hy : IsDeepCell n m y (K + 1)) (ha : boxCellDist y a ≤ K) {l : BoxLink n}
    (hp : LinkCell m (cellPoint l) a) :
    InnerLink (cellLo m y (K + 1)) (cellHi m y (K + 1)) l := by
  have hd := boxCellDist_le_iff.1 ha
  obtain ⟨h0, h1, h2⟩ := hp
  obtain ⟨t1, t2⟩ := time_bounds hm (hd 2)
  obtain ⟨u1, u2⟩ := unit_of_div hm (if (cellPoint l).2 = 2 then (cellPoint l).1 2 else
    (cellPoint l).1 2 - 1)
  rw [← h2] at u1 u2
  have c := cell_corners hy
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  have d0 := hd 0; have d1 := hd 1
  rw [show blockSide 2 m 0 = 1 from rfl, Nat.cast_one, one_mul, one_mul] at c0
  rw [show blockSide 2 m 1 = 1 from rfl, Nat.cast_one, one_mul, one_mul] at c1
  rw [show blockSide 2 m 2 = m from rfl] at c2
  rw [← c2.1] at t1
  rw [← c2.2] at t2
  push_cast at c0 c1
  have e : ∀ j, (cellPoint l).1 j = ((l.val.1 j : ℕ) : ℤ) := fun _ ↦ rfl
  have e' : (cellPoint l).2 = l.val.2 := rfl
  rw [e'] at h0 h1 u1 u2
  rw [e] at h0 h1
  rw [e] at u1 u2
  unfold InnerLink linksIn
  rw [Set.mem_ofPred_eq]
  generalize l.val.2 = k at *
  constructor
  · intro j
    fin_cases k <;> fin_cases j <;> simp at h0 h1 u1 u2 ⊢ <;> omega
  · intro j hj
    fin_cases k <;> fin_cases j <;> simp at h0 h1 u1 u2 hj ⊢ <;> omega

/-! ### Neighbours and distances on the torus -/

theorem natAbs_cast {T : ℕ} [NeZero T] {a : ℤ} (h : 2 * a.natAbs < T) :
    ((a : ZMod T)).valMinAbs.natAbs = a.natAbs := by
  congr 1
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> omega

theorem cellDist_cubeTorusPoint [NeZero M] [NeZero N'] {a b : Fin 3 → ℤ}
    (h : ∀ j, 2 * (a j - b j).natAbs < M ∧ 2 * (a j - b j).natAbs < N') :
    cellDist (cubeTorusPoint 2 M N' a) (cubeTorusPoint 2 M N' b) = boxCellDist a b := by
  have key : ∀ k, cellDist (cubeTorusPoint 2 M N' a) (cubeTorusPoint 2 M N' b) ≤ k ↔
      boxCellDist a b ≤ k := fun k ↦ by
    have e : ∀ (T : ℕ) (x y : ℤ), (x : ZMod T) - y = ((x - y : ℤ) : ZMod T) := fun T x y ↦ by
      push_cast; rfl
    rw [cellDist_le_iff, boxCellDist_le_iff, Fin.forall_fin_two, Fin.forall_fin_succ,
      Fin.forall_fin_two]
    change (((a 0 : ZMod M) - (b 0 : ZMod M)).valMinAbs.natAbs ≤ k ∧
      ((a 1 : ZMod M) - (b 1 : ZMod M)).valMinAbs.natAbs ≤ k) ∧
        ((a 2 : ZMod N') - (b 2 : ZMod N')).valMinAbs.natAbs ≤ k ↔
          (a 0 - b 0).natAbs ≤ k ∧ (a 1 - b 1).natAbs ≤ k ∧ (a 2 - b 2).natAbs ≤ k
    rw [e, e, e, natAbs_cast (h 0).1, natAbs_cast (h 1).1, natAbs_cast (h 2).2, and_assoc]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

theorem cellAdj_cubeTorusPoint {a b : Fin 3 → ℤ} (h : CellNear a b) :
    CellAdj (cubeTorusPoint 2 M N' a) (cubeTorusPoint 2 M N' b) := by
  obtain ⟨h1, j, hj⟩ := h
  let z : Fin 3 → ℤ := fun i ↦ min (a i) (b i)
  obtain ⟨k, l, hkl, hjkl⟩ : ∃ k l : Option (Fin 2), k ≠ l ∧
      ∀ i, i = j ∨ i = dirOf 2 k ∨ i = dirOf 2 l :=
    (by decide : ∀ j : Fin 3, ∃ k l : Option (Fin 2), k ≠ l ∧
      ∀ i, i = j ∨ i = dirOf 2 k ∨ i = dirOf 2 l) j
  have key : ∀ c : Fin 3 → ℤ, (∀ i, z i ≤ c i ∧ c i ≤ z i + 1) → c j = z j →
      cubeTorusPoint 2 M N' c = cubeTorusPoint 2 M N' z ∨
      cubeTorusPoint 2 M N' c = cubeTorusPoint 2 M N' z + step k ∨
      cubeTorusPoint 2 M N' c = cubeTorusPoint 2 M N' z + step l ∨
      cubeTorusPoint 2 M N' c = cubeTorusPoint 2 M N' z + step k + step l := fun c hc hcj ↦ by
    have hne : dirOf 2 k ≠ dirOf 2 l := fun g ↦ hkl (dirOf_injective 2 g)
    have hk := hc (dirOf 2 k)
    have hl := hc (dirOf 2 l)
    have hu : ∀ i i' : Fin 3, unit i i' = if i' = i then 1 else 0 := fun i i' ↦
      Pi.single_apply _ _ _
    have e : ∀ w : Fin 3 → ℤ, (∀ i, i = j ∨ i = dirOf 2 k ∨ i = dirOf 2 l → c i = w i) →
        cubeTorusPoint 2 M N' c = cubeTorusPoint 2 M N' w := fun w hw ↦
      congrArg _ (funext fun i ↦ hw i (hjkl i))
    rcases (by omega : c (dirOf 2 k) = z (dirOf 2 k) ∨ c (dirOf 2 k) = z (dirOf 2 k) + 1) with
      hk' | hk' <;>
    rcases (by omega : c (dirOf 2 l) = z (dirOf 2 l) ∨ c (dirOf 2 l) = z (dirOf 2 l) + 1) with
      hl' | hl'
    · refine .inl (e z ?_)
      rintro i (rfl | rfl | rfl) <;> assumption
    · refine .inr (.inr (.inl ?_))
      rw [← cubeTorusPoint_add_unit]
      refine e _ ?_
      by_cases g : j = dirOf 2 l
      · rw [g] at hcj; omega
      rintro i (rfl | rfl | rfl) <;> rw [Pi.add_apply, hu]
      · rw [ite_eq_right g, hcj, add_zero]
      · rw [ite_eq_right hne, hk', add_zero]
      · rw [ite_eq_left rfl, hl']
    · refine .inr (.inl ?_)
      rw [← cubeTorusPoint_add_unit]
      refine e _ ?_
      by_cases g : j = dirOf 2 k
      · rw [g] at hcj; omega
      rintro i (rfl | rfl | rfl) <;> rw [Pi.add_apply, hu]
      · rw [ite_eq_right g, hcj, add_zero]
      · rw [ite_eq_left rfl, hk']
      · rw [ite_eq_right hne.symm, hl', add_zero]
    · refine .inr (.inr (.inr ?_))
      rw [← cubeTorusPoint_add_unit, ← cubeTorusPoint_add_unit]
      refine e _ ?_
      by_cases g : j = dirOf 2 k
      · rw [g] at hcj; omega
      by_cases g' : j = dirOf 2 l
      · rw [g'] at hcj; omega
      rintro i (rfl | rfl | rfl) <;> rw [Pi.add_apply, Pi.add_apply, hu, hu]
      · rw [ite_eq_right g, ite_eq_right g', hcj, add_zero, add_zero]
      · rw [ite_eq_left rfl, ite_eq_right hne, hk', add_zero]
      · rw [ite_eq_right hne.symm, ite_eq_left rfl, hl', add_zero]
  refine ⟨cubeTorusPoint 2 M N' z, k, l, hkl, key a (fun i ↦ ?_) ?_, key b (fun i ↦ ?_) ?_⟩
  · have := abs_le.1 (h1 i); simp only [z]; omega
  · simp only [z]; omega
  · have := abs_le.1 (h1 i); simp only [z]; omega
  · simp only [z]; omega

/-! ### The bonds of a ball of cells -/

/-- Every cell of the torus near the cell of `y` is a cell of the lattice near `y`. -/
theorem exists_cell_of_dist [NeZero M] [NeZero N'] {y : Fin 3 → ℤ} {k : ℕ} {Z : Vertex 2 M N'}
    (h : cellDist (cubeTorusPoint 2 M N' y) Z ≤ k) :
    ∃ a, boxCellDist y a ≤ k ∧ cubeTorusPoint 2 M N' a = Z := by
  obtain ⟨h1, h2⟩ := cellDist_le_iff.1 h
  have key : ∀ (T : ℕ) (x : ℤ) (w : ZMod T),
      ((x - ((x : ZMod T) - w).valMinAbs : ℤ) : ZMod T) = w := fun T x w ↦ by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, sub_sub_cancel]
  refine ⟨![y 0 - ((y 0 : ZMod M) - Z.1 0).valMinAbs, y 1 - ((y 1 : ZMod M) - Z.1 1).valMinAbs,
    y 2 - ((y 2 : ZMod N') - Z.2).valMinAbs], boxCellDist_le_iff.2 fun j ↦ ?_,
    Prod.ext (funext fun i ↦ ?_) (key _ _ _)⟩
  · fin_cases j
    · change (y 0 - (y 0 - _)).natAbs ≤ k
      rw [sub_sub_cancel]; exact h1 0
    · change (y 1 - (y 1 - _)).natAbs ≤ k
      rw [sub_sub_cancel]; exact h1 1
    · change (y 2 - (y 2 - _)).natAbs ≤ k
      rw [sub_sub_cancel]; exact h2
  · fin_cases i
    exacts [key _ _ _, key _ _ _]

/-- **The bonds of the ball around a cell belong to plaquettes in the interior of the sub-box.** -/
theorem ball_subset_map [NeZero M] [NeZero N'] [NeZero m] {ι : BoxPlaq n ↪ Bond 2 M (N' * m)}
    (hι : ∀ p, ι p = plaqBond M (N' * m) (cellPoint p)) (hN : n 2 < N') {y : Fin 3 → ℤ} {K : ℕ}
    (hy : IsDeepCell n m y (K + 1)) :
    ball (cellBlock (d := 2) m) cellDist (cubeTorusPoint 2 M N' y) K ⊆
      (interiorPlaqs n (cellLo m y (K + 1)) (cellHi m y (K + 1))).map ι := by
  have hm := NeZero.pos m
  intro b hb
  obtain ⟨Z, hZ, hbZ⟩ := mem_biUnion.1 hb
  obtain ⟨a, ha, rfl⟩ := exists_cell_of_dist (mem_filter.1 hZ).2
  obtain ⟨j, hj, h1, h2⟩ := mem_cellBlock.1 hbZ
  have hd := boxCellDist_le_iff.1 ha
  obtain ⟨t1, t2⟩ := time_bounds hm (hd 2)
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2
  rw [show blockSide 2 m 0 = 1 from rfl, Nat.cast_one, one_mul] at hy0
  rw [show blockSide 2 m 1 = 1 from rfl, Nat.cast_one, one_mul] at hy1
  rw [show blockSide 2 m 2 = m from rfl] at hy2
  push_cast at hy0 hy1 hy2 t1 t2
  have ha2 : 0 ≤ a 2 := by omega
  have ham := mul_nonneg ha2 (Nat.cast_nonneg (α := ℤ) m)
  have e1 : (a 2 + 1) * m = a 2 * m + m := by ring
  rw [e1] at t2
  have ha3 : a 2 < N' := by
    have h3 : a 2 + 1 ≤ (a 2 + 1) * m := le_mul_of_one_le_right (by omega) (by exact_mod_cast hm)
    rw [e1] at h3
    omega
  -- a place with this bond is a plaquette in the interior
  have key : ∀ q : (Fin 3 → ℤ) × Fin 3, (∀ i, 0 ≤ q.1 i ∧ q.1 i + (if i = q.2 then 0 else 1) ≤ n i)
      → PlaqCell m q a → plaqBond M (N' * m) q = b →
        b ∈ (interiorPlaqs n (cellLo m y (K + 1)) (cellHi m y (K + 1))).map ι := by
    intro q hq hqa hb
    obtain ⟨p, rfl⟩ := exists_plaq hq
    exact mem_map.2 ⟨p, mem_interiorPlaqs.2 (innerPlaq_of_cell hm hy ha hqa), (hι p).trans hb⟩
  obtain ⟨d2', d0', d1'⟩ := dirEquiv_symm
  have hs := slab_cell (M := M) (m := m) a ha2 ha3 j
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj hs
  have hu := fun x y z ↦ vec_sub_unit x y z
  have hq1 : (a 2 * m + j) / (m : ℤ) = a 2 := div_eq_of_unit hm (by omega) (by omega)
  obtain ⟨⟨b1, b2⟩, o⟩ := b
  dsimp only at h1 h2
  rcases o with - | i
  · have h3 : b1 = (cubeTorusPoint 2 M N' a).1 := h2.resolve_right fun ⟨_, h, _⟩ ↦ by cases h
    refine key (![a 0, a 1, a 2 * m + j + 1], 2) (fun i ↦ by fin_cases i <;> simp <;> omega)
      ⟨.inl rfl, .inl rfl, ?_⟩ ?_
    · simpa using hq1.symm
    · rw [plaqBond, d2', (hu _ _ _).2.2, add_sub_cancel_right, ← hs, h1, h3]
  · rcases h2 with h2 | ⟨i', hi', h2⟩
    · fin_cases i
      · refine key (![a 0 + 1, a 1, a 2 * m + j], 0) (fun i ↦ by fin_cases i <;> simp <;> omega)
          ⟨.inr ⟨rfl, by simp⟩, .inl rfl, by simpa using hq1.symm⟩ ?_
        rw [plaqBond, d0', (hu _ _ _).1, add_sub_cancel_right, ← hs, h1, h2]
        rfl
      · refine key (![a 0, a 1 + 1, a 2 * m + j], 1) (fun i ↦ by fin_cases i <;> simp <;> omega)
          ⟨.inl rfl, .inr ⟨rfl, by simp⟩, by simpa using hq1.symm⟩ ?_
        rw [plaqBond, d1', (hu _ _ _).2.1, add_sub_cancel_right, ← hs, h1, h2]
        rfl
    · obtain rfl : i = i' := Option.some_inj.1 hi'
      fin_cases i
      · refine key (![a 0, a 1, a 2 * m + j], 0) (fun i ↦ by fin_cases i <;> simp <;> omega)
          ⟨.inl rfl, .inl rfl, by simpa using hq1.symm⟩ ?_
        rw [plaqBond, d0', h1, h2, hs2]
        refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) rfl
        · fin_cases i <;> simp [cubeTorusPoint, dirOf, unit]
        · simp [cubeTorusPoint, unit]
      · refine key (![a 0, a 1, a 2 * m + j], 1) (fun i ↦ by fin_cases i <;> simp <;> omega)
          ⟨.inl rfl, .inl rfl, by simpa using hq1.symm⟩ ?_
        rw [plaqBond, d1', h1, h2, hs2]
        refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) rfl
        · fin_cases i <;> simp [cubeTorusPoint, dirOf, unit]
        · simp [cubeTorusPoint, unit]

/-! ### One scale -/

variable {B : Type*} [AddCommGroup B] [Finite B] {α β C c : ℝ}

/-- **Chains of bad cells decay with a free boundary**, for `m` steps in a unit of time: the
probability of a chain of `k` cells is at most `C e^{-c k}` in all large tori. -/
def CellDecay (B : Type*) [AddCommGroup B] [Finite B] (m : ℕ) [NeZero m] (α β C c : ℝ) : Prop :=
  ∃ R : ℕ, ∀ (M N : ℕ) [NeZero M] [NeZero N], R ≤ M → R ≤ N → ∀ (k : ℕ) (x : Vertex 2 M N),
    farProb (cellBlock m) (IsBadCell m) CellAdj cellDist
      (fun e ↦ constOn (AddChar B ℂ) (ends e)) (constOn (AddChar B ℂ) ∅)
        (odds (Nat.card B) α β m) k x ≤ C * Real.exp (-(c * k))

/-- A chain of bad cells in the box is one on the torus, if no link in space is open. -/
theorem farBad_torus [NeZero M] [NeZero N'] [NeZero m] {L : ℕ} (hn : ∀ j, n j ≤ L)
    (hM : 2 * L + 1 < M) (hN : 2 * L + 1 < N') {ι : BoxPlaq n ↪ Bond 2 M (N' * m)}
    (hι : ∀ p, ι p = plaqBond M (N' * m) (cellPoint p)) {y : Fin 3 → ℤ} {N K : ℕ} (hNK : N ≤ K)
    (hy : IsDeepCell n m y (K + 1)) {O : Finset (BoxPlaq n ⊕ BoxLink n)}
    {C : Finset (BoxPlaq n)} (hC : C ⊆ closedPart O)
    (hO : ¬HasOpenColumn 2 (cellLo m y (K + 1)) (cellHi m y (K + 1)) O)
    (h : FarBad (IsBad m) CellNear boxCellDist y N O) :
    FarBad (IsBadCell m) CellAdj cellDist (cubeTorusPoint 2 M N' y) N (C.map ι) := by
  have hm := NeZero.pos m
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
  rw [show blockSide 2 m 0 = 1 from rfl, Nat.cast_one, one_mul] at hy0
  rw [show blockSide 2 m 1 = 1 from rfl, Nat.cast_one, one_mul] at hy1
  rw [show blockSide 2 m 2 = m from rfl] at hy2
  have hL0 := hn 0; have hL1 := hn 1; have hL2 := hn 2
  push_cast at hy0 hy1 hy2
  have hy2' : y 2 + (K + 1) + 1 ≤ n 2 := (le_mul_of_one_le_left (by omega) hm').trans hy2.2
  have hdist : ∀ a, boxCellDist y a ≤ N →
      cellDist (cubeTorusPoint 2 M N' y) (cubeTorusPoint 2 M N' a) = boxCellDist y a := by
    intro a ha
    have hd := boxCellDist_le_iff.1 ha
    refine cellDist_cubeTorusPoint fun j ↦ ?_
    have := hd j
    omega
  have hbad : ∀ a, Near (IsBad m) boxCellDist y N a O →
      Near (IsBadCell m) cellDist (cubeTorusPoint 2 M N' y) N (cubeTorusPoint 2 M N' a)
        (C.map ι) := fun a ⟨ha, hB⟩ ↦ by
    refine ⟨(hdist a ha).trans_le ha, fun hop ↦ ?_⟩
    have hd := boxCellDist_le_iff.1 ha
    have d0 := hd 0; have d1 := hd 1; have d2 := hd 2
    obtain ⟨-, t2⟩ := time_bounds hm (K := K) (by omega : (y 2 - a 2).natAbs ≤ K)
    push_cast at t2
    have h0 : ∀ j, 0 ≤ a j := fun j ↦ by fin_cases j <;> simp <;> omega
    obtain ⟨g1, g2, g3⟩ := good_of_isOpenCell (O := O) hn (by omega) (by omega) hι h0
      ⟨by omega, by omega, by omega⟩ hC hop
    refine hB.elim (fun h1 ↦ h1 ⟨⟨h0 0, by omega⟩, ⟨h0 1, by omega⟩, h0 2, by omega⟩) fun h1 ↦
      h1 ⟨g1, g2, g3, fun l hl hl2 hla ↦ hO (.inl ⟨l, hl, ?_, hl2⟩)⟩
    exact innerLink_of_cell hm hy (ha.trans hNK) hla
  refine h.imp_right fun ⟨z, hz, h1⟩ ↦ ⟨cubeTorusPoint 2 M N' z, (hdist z hz.le).trans hz, ?_⟩
  clear hz
  induction h1 with
  | start hx hB => rw [Set.mem_singleton_iff.1 hx] at hB ⊢; exact .start rfl (hbad _ hB)
  | step _ ha hB ih => exact .step ih (cellAdj_cubeTorusPoint ha) (hbad _ hB)

/-- The graph of the cubes in the interior of a sub-box, as a part of the torus. -/
theorem exists_embedding {T L : ℕ} (hn : ∀ j, n j ≤ L) (hM : L + 2 < M) (hT : L + 2 < T) :
    ∃ (φ : Option (BoxCube n) → Vertex 2 M T) (ι : BoxPlaq n ↪ Bond 2 M T),
      Function.Injective φ ∧ (∀ p, ι p = plaqBond M T (cellPoint p)) ∧
        ∀ (lo hi : Fin 3 → ℕ), (∀ j, hi j ≤ n j) → ∀ i ∈ interiorPlaqs n lo hi, ∀ v,
          v ∈ ends (ι i) ↔ ∃ u ∈ plaqEnds i, φ u = v := by
  have hpos : ∀ v : Option (BoxCube n), ∀ j, -1 ≤ cubePos v j ∧ cubePos v j < L + 1 := fun v j ↦ by
    rcases v with - | v
    · simp only [cubePos, Option.elim]; omega
    · have h1 := (v j).isLt
      have h2 := hn j
      simp only [cubePos, Option.elim]; omega
  refine ⟨fun v ↦ cubeTorusPoint 2 M T (cubePos v),
    ⟨fun p ↦ plaqBond M T (cellPoint p), fun p p' h ↦ ?_⟩, fun v v' h ↦ ?_, fun _ ↦ rfl,
      fun lo hi hhi i hi' v ↦ ?_⟩
  · have h1 : ∀ (p : BoxPlaq n) j, 0 ≤ (cellPoint p).1 j ∧ (cellPoint p).1 j ≤ L := fun p j ↦ by
      have h1 := (p.val.1 j).isLt
      have h2 := hn j
      simp only [cellPoint]; omega
    exact cellPoint_injective (plaqBond_inj (by omega) (by omega) (h1 p) (h1 p') h)
  · have h1 := cubeTorusPoint_inj
      (fun j ↦ by have := hpos v j; have := hpos v' j; rw [abs_lt]; omega)
      (fun j ↦ by have := hpos v j; have := hpos v' j; rw [abs_lt]; omega) h
    rcases v with - | v <;> rcases v' with - | v'
    · rfl
    · have := congrFun h1 0; simp only [cubePos, Option.elim] at this; omega
    · have := congrFun h1 0; simp only [cubePos, Option.elim] at this; omega
    · refine congrArg some (funext fun j ↦ Fin.ext ?_)
      have := congrFun h1 j; simp only [cubePos, Option.elim] at this; omega
  · obtain ⟨h1, h2, h3⟩ := mem_interiorPlaqs.1 hi'
    have hr : ∀ j, (i.val.1 j : ℕ) < n j := fun j ↦ by
      have h4 := h1 j
      have h5 := hhi j
      by_cases h : j = i.val.2
      · subst h; omega
      · rw [ite_eq_right h] at h4; omega
    obtain ⟨u, hu⟩ : ∃ u, plaqSrc i = some u := by
      refine ⟨fun j ↦ ⟨(i.val.1 j : ℕ) - (if j = i.val.2 then 1 else 0), by
        have := hr j; omega⟩, side_eq_some.1.2 fun j ↦ ?_⟩
      dsimp only
      split_ifs with h
      · subst h; omega
      · omega
    obtain ⟨w, hw⟩ : ∃ w, plaqDst i = some w :=
      ⟨fun j ↦ ⟨(i.val.1 j : ℕ), hr j⟩, cubeAt_eq_some.2 fun j ↦ rfl⟩
    have hu' : (cellPoint i).1 - unit i.val.2 = cubePos (some u) := funext (cubeAt_eq_some.1 hu)
    have hw' : (cellPoint i).1 = cubePos (some w) := funext (cubeAt_eq_some.1 hw)
    have h5 : (plaqBond M T (cellPoint i)).1 = cubeTorusPoint 2 M T (cubePos (some u)) :=
      congrArg (cubeTorusPoint 2 M T) hu'
    have h6 : (plaqBond M T (cellPoint i)).1 + step (plaqBond M T (cellPoint i)).2 =
        cubeTorusPoint 2 M T (cubePos (some w)) := by
      have h7 := cubeTorusPoint_add_unit (τ := 2) M T ((cellPoint i).1 - unit i.val.2)
        ((dirEquiv 2).symm i.val.2)
      have h8 : dirOf 2 ((dirEquiv 2).symm i.val.2) = i.val.2 := (dirEquiv 2).apply_symm_apply _
      rw [h8, sub_add_cancel] at h7
      exact h7.symm.trans (congrArg (cubeTorusPoint 2 M T) hw')
    have h9 : plaqEnds i = {plaqSrc i, plaqDst i} := rfl
    change v ∈ ends (plaqBond M T (cellPoint i)) ↔ _
    rw [mem_ends, h6, h5, h9, hu, hw]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, eq_comm]

omit [AddCommGroup B] [Finite B] in
/-- The odds of the plaquettes are those of their bonds. -/
theorem oddsProb_plaqBond {q : BoxPlaq n → ℝ} (hq : HasPottsOdds 2 m B α β q) {T : ℕ}
    (i : BoxPlaq n) : oddsProb (odds (Nat.card B) α β m) (plaqBond M T (cellPoint i)) =
      dualProb (Nat.card B) (q i) := by
  rw [← oddsProb_colourOdds (B := B) (fun i ↦ (hq i).1)]
  have h1 : odds (Nat.card B) α β m (plaqBond M T (cellPoint i)) = colourOdds B q i := by
    rw [(hq i).2.2]
    have h2 : (dirEquiv 2).symm i.val.2 = none ↔ i.val.2 = 2 := by
      rw [Equiv.symm_apply_eq]
      rfl
    change (if (dirEquiv 2).symm i.val.2 = none then _ else _) = _
    simp only [h2]
  rw [oddsProb, oddsProb, h1]

/-- More open elements make longer chains of bad cells. -/
theorem farBad_mono (hm : 0 < m) {y : Fin 3 → ℤ} {N : ℕ} {O O' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hO : O ⊆ O') (h : FarBad (IsBad m) CellNear boxCellDist y N O) :
    FarBad (IsBad m) CellNear boxCellDist y N O' :=
  h.imp_right fun ⟨z, hz, h2⟩ ↦ ⟨z, hz, h2.mono fun _ ha ↦ ⟨ha.1, ha.2.mono hm hO⟩⟩

/-- A box of cells around a deep cell has a positive extent in time and lies in the large box. -/
theorem cellLo_lt_cellHi [NeZero m] {y : Fin 3 → ℤ} {K : ℕ} (hy : IsDeepCell n m y K) :
    cellLo m y K 2 < cellHi m y K 2 ∧ ∀ j, cellHi m y K j ≤ n j := by
  have hcor := cell_corners hy
  constructor
  · have h1 := hcor 2
    have h3 : (blockSide 2 m 2 : ℤ) * (y 2 - K) < blockSide 2 m 2 * (y 2 + K + 1) :=
      mul_lt_mul_of_pos_left (by omega) (by exact_mod_cast blockSide_pos (τ := 2) (NeZero.pos m) 2)
    rw [← h1.1, ← h1.2] at h3
    exact_mod_cast h3
  · intro j
    have h1 := (hcor j).2
    have h2 := (hy j).2
    rw [← h1] at h2
    exact_mod_cast h2

open scoped Classical in
/-- **Chains of bad cells at one scale, for every outside.** See the module docstring. -/
theorem mean_farBad_le [NeZero m] (hα : 0 < α) (hβ : 0 < β) {P : BoxPlaq n ⊕ BoxLink n → ℝ}
    (hP0 : ∀ e, 0 ≤ P e) (hP1 : ∀ e, P e ≤ 1) (hq : HasPottsOdds 2 m B α β fun p ↦ P (.inl p))
    (H : CellDecay B m α β C c) {y : Fin 3 → ℤ} {N : ℕ} (hy : IsDeepCell n m y (2 * N + 1))
    (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues
      (innerCells n (cellLo m y (2 * N + 1)) (cellHi m y (2 * N + 1))) P η)
        (fun O ↦ if FarBad (IsBad m) CellNear boxCellDist y N O then 1 else 0) ≤
      2 * columnBound 2 (cellLo m y (2 * N + 1)) (cellHi m y (2 * N + 1)) P +
        C * Real.exp (-(c * N)) := by
  have hm := NeZero.pos m
  set lo := cellLo m y (2 * N + 1) with hlo
  set hi := cellHi m y (2 * N + 1) with hhi
  obtain ⟨hτ, hn'⟩ : lo 2 < hi 2 ∧ ∀ j, hi j ≤ n j := cellLo_lt_cellHi hy
  -- a large torus
  obtain ⟨R, H⟩ := H
  obtain ⟨L, hLn⟩ : ∃ L, ∀ j, n j ≤ L := ⟨univ.sup n, fun j ↦ le_sup (mem_univ j)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = R + 2 * L + 4 := ⟨_, rfl⟩
  have : NeZero M := ⟨by omega⟩
  have hMm : M ≤ M * m := Nat.le_mul_of_pos_right _ hm
  obtain ⟨φ, ι, hφ, hι, hS⟩ := exists_embedding (n := n) (M := M) (T := M * m) hLn (by omega)
    (by omega)
  set I := interiorPlaqs n lo hi with hI
  let F : Finset (Bond 2 M (M * m)) → Prop := fun O ↦
    FarBad (IsBadCell m) CellAdj cellDist (cubeTorusPoint 2 M M y) N O
  let h : Finset (BoxPlaq n) → ℝ := fun ω ↦ if F ((ω ∩ I).map ι) then 1 else 0
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω ↦ by simp only [h]; split_ifs <;> norm_num
  have hh1 : ∀ ω, h ω ≤ 1 := fun ω ↦ by simp only [h]; split_ifs <;> norm_num
  set K := innerCells n lo hi with hK
  have hu0 := SpinClusters.outerValues_nonneg K hP0 univ
  have hu1 := SpinClusters.outerValues_le_one K hP1 univ
  have hmono : Monotone fun O : Finset (BoxPlaq n ⊕ BoxLink n) ↦
      if FarBad (IsBad m) CellNear boxCellDist y N O then (1 : ℝ) else 0 := fun O O' hO ↦ by
    beta_reduce
    by_cases h1 : FarBad (IsBad m) CellNear boxCellDist y N O
    · rw [ite_eq_left h1, ite_eq_left (farBad_mono hm hO h1)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  refine (FactorClusters.mean_le_mean (SpinClusters.outerValues_nonneg K hP0 η) hu1
    (SpinClusters.outerValues_mono K (subset_univ η)) hmono).trans ?_
  -- the links
  have h1 : FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues K P univ)
      (fun O ↦ if FarBad (IsBad m) CellNear boxCellDist y N O then 1 else 0) ≤
        FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues K P univ)
          (fun O ↦ if HasOpenColumn 2 lo hi O then 1 else 0) +
        FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues K P univ)
          fun O ↦ h (closedPart O) := by
    rw [← FactorClusters.mean_add]
    refine FactorClusters.mean_mono hu0 hu1 fun O ↦ ?_
    by_cases h2 : HasOpenColumn 2 lo hi O
    · rw [ite_eq_left h2]
      have := hh0 (closedPart O)
      split_ifs <;> linarith
    · rw [ite_eq_right h2, zero_add]
      by_cases h3 : FarBad (IsBad m) CellNear boxCellDist y N O
      · have h4 : F ((closedPart O ∩ I).map ι) := farBad_torus (K := 2 * N) hLn (by omega)
          (by omega) hι (by omega) hy inter_subset_left h2 h3
        rw [ite_eq_left h3]
        exact (ite_eq_left h4).ge
      · rw [ite_eq_right h3]; exact hh0 _
  have h2 := mean_hasOpenColumn_le (B := B) hτ hn' hP0 hP1 univ
  have h3 := (abs_le.1 (abs_mean_plaqs_sub_le (B := B) hτ hn' hP0 hP1 hh0 hh1 fun ω ↦ by
    simp only [h, ← hI, inter_assoc, inter_self])).2
  -- the torus
  have hB : (0 : ℝ) < Nat.card B := Nat.cast_pos.2 Nat.card_pos
  have ho := fun e : Bond 2 M (M * m) ↦ odds_pos hB hα hβ (Nat.cast_pos (α := ℝ).2 hm) e
  set o : Bond 2 M (M * m) → ℝ := odds (Nat.card B) α β m with hodef
  have hSys := isSystem_cells 2 M M m
  have h4 : FactorClusters.mean (cubeFactor n B ∅) (SpinClusters.outerValues I
      (fun i ↦ dualProb (Nat.card B) (P (.inl i))) ∅) h =
        RandomCluster.boxMean (fun e ↦ constOn (AddChar B ℂ) (ends e)) (constOn (AddChar B ℂ) ∅) o
          (I.map ι) fun O ↦ if F O then 1 else 0 := by
    rw [boxMean_eq_outer ho, ← mean_embed_eq (G := AddChar B ℂ) hφ ι (hS lo hi hn')
      (p₀ := fun i ↦ dualProb (Nat.card B) (P (.inl i))) fun i _ ↦ by
        rw [hι]; exact oddsProb_plaqBond hq i]
    refine FactorClusters.mean_outerValues_eq_of_agree fun A hA ↦ ?_
    simp only [h, empty_sdiff, union_empty, inter_eq_left.2 hA]
  have hsub : ball (cellBlock (d := 2) m) cellDist (cubeTorusPoint 2 M M y) (2 * N) ⊆ I.map ι :=
    ball_subset_map hι (by have := hLn 2; omega) hy
  have hF := monotone_not_farBad (Adj := CellAdj) (ρ := cellDist) hSys.bad_anti
    (cubeTorusPoint 2 M M y) N
  have hFJ : ∀ J, ball (cellBlock (d := 2) m) cellDist (cubeTorusPoint 2 M M y) (2 * N) ⊆ J →
      ∀ O, (if ¬F O then (1 : ℝ) else 0) = if ¬F (O ∩ J) then 1 else 0 := fun J hJ O ↦ by
    have h5 := farBad_iff_inter (Adj := CellAdj) (ρ := cellDist) hSys.bad_iff
      (x := cubeTorusPoint 2 M M y) (show N ≤ 2 * N by omega)
    have h6 : F O ↔ F (O ∩ J) := by
      refine (h5 O).trans (Iff.trans ?_ (h5 (O ∩ J)).symm)
      rw [inter_assoc, inter_eq_right.2 hJ]
    simp only [h6]
  have h5 := freeBox_mono (K := fun e ↦ constOn (AddChar B ℂ) (ends e))
    (D := constOn (AddChar B ℂ) (∅ : Finset (Vertex 2 M (M * m)))) ho hsub hF (hFJ _ subset_rfl)
  rw [freeBox_eq (J := I.map ι) ho hF (hFJ _ hsub), freeBox, RandomCluster.boxMean,
    mean_not (RandomCluster.weight_pos ho),
    mean_not (RandomCluster.weight_pos fun e : (I.map ι : Finset _) ↦ ho e)
      fun I' : Finset (I.map ι : Finset _) ↦ F (RandomCluster.ofBox I')] at h5
  have h6 := H M M (by omega) (by omega) N (cubeTorusPoint 2 M M y)
  rw [farProb, freeBox] at h6
  rw [h4, RandomCluster.boxMean] at h3
  linarith

end CubicCells

end LGT
