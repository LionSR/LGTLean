/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianBoxDecay
import LGTLean.Net.FieldCellDecay

/-!
# The gauge theory of a finite abelian group in two fields: the influence of a boundary above the
critical coupling

The counterpart of `LGTLean/Examples/AbelianBoxDecay.lean` for the couplings where the clusters of
the dual Potts model have an infinite cluster.

* `LGT.CubicCells.CellDecay.mono`: the decay of the chains of bad cells for one coupling in space
  gives that for all larger ones, with the same constants.
* `LGT.AbelianFields.exists_confinedCellDecay`: **if chains of bad cells of the dual quantum Potts
  model decay exponentially at the coupling `a'`, there are `h₀, C, θ > 0` such that for all
  `a ≥ a'` and `0 ≤ s ≤ h₀`, all these numbers of time steps, all boxes and all elements `i` the
  probability that `i` is open changes by at most `C w(i) e^{-θ d(i)}`, if the links in the surface
  of the box are fixed instead of free.** The notation is that of
  `LGT.AbelianFields.exists_cellDecay`.

*Proof.* The influence is at most the probability of a chain of bad cells from the surface to `i`
(`LGT.CubicCells.mean_ratio_le_of_exploration`), and this decays exponentially for every outside
(`LGT.CubicCells.mean_isNearOuter_le`), since at one scale the chains are rare for `s = 0` and an
open link in space has a probability of the order of `s`.

No relation to the Hamiltonian is proved in this file.
-/

open Finset

noncomputable section

namespace LGT

namespace CubicCells

open SpaceTime BadChains HomogeneousClusters

/-- **A larger coupling in space keeps the decay of the chains of bad cells.** -/
theorem CellDecay.mono {B : Type*} [AddCommGroup B] [Finite B] {m : ℕ} [NeZero m]
    {α α' β C c : ℝ} (hα : 0 < α) (h : α ≤ α') (hβ : 0 < β) (H : CellDecay B m α β C c) :
    CellDecay B m α' β C c := by
  obtain ⟨R, H⟩ := H
  refine ⟨R, fun M N _ _ hM hN k x ↦ le_trans ?_ (H M N hM hN k x)⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hB : (0 : ℝ) < Nat.card B := Nat.cast_pos.2 Nat.card_pos
  refine farProb_anti_odds (odds_pos hB hα hβ hm) (fun e ↦ ?_) k x
  unfold odds
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right h hm.le

/-! ### The open links in a sub-box around a cell -/

variable {n : Fin 3 → ℕ} {m : ℕ}

theorem card_innerSpaceLinks_le_prod (τ : Fin 3) (lo hi : Fin 3 → ℕ) :
    #(innerSpaceLinks (n := n) τ lo hi) ≤ 3 * ∏ j, (hi j + 1 - lo j) := by
  classical
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 3)) ×ˢ Fintype.piFinset fun j ↦
    Icc (lo j) (hi j)) (fun l ↦ (l.val.2, fun j ↦ (l.val.1 j : ℕ))) (fun l hl ↦ ?_)
      fun l _ l' _ h ↦ ?_).trans ?_
  · refine mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_⟩
    exact corner_of_mem_cellsIn (mem_cellsIn_inr.2 (mem_filter.1 hl).2.1.1) j
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext (congrFun h2 j)) h1)
  · rw [card_product, Fintype.card_piFinset, card_univ, Fintype.card_fin]
    simp only [Nat.card_Icc]
    exact le_rfl

theorem card_innerColumns_le_prod (lo hi : Fin 3 → ℕ) :
    #(innerColumns (n := n) 2 lo hi) ≤ (hi 0 + 1 - lo 0) * (hi 1 + 1 - lo 1) := by
  classical
  refine (card_le_card_of_injOn (t := Icc (lo 0) (hi 0) ×ˢ Icc (lo 1) (hi 1))
    (fun y ↦ ((y 0 : ℕ), (y 1 : ℕ))) (fun y hy ↦ ?_) fun y hy y' hy' h ↦ ?_).trans ?_
  · obtain ⟨-, -, h2⟩ := mem_filter.1 hy
    exact mem_product.2 ⟨mem_Icc.2 ⟨(h2 0 (by decide)).1.le, (h2 0 (by decide)).2.le⟩,
      mem_Icc.2 ⟨(h2 1 (by decide)).1.le, (h2 1 (by decide)).2.le⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := (mem_filter.1 hy).2.1
    have h4 := (mem_filter.1 hy').2.1
    refine funext fun j ↦ Fin.ext ?_
    fin_cases j
    exacts [h1, h2, h3.trans h4.symm]
  · rw [card_product, Nat.card_Icc, Nat.card_Icc]

/-- The sides of the sub-box. -/
theorem cell_sides {y : Fin 3 → ℤ} {K : ℕ} (h : IsDeepCell n m y K) (j : Fin 3) :
    cellHi m y K j = cellLo m y K j + blockSide 2 m j * (2 * K + 1) := by
  have h1 := cell_corners h j
  zify
  rw [h1.1, h1.2]
  ring

/-- **An element deep in the box belongs to a cell deep in the box.** -/
theorem exists_deepCell (hm : 0 < m) {e : BoxPlaq n ⊕ BoxLink n} {D : ℕ}
    (h : IsDeep 2 m (cellCorner e) (D + 2)) : ∃ b, ElemCell m e b ∧ IsDeepCell n m b D := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [show blockSide 2 m 0 = 1 from rfl, one_mul] at h0
  rw [show blockSide 2 m 1 = 1 from rfl, one_mul] at h1
  rw [show blockSide 2 m 2 = m from rfl] at h2
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  -- the cell at a step not more than one before the corner
  have key : ∀ t : ℤ, ((cellCorner e 2 : ℕ) : ℤ) - 1 ≤ t → t ≤ (cellCorner e 2 : ℕ) →
      IsDeepCell n m ![((cellCorner e 0 : ℕ) : ℤ), ((cellCorner e 1 : ℕ) : ℤ), t / m] D :=
    fun t ht ht' ↦ by
      obtain ⟨u1, u2⟩ := unit_of_div hm t
      have h3 : (m : ℤ) * (D + 2) < (cellCorner e 2 : ℕ) := by exact_mod_cast h2.1
      have h4 : ((cellCorner e 2 : ℕ) : ℤ) + m * (D + 2) < n 2 := by exact_mod_cast h2.2
      have e1 : (m : ℤ) * (D + 2) = m * D + 2 * m := by ring
      rw [e1] at h3 h4
      intro j
      fin_cases j
      · simp [show blockSide 2 m 0 = 1 from rfl]; omega
      · simp [show blockSide 2 m 1 = 1 from rfl]; omega
      · simp only [Fin.reduceFinMk, show blockSide 2 m 2 = m from rfl]
        change (D : ℤ) ≤ t / m ∧ (m : ℤ) * (t / m + D + 1) ≤ n 2
        constructor
        · rw [Int.le_ediv_iff_mul_le (by omega)]
          nlinarith
        · have e2 : (m : ℤ) * (t / m + D + 1) = t / m * m + m * D + m := by ring
          rw [e2]
          omega
  rcases e with p | l
  · refine ⟨![(cellPoint p).1 0, (cellPoint p).1 1, (if (cellPoint p).2 = 2 then
      (cellPoint p).1 2 - 1 else (cellPoint p).1 2) / m], ⟨.inl rfl, .inl rfl, rfl⟩,
        key _ ?_ ?_⟩ <;>
    · have : (cellPoint p).1 2 = ((p.val.1 2 : ℕ) : ℤ) := rfl
      have e3 : cellCorner (n := n) (.inl p) 2 = p.val.1 2 := rfl
      rw [e3, this]
      split_ifs <;> omega
  · refine ⟨![(cellPoint l).1 0, (cellPoint l).1 1, (if (cellPoint l).2 = 2 then
      (cellPoint l).1 2 else (cellPoint l).1 2 - 1) / m], ⟨.inl rfl, .inl rfl, rfl⟩,
        key _ ?_ ?_⟩ <;>
    · have : (cellPoint l).1 2 = ((l.val.1 2 : ℕ) : ℤ) := rfl
      have e3 : cellCorner (n := n) (.inr l) 2 = l.val.1 2 := rfl
      rw [e3, this]
      split_ifs <;> omega

theorem IsNearOuter.mono (hm : 0 < m) {x : BoxPlaq n ⊕ BoxLink n}
    {O O' : Finset (BoxPlaq n ⊕ BoxLink n)} (hO : O ⊆ O') (h : IsNearOuter m x O) :
    IsNearOuter m x O' := by
  obtain ⟨a, b, ha, h⟩ := h
  exact ⟨a, b, ha.mono fun _ ↦ IsBad.mono hm hO, h⟩

end CubicCells

namespace AbelianFields

open CubicCells FactorClusters
open SpinClusters (outerValues)

section Bounds

variable {n : Fin 3 → ℕ} {q a b J s : ℝ} {m K : ℕ}

/-- The open links in a sub-box around a cell. -/
theorem columnBound_cell_le (hq : 1 ≤ q) (hJ : 0 < J) (hs : 0 ≤ s) (hm : 0 < m) {y : Fin 3 → ℤ}
    (hy : IsDeepCell n m y K) :
    columnBound 2 (cellLo m y K) (cellHi m y K) (cellProb n q a b J s m) ≤
      3 * (2 * K + 2) ^ 3 * s + (2 * K + 2) ^ 3 * Real.exp (-(J / (q + J) * (2 * K + 1 : ℕ))) := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hside := cell_sides hy
  have h0 := hside 0; have h1 := hside 1; have h2 := hside 2
  rw [show blockSide 2 m 0 = 1 from rfl, one_mul] at h0
  rw [show blockSide 2 m 1 = 1 from rfl, one_mul] at h1
  rw [show blockSide 2 m 2 = m from rfl] at h2
  refine add_le_add ?_ ?_
  · have h3 : ∀ l ∈ innerSpaceLinks (n := n) 2 (cellLo m y K) (cellHi m y K),
        cellProb n q a b J s m (.inr l) ≤ s / m := fun l hl ↦ by
      have h4 : l.val.2 ≠ 2 := (mem_filter.1 hl).2.2
      simp only [cellProb, h4, ite_false]
      exact div_le_div_of_nonneg_left hs hm0 (by linarith)
    refine (sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    have h5 : #(innerSpaceLinks (n := n) 2 (cellLo m y K) (cellHi m y K)) ≤
        3 * (m * (2 * K + 2) ^ 3) := by
      refine (card_innerSpaceLinks_le_prod _ _ _).trans (Nat.mul_le_mul_left 3 ?_)
      rw [Fin.prod_univ_three, h0, h1, h2]
      have e1 : cellLo m y K 0 + (2 * K + 1) + 1 - cellLo m y K 0 = 2 * K + 2 := by omega
      have e2 : cellLo m y K 1 + (2 * K + 1) + 1 - cellLo m y K 1 = 2 * K + 2 := by omega
      have e3 : cellLo m y K 2 + m * (2 * K + 1) + 1 - cellLo m y K 2 = m * (2 * K + 1) + 1 := by
        omega
      rw [e1, e2, e3]
      calc _ ≤ (2 * K + 2) * (2 * K + 2) * (m * (2 * K + 2)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
        _ = _ := by ring
    have h6 : (#(innerSpaceLinks (n := n) 2 (cellLo m y K) (cellHi m y K)) : ℝ) ≤
        3 * (m * (2 * K + 2) ^ 3) := by exact_mod_cast h5
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
    field_simp
  · have hhi : cellHi m y K 2 ≤ n 2 := by
      have h3 := (cell_corners hy 2).2
      have h4 := (hy 2).2
      rw [← h3] at h4
      exact_mod_cast h4
    refine (sum_le_card_nsmul _ _ (Real.exp (-(J / (q + J) * (2 * K + 1 : ℕ)))) fun z _ ↦
      prod_column_le hq hJ hm z h2.ge hhi).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have h5 : #(innerColumns (n := n) 2 (cellLo m y K) (cellHi m y K)) ≤ (2 * K + 2) ^ 3 := by
      refine (card_innerColumns_le_prod _ _).trans ?_
      rw [h0, h1]
      have e1 : cellLo m y K 0 + (2 * K + 1) + 1 - cellLo m y K 0 = 2 * K + 2 := by omega
      have e2 : cellLo m y K 1 + (2 * K + 1) + 1 - cellLo m y K 1 = 2 * K + 2 := by omega
      rw [e1, e2, ← pow_two]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    exact_mod_cast h5

/-- The scale: chains of `N` bad cells are rarer than the number of the paths, for small `s`. -/
theorem exists_cellScale {C c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') : ∃ N : ℕ, 1 ≤ N ∧ ∃ h₀ > 0,
    ∀ s ∈ Set.Icc 0 h₀, ((4 * (4 * N + 3) + 1) ^ 3 : ℕ) *
      (2 * (3 * (2 * (2 * N + 1 : ℕ) + 2) ^ 3 * s + (2 * (2 * N + 1 : ℕ) + 2) ^ 3 *
        Real.exp (-(c' * (2 * (2 * N + 1) + 1 : ℕ)))) + C * Real.exp (-(c * N))) ≤
          Real.exp (-1) := by
  have hE := Real.exp_pos (-1)
  -- the bound without the field
  have key : ∀ {κ : ℝ}, 0 < κ → ∀ k : ℕ, Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k *
      Real.exp (-(κ * N))) Filter.atTop (nhds 0) := fun {κ} hκ k ↦ by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hκ)
    have h2 := h1.const_mul ((κ ^ k)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun N ↦ ?_
    simp only [Function.comp, mul_pow]
    field_simp
  have h1 := (((key hc' 6).const_mul (2 * 29 ^ 3 * 8 ^ 3)).add
    ((key hc 3).const_mul (29 ^ 3 * |C|)))
  simp only [mul_zero, add_zero] at h1
  obtain ⟨N, hN, hN1⟩ := ((h1.eventually (gt_mem_nhds (half_pos hE))).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, Real.exp (-1) / 2 / (2 * 29 ^ 3 * 3 * 8 ^ 3 * N ^ 6), by positivity,
    fun s hs ↦ ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hs' := hs.2
  rw [le_div_iff₀ (by positivity)] at hs'
  have h2 : ((4 * (4 * N + 3) + 1) ^ 3 : ℕ) ≤ 29 ^ 3 * (N : ℝ) ^ 3 := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h3 : (2 * (2 * N + 1 : ℕ) + 2 : ℝ) ^ 3 ≤ 8 ^ 3 * (N : ℝ) ^ 3 := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h4 : Real.exp (-(c' * (2 * (2 * N + 1) + 1 : ℕ))) ≤ Real.exp (-(c' * N)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc'.le))
    push_cast
    linarith
  have hE1 := Real.exp_pos (-(c' * N))
  have hE2 := Real.exp_pos (-(c * N))
  calc _ ≤ 29 ^ 3 * (N : ℝ) ^ 3 * (2 * (3 * (8 ^ 3 * (N : ℝ) ^ 3) * s + 8 ^ 3 * (N : ℝ) ^ 3 *
        Real.exp (-(c' * N))) + |C| * Real.exp (-(c * N))) := by
        have h5 : 0 ≤ 2 * (3 * (8 ^ 3 * (N : ℝ) ^ 3) * s + 8 ^ 3 * (N : ℝ) ^ 3 *
            Real.exp (-(c' * N))) + |C| * Real.exp (-(c * N)) := by
          have := hs.1
          positivity
        refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right h2 h5)
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
          (mul_le_mul_of_nonneg_right (le_abs_self C) hE2.le)
        · exact mul_le_mul_of_nonneg_right (by linarith) hs.1
        · exact mul_le_mul h3 h4 (Real.exp_nonneg _) (by positivity)
    _ = s * (2 * 29 ^ 3 * 3 * 8 ^ 3 * N ^ 6) + (2 * 29 ^ 3 * 8 ^ 3 * ((N : ℝ) ^ 6 *
        Real.exp (-(c' * N))) + 29 ^ 3 * |C| * ((N : ℝ) ^ 3 * Real.exp (-(c * N)))) := by ring
    _ ≤ Real.exp (-1) := by linarith

end Bounds

/-! ### The influence -/

section Influence

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B] {a b J s : ℝ} {m : ℕ}

open scoped Classical in
/-- **The influence of the surface is at most the weight of the element, times the probability of a
chain of bad cells** from the surface to it, if it is not in the surface itself. -/
theorem fixed_sub_free_le (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hs : 0 ≤ s) (hm : 0 < m)
    (i : BoxPlaq n ⊕ BoxLink n) :
    FactorClusters.openProb (groupFactor n B) (fixedProb n (Nat.card B) a b J s m) i -
      FactorClusters.openProb (groupFactor n B) (cellProb n (Nat.card B) a b J s m) i ≤
        AbelianFields.weight n (Nat.card B) a b J s m i ∧ (¬IsBoundaryCell i →
    FactorClusters.openProb (groupFactor n B) (fixedProb n (Nat.card B) a b J s m) i -
      FactorClusters.openProb (groupFactor n B) (cellProb n (Nat.card B) a b J s m) i ≤
        AbelianFields.weight n (Nat.card B) a b J s m i *
          FactorClusters.mean (groupFactor n B) (fixedProb n (Nat.card B) a b J s m)
            fun O ↦ if IsNearOuter m i O then 1 else 0) := by
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  have hq0 : (0 : ℝ) < Nat.card B := by linarith
  have hP := cellProb_mem (n := n) hq ha hb hJ hs hm
  set p := cellProb n (Nat.card B) a b J s m with hp
  set p' := fixedProb n (Nat.card B) a b J s m with hp'
  have hF : ∀ e, p e ≤ p' e := fun e ↦ by
    rw [hp']; unfold fixedProb; split_ifs; exacts [(hP e).2.le, le_rfl]
  have hF1 : ∀ e, p' e ≤ 1 := fun e ↦ by
    rw [hp']; unfold fixedProb; split_ifs; exacts [le_rfl, (hP e).2.le]
  have hFe : ∀ e, ¬IsBoundaryCell e → p' e = p e := fun e he ↦ ite_eq_right he
  have h0' := fun e ↦ (hP e).1.trans (hF e)
  by_cases hbd : IsBoundaryCell i
  · refine ⟨?_, fun h ↦ (h hbd).elim⟩
    rw [AbelianFields.weight, ite_eq_left hbd]
    have h1 : FactorClusters.openProb (groupFactor n B) p' i ≤ 1 :=
      (FactorClusters.mean_mono (G := fun _ ↦ 1) h0' hF1 fun O ↦ by split_ifs <;> norm_num).trans
        (FactorClusters.mean_const h0' hF1 1).le
    have h2 : 0 ≤ FactorClusters.openProb (groupFactor n B) p i :=
      mean_nonneg _ (fun e ↦ (hP e).1) (fun e ↦ (hP e).2.le) fun O ↦ by split_ifs <;> norm_num
    linarith
  have hW0 : 0 ≤ (Nat.card B : ℝ) ^ 2 * (p i * (1 - p i)) :=
    mul_nonneg (by positivity) (mul_nonneg (hP i).1 (sub_nonneg.2 (hP i).2.le))
  have hu : ∀ (p : BoxPlaq n ⊕ BoxLink n → ℝ), (∀ e, 0 ≤ p e) → (∀ e, p e ≤ 1) →
      ∀ e, 0 ≤ Function.update p i 0 e ∧ Function.update p i 0 e ≤ 1 := fun p h h' e ↦ by
    rw [Function.update_apply]
    split_ifs
    exacts [⟨le_rfl, zero_le_one⟩, ⟨h e, h' e⟩]
  have hu1 := hu _ (fun e ↦ (hP e).1) fun e ↦ (hP e).2.le
  have hu2 := hu _ h0' hF1
  have hle : ∀ e, Function.update p i 0 e ≤ Function.update p' i 0 e := fun e ↦ by
    rw [Function.update_apply, Function.update_apply]
    split_ifs
    exacts [le_rfl, hF e]
  -- the quotient sees the surface through a chain of bad cells
  have h1 := openProb_sub_le_ratio (f := groupFactor n B) (p := p) (p' := p')
    (fun e ↦ (hP e).1) hF1 hF (hFe i hbd).symm (inv_pos.2 hq0) (inv_card_le_ratio i)
  rw [inv_inv] at h1
  have h2 := mean_ratio_le_of_exploration (B := B) hm (fun e ↦ (hu1 e).1) (fun e ↦ (hu2 e).2) hle
    (fun e he ↦ by
      rw [Function.update_apply, Function.update_apply]
      split_ifs with h
      · rfl
      · refine hFe e ?_
        rcases e with p | l
        exacts [id, he l rfl]) i
  have hle2 : ∀ e, Function.update p' i 0 e ≤ p' e := fun e ↦ by
    rw [Function.update_apply]
    split_ifs with h
    exacts [h0' e, le_rfl]
  have h3 := FactorClusters.mean_le_mean (f := groupFactor n B) (fun e ↦ (hu2 e).1) hF1 hle2
    (F := fun O ↦ if IsNearOuter m i O then (1 : ℝ) else 0) fun O O' hO ↦ by
      beta_reduce
      by_cases h : IsNearOuter m i O
      · rw [ite_eq_left h, ite_eq_left (h.mono hm hO)]
      · rw [ite_eq_right h]; split_ifs <;> norm_num
  have h4 : FactorClusters.mean (groupFactor n B) p' (fun O ↦ if IsNearOuter m i O then 1 else 0) ≤
      1 := (FactorClusters.mean_mono (G := fun _ ↦ 1) h0' hF1 fun O ↦ by
        split_ifs <;> norm_num).trans (FactorClusters.mean_const h0' hF1 1).le
  have hw : AbelianFields.weight n (Nat.card B) a b J s m i =
      (Nat.card B : ℝ) ^ 2 * (p i * (1 - p i)) := ite_eq_right hbd
  have h5 : FactorClusters.openProb (groupFactor n B) p' i -
      FactorClusters.openProb (groupFactor n B) p i ≤
        AbelianFields.weight n (Nat.card B) a b J s m i * FactorClusters.mean (groupFactor n B) p'
          fun O ↦ if IsNearOuter m i O then 1 else 0 := by
    rw [hw]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hW0)
  exact ⟨h5.trans (mul_le_of_le_one_right (hw ▸ hW0) h4), fun _ ↦ h5⟩

omit [AddCommGroup B] [Finite B] in
/-- The probabilities with a fixed surface lie between 0 and 1. -/
theorem fixedProb_mem (hq : (1 : ℝ) ≤ Nat.card B) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hs : 0 ≤ s) (hm : 0 < m) (e : BoxPlaq n ⊕ BoxLink n) :
    0 ≤ fixedProb n (Nat.card B) a b J s m e ∧ fixedProb n (Nat.card B) a b J s m e ≤ 1 := by
  have hP := cellProb_mem (n := n) hq ha hb hJ hs hm e
  unfold fixedProb
  split_ifs
  exacts [⟨zero_le_one, le_rfl⟩, ⟨hP.1, hP.2.le⟩]

open scoped Classical in
/-- Chains of bad cells at one scale around a deep cell, for every outside and with a fixed
surface. -/
theorem mean_farBad_fixed_le [NeZero m] (hq : (1 : ℝ) ≤ Nat.card B) (ha : 0 < a) (hb : 0 < b)
    (hJ : 0 < J) (hs : 0 ≤ s) {C c : ℝ} (hdec : CellDecay B m a b C c) {N : ℕ} {y : Fin 3 → ℤ}
    (hy : IsDeepCell n m y (2 * N + 1)) (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    FactorClusters.mean (groupFactor n B) (outerValues (innerCells n (cellLo m y (2 * N + 1))
      (cellHi m y (2 * N + 1))) (fixedProb n (Nat.card B) a b J s m) η) (fun O ↦
        if BadChains.FarBad (IsBad m) CellNear boxCellDist y N O then 1 else 0) ≤
      2 * (3 * (2 * (2 * N + 1 : ℕ) + 2) ^ 3 * s + (2 * (2 * N + 1 : ℕ) + 2) ^ 3 *
        Real.exp (-(J / (Nat.card B + J) * (2 * (2 * N + 1) + 1 : ℕ)))) +
          C * Real.exp (-(c * N)) := by
  have hm := NeZero.pos m
  have hF := fixedProb_mem (n := n) (B := B) hq ha hb hJ hs hm
  have hodds : HasPottsOdds 2 m B a b fun p ↦ fixedProb n (Nat.card B) a b J s m (.inl p) := by
    have h3 : (fun p : BoxPlaq n ↦ fixedProb n (Nat.card B) a b J s m (.inl p)) =
        fun p ↦ cellProb n (Nat.card B) a b J s m (.inl p) := funext fun p ↦ ite_eq_right id
    rw [h3]
    exact hasPottsOdds ha hb hJ hs hm
  have h3 := mean_farBad_le (B := B) ha hb (fun e ↦ (hF e).1) (fun e ↦ (hF e).2) (α := a)
    (β := b) (C := C) (c := c) hodds hdec hy η
  have h4 := columnBound_cell_le (a := a) (b := b) hq hJ hs hm hy
  rw [columnBound_congr (p := fixedProb n (Nat.card B) a b J s m)
    (p' := cellProb n (Nat.card B) a b J s m) fun l hl ↦ ite_eq_right fun ⟨j, hj, hl'⟩ ↦ by
      have h5 := hl.2 j hj
      have h6 : cellHi m y (2 * N + 1) j ≤ n j := by
        have h7 := (hy j).2
        rw [← (cell_corners hy j).2] at h7
        exact_mod_cast h7
      omega] at h3
  linarith

/-- A length `d > L + D` is at least `k + 1` and at most `k + 2` steps of the length `L` more than
`D`, for one `k`. -/
theorem exists_steps {L D d : ℝ} (hL : 0 < L) (h : L + D < d) :
    ∃ k : ℕ, L * (k + 1) + D < d ∧ d ≤ L * (k + 2) + D := by
  have h4 : 1 < (d - D) / L := by rw [lt_div_iff₀ hL]; linarith
  obtain ⟨k, hk⟩ : ∃ k, ⌈(d - D) / L⌉₊ = k + 2 := by
    have h5 := Nat.lt_ceil.2 (show ((1 : ℕ) : ℝ) < (d - D) / L by exact_mod_cast h4)
    exact ⟨_, (Nat.sub_add_cancel h5).symm⟩
  refine ⟨k, ?_, ?_⟩
  · have h5 : ((k + 1 : ℕ) : ℝ) < (d - D) / L := Nat.lt_ceil.1 (by omega)
    rw [lt_div_iff₀ hL] at h5
    push_cast at h5
    linarith
  · have h5 := Nat.le_ceil ((d - D) / L)
    rw [hk, div_le_iff₀ hL] at h5
    push_cast at h5
    linarith

/-- **The influence of the surface of a box on an element decays exponentially with the distance**,
if chains of bad cells of the dual clusters decay: for all couplings `a ≥ a'` and all
`0 ≤ s ≤ h₀`, with the same constants, for all numbers `m` of time steps with this decay. -/
theorem exists_confinedCellDecay {a' C c : ℝ} (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hc : 0 < c) : ∃ h₀ C' θ : ℝ, 0 < h₀ ∧ 0 ≤ C' ∧ 0 < θ ∧ ∀ (m : ℕ) [NeZero m],
      CellDecay B m a' b C c → ∀ a, a' ≤ a → ∀ s ∈ Set.Icc 0 h₀,
        ∀ (n : Fin 3 → ℕ) (i : BoxPlaq n ⊕ BoxLink n),
        FactorClusters.openProb (groupFactor n B) (fixedProb n (Nat.card B) a b J s m) i -
          FactorClusters.openProb (groupFactor n B) (cellProb n (Nat.card B) a b J s m) i ≤
        C' * AbelianFields.weight n (Nat.card B) a b J s m i *
          Real.exp (-(θ * depth 2 m (cellCorner i))) := by
  classical
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  have hq0 : (0 : ℝ) < Nat.card B := by linarith
  obtain ⟨N, hN, h₀, hh₀, hscale⟩ := exists_cellScale (C := C) hc
    (show 0 < J / (Nat.card B + J) by positivity)
  -- the bound `v` at one scale is at least zero, if there is a decay at all
  set L : ℕ := 2 * (4 * N + 3) with hL
  set A : ℕ := (2 * (4 * N + 5) + 1) ^ 3 with hA
  have hLr : (0 : ℝ) < L := by rw [hL]; positivity
  have hAr : (1 : ℝ) ≤ A := by
    rw [hA]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  refine ⟨h₀, A * Real.exp ((2 * L + 2 * N + 5) / L), 1 / L, hh₀, by positivity, by positivity,
    fun m _ hdec a ha s hs n i ↦ ?_⟩
  have hm := NeZero.pos m
  have ha0 := ha'.trans_le ha
  have hP := cellProb_mem (n := n) hq ha0 hb hJ hs.1 hm
  obtain ⟨h1, h2⟩ := fixed_sub_free_le (n := n) (B := B) ha0 hb hJ hs.1 hm i
  set w := AbelianFields.weight n (Nat.card B) a b J s m i with hw
  have hw0 : 0 ≤ w := by
    rw [hw]
    unfold AbelianFields.weight
    split_ifs
    exacts [zero_le_one, mul_nonneg (by positivity)
      (mul_nonneg (hP i).1 (sub_nonneg.2 (hP i).2.le))]
  set d := depth 2 m (cellCorner i) with hd
  have hd0 : 0 ≤ d := depth_nonneg _
  have hexp : ∀ t : ℝ, Real.exp ((2 * L + 2 * N + 5) / L) * Real.exp (-(1 / L * t)) =
      Real.exp ((2 * L + 2 * N + 5 - t) / L) := fun t ↦ by
    rw [← Real.exp_add]; congr 1; ring
  by_cases hsmall : d ≤ L + 2 * N + 5
  · -- near the surface
    refine h1.trans ?_
    have h3 : (1 : ℝ) ≤ A * Real.exp ((2 * L + 2 * N + 5) / L) * Real.exp (-(1 / L * d)) := by
      rw [mul_assoc, hexp]
      refine one_le_mul_of_one_le_of_one_le hAr (Real.one_le_exp (div_nonneg ?_ hLr.le))
      linarith
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * (A * Real.exp ((2 * L + 2 * N + 5) / L) * Real.exp (-(1 / L * d))) :=
        mul_le_mul_of_nonneg_left h3 hw0
      _ = _ := by ring
  push Not at hsmall
  -- the number of the separated cells
  obtain ⟨k, hk1, hk2⟩ := exists_steps (D := 2 * N + 5) hLr (by linarith)
  have hdeep : IsDeep 2 m (cellCorner i) (L * (k + 1) + 2 * N + 3 + 2) :=
    (lt_depth_iff hm).1 (by push_cast; linarith)
  have hbd : ¬IsBoundaryCell i := fun hb' ↦ by
    rcases i with p | l
    · exact hb'
    · obtain ⟨j, -, h⟩ := hb'
      have h3 := hdeep j
      have h4 : (cellCorner (n := n) (.inr l) j : ℕ) = l.val.1 j := rfl
      rw [h4] at h3
      omega
  obtain ⟨y, hiy, hy⟩ := exists_deepCell hm hdeep
  -- one scale
  set v : ℝ := 2 * (3 * (2 * (2 * N + 1 : ℕ) + 2) ^ 3 * s + (2 * (2 * N + 1 : ℕ) + 2) ^ 3 *
    Real.exp (-(J / (Nat.card B + J) * (2 * (2 * N + 1) + 1 : ℕ)))) + C * Real.exp (-(c * N))
    with hv
  have hF := fixedProb_mem (n := n) (B := B) hq ha0 hb hJ hs.1 hm
  have hone : ∀ y, IsDeepCell n m y (2 * N + 1) → ∀ η,
      FactorClusters.mean (groupFactor n B) (outerValues (innerCells n (cellLo m y (2 * N + 1))
        (cellHi m y (2 * N + 1))) (fixedProb n (Nat.card B) a b J s m) η) (fun O ↦
          if BadChains.FarBad (IsBad m) CellNear boxCellDist y N O then 1 else 0) ≤ v :=
    fun y hy η ↦ mean_farBad_fixed_le hq ha0 hb hJ hs.1 (hdec.mono ha' ha hb) hy η
  have hv0 : 0 ≤ v := by
    have h3 := hone y (hy.of_dist (k := 0) (boxCellDist_self y).le (by omega)) ∅
    refine le_trans (mean_nonneg _ (SpinClusters.outerValues_nonneg _ (fun e ↦ (hF e).1) _)
      (SpinClusters.outerValues_le_one _ (fun e ↦ (hF e).2) _) fun O ↦ ?_) h3
    split_ifs <;> norm_num
  have h3 := mean_isNearOuter_le (B := B) hm (fun e ↦ (hF e).1) (fun e ↦ (hF e).2) hv0 hone hiy hy
  set Δ : ℕ := (4 * (4 * N + 3) + 1) ^ 3 with hΔ
  have hΔ1 : (1 : ℝ) ≤ Δ := by rw [hΔ]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h4 : ((A * Δ ^ k : ℕ) : ℝ) * v ^ (k + 1) ≤ A * Real.exp (-1) ^ (k + 1) := by
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (Δ : ℝ) ^ k * v ^ (k + 1) ≤ (Δ : ℝ) ^ (k + 1) * v ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΔ1 (Nat.le_succ k)) (pow_nonneg hv0 _)
      _ = (Δ * v) ^ (k + 1) := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) hv0) (hscale s hs) _
  have h5 : Real.exp (-1) ^ (k + 1) ≤ Real.exp ((2 * L + 2 * N + 5 - d) / L) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ hLr]
    push_cast
    nlinarith
  refine (h2 hbd).trans ?_
  calc _ ≤ w * (A * Real.exp ((2 * L + 2 * N + 5 - d) / L)) :=
        mul_le_mul_of_nonneg_left (h3.trans (h4.trans (mul_le_mul_of_nonneg_left h5
          (by positivity)))) hw0
    _ = _ := by rw [← hexp]; ring

end Influence

end AbelianFields

end LGT
