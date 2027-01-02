/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FieldCellTorus
import LGTLean.Net.SeparatedBadCells
import LGTLean.Net.ShellScales

/-!
# Long chains of bad cells, for all outsides

* `LGT.CubicCells.mean_isNearOuter_le`: let `v` bound the probability of a chain of `N` bad cells
  from any cell, for every outside of the sub-box with `2 N + 1` cells to each side. **Then a chain
  of bad cells from the surface of the box to an element with `2 R (s + 1) + 2 N + 3` cells to each
  side has at most the probability `(2 R + 5)³ ((4 R + 1)³ v) ^ (s + 1)`**, `R = 4 N + 3`.

*Proof.* The chain contains `s + 1` cells in a path of bounded steps, with disjoint sub-boxes, and a
chain of `N` bad cells begins in each of them. The sub-boxes are revealed one after another; the
bound for one does not depend on what the others show.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open BadChains FactorClusters SpaceTime
open SpinClusters (outerValues)

variable {n : Fin 3 → ℕ} {m : ℕ} {O : Finset (BoxPlaq n ⊕ BoxLink n)}

theorem boxCellDist_self (a : Fin 3 → ℤ) : boxCellDist a a = 0 :=
  Nat.le_zero.1 (boxCellDist_le_iff.2 fun j ↦ by simp)

theorem boxCellDist_comm (a b : Fin 3 → ℤ) : boxCellDist a b = boxCellDist b a := by
  simp only [boxCellDist, fun j ↦ show (a j - b j).natAbs = (b j - a j).natAbs by omega]

theorem boxCellDist_triangle (a b c : Fin 3 → ℤ) :
    boxCellDist a c ≤ boxCellDist a b + boxCellDist b c := boxCellDist_le_iff.2 fun j ↦ by
  have h1 := boxCellDist_le_iff.1 (le_refl (boxCellDist a b)) j
  have h2 := boxCellDist_le_iff.1 (le_refl (boxCellDist b c)) j
  omega

theorem CellNear.dist_le {a b : Fin 3 → ℤ} (h : CellNear a b) : boxCellDist a b ≤ 1 :=
  boxCellDist_le_iff.2 fun j ↦ by have := abs_le.1 (h.1 j); omega

theorem IsDeepCell.of_dist {b a : Fin 3 → ℤ} {K k D : ℕ} (h : IsDeepCell n m b D)
    (ha : boxCellDist b a ≤ k) (hD : K + k ≤ D) : IsDeepCell n m a K := fun j ↦ by
  have h1 := h j
  have h2 := boxCellDist_le_iff.1 ha j
  refine ⟨by omega, le_trans (mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)) h1.2⟩

/-- The cells outside of the box are far away. -/
theorem le_dist_of_outer (hm : 0 < m) {b y : Fin 3 → ℤ} {D : ℕ} (h : IsDeepCell n m b D)
    (hy : y ∈ outerCell n m) : D ≤ boxCellDist b y := by
  by_contra! hlt
  have hd := boxCellDist_le_iff.1 (le_refl (boxCellDist b y))
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [show blockSide 2 m 0 = 1 from rfl, Nat.cast_one, one_mul] at h0
  rw [show blockSide 2 m 1 = 1 from rfl, Nat.cast_one, one_mul] at h1
  rw [show blockSide 2 m 2 = m from rfl] at h2
  refine hy ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, lt_of_lt_of_le ?_ h2.2⟩
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (by omega) (by exact_mod_cast hm)

/-- **A chain of bad cells depends on the sub-box only.** -/
theorem farBad_iff_innerCells (hm : 0 < m) {y : Fin 3 → ℤ} {N K : ℕ} (hNK : N ≤ K)
    (hy : IsDeepCell n m y (K + 1)) (O : Finset (BoxPlaq n ⊕ BoxLink n)) :
    FarBad (IsBad m) CellNear boxCellDist y N O ↔ FarBad (IsBad m) CellNear boxCellDist y N
      (O ∩ innerCells n (cellLo m y (K + 1)) (cellHi m y (K + 1))) := by
  have key : ∀ O A : Finset (BoxPlaq n ⊕ BoxLink n),
      (∀ e ∈ O, e ∈ innerCells n (cellLo m y (K + 1)) (cellHi m y (K + 1)) → e ∈ A) →
      FarBad (IsBad m) CellNear boxCellDist y N O → FarBad (IsBad m) CellNear boxCellDist y N A :=
    fun O A hOA h ↦ h.imp_right fun ⟨z, hz, h1⟩ ↦ ⟨z, hz, h1.mono fun a ha ↦ ⟨ha.1,
      ha.2.congr hm fun e he hea ↦ hOA e he (by
        rcases e with p | l
        exacts [mem_innerCells_inl.2 (innerPlaq_of_cell hm hy (ha.1.trans hNK) hea),
          mem_innerCells_inr.2 (innerLink_of_cell hm hy (ha.1.trans hNK) hea)])⟩⟩
  exact ⟨key _ _ fun e he h ↦ mem_inter.2 ⟨he, h⟩, key _ _ fun e he _ ↦ (mem_inter.1 he).1⟩

/-- Sub-boxes around distant cells are disjoint. -/
theorem disjoint_innerCells (hm : 0 < m) {y z : Fin 3 → ℤ} {K : ℕ} (hy : IsDeepCell n m y K)
    (hz : IsDeepCell n m z K) (h : 2 * K + 1 ≤ boxCellDist y z) :
    Disjoint (innerCells n (cellLo m y K) (cellHi m y K))
      (innerCells n (cellLo m z K) (cellHi m z K)) := by
  rw [disjoint_left]
  intro e he he'
  have hcor : ∀ y : Fin 3 → ℤ, e ∈ innerCells n (cellLo m y K) (cellHi m y K) → ∀ j,
      cellLo m y K j ≤ (cellCorner e j : ℕ) ∧ (cellCorner e j : ℕ) < cellHi m y K j :=
    fun y he j ↦ by
    rcases e with p | l
    · obtain ⟨h1, h2, h3⟩ := mem_innerCells_inl.1 he
      have h4 := h1 j
      by_cases hj : j = p.val.2
      · subst hj; exact ⟨h2.le, h3⟩
      · rw [ite_eq_right hj] at h4
        exact ⟨h4.1, h4.2⟩
    · obtain ⟨h1, h2⟩ := mem_innerCells_inr.1 he
      have h4 := h1 j
      by_cases hj : j = l.val.2
      · rw [ite_eq_left hj] at h4
        exact ⟨h4.1, h4.2⟩
      · exact ⟨(h2 j hj).1.le, (h2 j hj).2⟩
  have h2 : boxCellDist y z ≤ 2 * K := boxCellDist_le_iff.2 fun j ↦ by
    have h3 := hcor y he j
    have h4 := hcor z he' j
    have h5 := cell_corners hy j
    have h6 := cell_corners hz j
    have hb : (0 : ℤ) < blockSide 2 m j := by exact_mod_cast blockSide_pos hm j
    have h7 : (blockSide 2 m j : ℤ) * (y j - K) < blockSide 2 m j * (z j + K + 1) := by
      rw [← h5.1, ← h6.2]; exact_mod_cast h3.1.trans_lt h4.2
    have h8 : (blockSide 2 m j : ℤ) * (z j - K) < blockSide 2 m j * (y j + K + 1) := by
      rw [← h6.1, ← h5.2]; exact_mod_cast h4.1.trans_lt h3.2
    have := lt_of_mul_lt_mul_left h7 hb.le
    have := lt_of_mul_lt_mul_left h8 hb.le
    omega
  omega

/-- The cells of an element are near to each other. -/
theorem elemCell_dist_le {x : BoxPlaq n ⊕ BoxLink n} {a b : Fin 3 → ℤ} (ha : ElemCell m x a)
    (hb : ElemCell m x b) : boxCellDist a b ≤ 1 := by
  refine boxCellDist_le_iff.2 fun j ↦ ?_
  rcases x with p | l <;> obtain ⟨a0, a1, a2⟩ := ha <;> obtain ⟨b0, b1, b2⟩ := hb <;>
    rw [← b2] at a2 <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      omega

/-! ### Finitely many cells -/

/-- The cells near `b`. -/
def cellBall (b : Fin 3 → ℤ) (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun j ↦ Icc (b j - k) (b j + k)

theorem mem_cellBall {b a : Fin 3 → ℤ} {k : ℕ} : a ∈ cellBall b k ↔ boxCellDist b a ≤ k := by
  rw [cellBall, Fintype.mem_piFinset, boxCellDist_le_iff]
  refine forall_congr' fun j ↦ ?_
  rw [mem_Icc]
  omega

theorem card_cellBall (b : Fin 3 → ℤ) (k : ℕ) : (cellBall b k).card = (2 * k + 1) ^ 3 := by
  rw [cellBall, Fintype.card_piFinset]
  simp only [Int.card_Icc]
  have h : ∀ j, (b j + k + 1 - (b j - k)).toNat = 2 * k + 1 := fun j ↦ by omega
  simp [h]

variable {B : Type*} [AddCommGroup B] [Finite B] {P : BoxPlaq n ⊕ BoxLink n → ℝ}

/-- A chain of bad cells near `a` lies in every set that contains the cells near `a`. -/
theorem exists_badReach_subtype {Y : Finset (Fin 3 → ℤ)} [Fintype {a // a ∈ Y}]
    {a z : Fin 3 → ℤ} {k : ℕ} (hY : ∀ z, boxCellDist a z ≤ k → z ∈ Y)
    (h : BadReach (Near (IsBad m) boxCellDist a k) CellNear O {a} z) :
    ∃ (ha : a ∈ Y) (hz : z ∈ Y), BadReach
      (fun (z : {a // a ∈ Y}) O ↦ z ∈ (univ : Finset {a // a ∈ Y}) ∧ IsBad m z.val O)
      (fun a a' ↦ CellNear a.val a'.val) O {⟨a, ha⟩} ⟨z, hz⟩ := by
  have ha : a ∈ Y := hY a (by rw [boxCellDist_self]; exact Nat.zero_le _)
  induction h with
  | @start z hz hB =>
    obtain rfl := Set.mem_singleton_iff.1 hz
    exact ⟨ha, ha, .start rfl ⟨mem_univ _, hB.2⟩⟩
  | step _ hadj hB ih =>
    obtain ⟨_, h8, h9⟩ := ih
    exact ⟨ha, hY _ hB.1, .step h9 hadj ⟨mem_univ _, hB.2⟩⟩

/-- **The union bound** for an event that implies one of the events `F p`, `p ∈ Q`. -/
theorem mean_ite_le_sum (hP0 : ∀ e, 0 ≤ P e) (hP1 : ∀ e, P e ≤ 1) {X : Type*} (Q : Finset X)
    {A : Finset (BoxPlaq n ⊕ BoxLink n) → Prop} {F : X → Finset (BoxPlaq n ⊕ BoxLink n) → Prop}
    [DecidablePred A] [∀ p, DecidablePred (F p)] (h : ∀ O, A O → ∃ p ∈ Q, F p O) :
    mean (groupFactor n B) P (fun O ↦ if A O then 1 else 0) ≤
      ∑ p ∈ Q, mean (groupFactor n B) P fun O ↦ if F p O then 1 else 0 := by
  rw [← FactorClusters.mean_sum]
  refine mean_mono hP0 hP1 fun O ↦ ?_
  have h0 : ∀ p ∈ Q, (0 : ℝ) ≤ if F p O then 1 else 0 := fun p _ ↦ by split_ifs <;> norm_num
  by_cases hA : A O
  · obtain ⟨p, hp, h1⟩ := h O hA
    rw [ite_eq_left hA]
    exact (ite_eq_left h1).ge.trans (single_le_sum h0 hp)
  · rw [ite_eq_right hA]
    exact sum_nonneg h0

open scoped Classical in
/-- **Long chains of bad cells from the surface.** See the module docstring. -/
theorem mean_isNearOuter_le (hm : 0 < m) (hP0 : ∀ e, 0 ≤ P e) (hP1 : ∀ e, P e ≤ 1) {N s : ℕ}
    {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ y, IsDeepCell n m y (2 * N + 1) → ∀ η,
      mean (groupFactor n B) (outerValues (innerCells n (cellLo m y (2 * N + 1))
        (cellHi m y (2 * N + 1))) P η) (fun O ↦
          if FarBad (IsBad m) CellNear boxCellDist y N O then 1 else 0) ≤ v)
    {x : BoxPlaq n ⊕ BoxLink n} {b : Fin 3 → ℤ} (hb : ElemCell m x b)
    (hx : IsDeepCell n m b (2 * (4 * N + 3) * (s + 1) + 2 * N + 3)) :
    mean (groupFactor n B) P (fun O ↦ if IsNearOuter m x O then 1 else 0) ≤
      ((2 * (4 * N + 5) + 1) ^ 3 * ((4 * (4 * N + 3) + 1) ^ 3) ^ s : ℕ) * v ^ (s + 1) := by
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * N + 3 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * R * (s + 1) := ⟨_, rfl⟩
  rw [← hR, ← hk] at hx
  let X := {a // a ∈ cellBall b (k + 2)}
  let _ : Fintype X := FinsetCoe.fintype (cellBall b (k + 2))
  let ρ : X → X → ℕ := fun a a' ↦ boxCellDist a.val a'.val
  let Bad : X → Finset (BoxPlaq n ⊕ BoxLink n) → Prop := fun a ↦ IsBad m a.val
  let Adj : X → X → Prop := fun a a' ↦ CellNear a.val a'.val
  let W : Finset X := univ.filter fun a ↦ boxCellDist b a.val ≤ R + 2
  have hdeep : ∀ a : X, IsDeepCell n m a.val (2 * N + 1) := fun a ↦
    hx.of_dist (mem_cellBall.1 a.property) (by omega)
  have hballcard : ∀ (c : Fin 3 → ℤ) (r : ℕ), (univ.filter fun a : X ↦ boxCellDist c a.val ≤ r).card
      ≤ (2 * r + 1) ^ 3 := fun c r ↦ by
    rw [← card_cellBall c r]
    exact card_le_card_of_injOn (fun a ↦ a.val) (fun a ha ↦ mem_cellBall.2 (mem_filter.1 ha).2)
      fun a _ a' _ h ↦ Subtype.ext h
  -- chains in the finite set of cells
  have hfar : ∀ (a : X) O, FarBad Bad Adj ρ a N O →
      FarBad (IsBad m) CellNear boxCellDist a.val N O := fun a O h ↦
    h.imp_right fun ⟨z, hz, h1⟩ ↦ ⟨z.val, hz, by
      clear hz
      induction h1 with
      | start hx hB => rw [Set.mem_singleton_iff.1 hx] at hB ⊢; exact .start rfl hB
      | step _ ha hB ih => exact .step ih ha hB⟩
  have hpath : ∀ O, IsNearOuter m x O → ∃ p ∈ paths ρ univ W (2 * R) s,
      (∀ i j, i ≠ j → R ≤ ρ (p i) (p j)) ∧
        ∀ i, FarBad (IsBad m) CellNear boxCellDist (p i).val N O := fun O ⟨a, b', ha, hb', hab⟩ ↦ by
    have h1 : boxCellDist b a ≤ 2 := by
      have h2 := elemCell_dist_le hb hb'
      have h3 := boxCellDist_triangle b b' a
      rcases hab with rfl | hab
      · omega
      · have := hab.symm.dist_le
        omega
    obtain ⟨y, hy, hch⟩ := ha.exists_mem
    have h2 := (hch.symm fun _ _ h ↦ h.symm)
    have h3 := le_dist_of_outer hm hx hy
    have h4 := boxCellDist_triangle b a y
    have h5 := farBad_of_chain boxCellDist_self boxCellDist_triangle (fun _ _ h ↦ h.dist_le) h2
      (show k ≤ boxCellDist a y by omega)
    have hk0 : k ≠ 0 := by
      rw [hk]
      exact Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero s)
    obtain ⟨z, hz, h6⟩ := h5.resolve_left hk0
    obtain ⟨haX, hzX, h8⟩ : ∃ (haX : a ∈ cellBall b (k + 2)) (hzX : z ∈ cellBall b (k + 2)),
        BadReach (fun z O ↦ z ∈ (univ : Finset X) ∧ Bad z O) Adj O {⟨a, haX⟩} ⟨z, hzX⟩ :=
      exists_badReach_subtype (fun z hz ↦
        mem_cellBall.2 (by have := boxCellDist_triangle b a z; omega)) h6
    obtain ⟨p, hp, h9, h10⟩ := exists_farBad_path (N := N) (R := R) (s := s) (ρ := ρ) (Bad := Bad)
      (Z := univ) (W := W) (fun a ↦ boxCellDist_self _) (fun a b ↦ boxCellDist_comm _ _)
      (fun a b c ↦ boxCellDist_triangle _ _ _) (fun a b h ↦ h.dist_le) (fun a b h ↦ h.symm)
      (by omega) (by omega) (fun z _ hz' ↦ mem_filter.2 ⟨mem_univ _, by
        have h11 : boxCellDist a z.val < R := hz'
        have := boxCellDist_triangle b a z.val
        omega⟩) (hk ▸ hz.ge) h8
    exact ⟨p, hp, h9, fun i ↦ hfar _ _ (h10 i)⟩
  -- the union bound
  let Q := (paths ρ univ W (2 * R) s).filter fun p ↦ ∀ i j, i ≠ j → R ≤ ρ (p i) (p j)
  have hsum : mean (groupFactor n B) P (fun O ↦ if IsNearOuter m x O then 1 else 0) ≤
      ∑ p ∈ Q, mean (groupFactor n B) P fun O ↦
        if ∀ i ∈ univ, FarBad (IsBad m) CellNear boxCellDist (p i).val N O then 1 else 0 :=
    mean_ite_le_sum hP0 hP1 Q fun O h ↦ by
      obtain ⟨p, hp, h1, h2⟩ := hpath O h
      exact ⟨p, mem_filter.2 ⟨hp, h1⟩, fun i _ ↦ h2 i⟩
  have hterm : ∀ p ∈ Q, mean (groupFactor n B) P (fun O ↦
      if ∀ i ∈ univ, FarBad (IsBad m) CellNear boxCellDist (p i).val N O then 1 else 0) ≤
        v ^ (s + 1) := fun p hp ↦ by
    have h1 := mean_all_le_pow (f := groupFactor n B) hP0 hP1 hv0
      (K := fun i : Fin (s + 1) ↦ innerCells n (cellLo m (p i).val (2 * N + 1))
        (cellHi m (p i).val (2 * N + 1)))
      (P := fun i ↦ FarBad (IsBad m) CellNear boxCellDist (p i).val N)
      (fun i O ↦ farBad_iff_innerCells hm (by omega) (hdeep (p i)) O) univ
      (fun i _ j _ hij ↦ disjoint_innerCells hm (hdeep _) (hdeep _) (by
        have : R ≤ boxCellDist (p i).val (p j).val := (mem_filter.1 hp).2 i j hij
        omega)) fun i _ ↦ hv _ (hdeep (p i))
    rw [card_univ, Fintype.card_fin] at h1
    convert h1
  refine hsum.trans ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv0 _)
  have h1 := card_paths_le (ρ := ρ) (Z := univ) (W := W) (r := 2 * R)
    (Δ := (2 * (2 * R) + 1) ^ 3) (fun a _ ↦ hballcard a.val (2 * R)) s
  have h2 := hballcard b (R + 2)
  have h3 : Q.card ≤ (2 * (R + 2) + 1) ^ 3 * ((2 * (2 * R) + 1) ^ 3) ^ s :=
    (card_filter_le _ _).trans (h1.trans (Nat.mul_le_mul_right _ h2))
  rw [hR] at h3
  refine Nat.cast_le.2 (h3.trans (le_of_eq ?_))
  ring_nf

end LGT.CubicCells
