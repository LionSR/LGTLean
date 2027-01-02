/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LoopTraces
import LGTLean.Net.TwistProbability

/-!
# The clusters that fit a twist in time

The quantum Potts model of a finite abelian group `K` on the torus `(ℤ/M)^d`, `d ≥ 1`, and its
random clusters on the torus with `M` units of time and `m + 1` time steps in each unit.

* `LGT.SpaceTime.exists_time_chain`: if there are spins that satisfy the conditions at the open
  bonds, where the spins are multiplied by `k ≠ 1` once around the torus in time, then a chain of
  bad cells (`LGT.SpaceTime.IsBadCell`) reaches at least the distance `⌊M/2⌋`.
* `LGT.SpaceTime.exists_time_chain_of_local`: the same if in addition the spins are multiplied by
  `t(v)` in the step to the time `0`, where `t` is trivial outside of a box.
* `LGT.SpaceTime.BadDecays.exists_trace_globalSum_le`: **if the bad chains decay with a free
  boundary (`LGT.SpaceTime.BadDecays`), then `Σ_k tr (U_k e^{M X}) ≤ (1 + e^{-c' M}) tr e^{M X}`
  for all large `M`**, `U_k` the multiplication of all spins with `k`
  (`LGT.SpaceTime.globalSum`).

So the invariant functions have only the share `1/q` of the trace, `q` the order of `K`.

*Proof.* The quotient of `tr (U_k e^{M X})` and `tr e^{M X}` is the limit of the probability that
the open bonds fit the twist `k` in time (`LGT.SpaceTime.slitSum_one_div`). Such a twist forces a
cluster of bad cells across the torus in a direction of space
(`LGT.SpaceTime.exists_bad_cluster`, for the cells of space and time). There are `M^{d+1}` cells in
which it can start.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains
  LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K]

/-! ### Cells of space and time as the vertices of one torus -/

/-- The coordinate `0` is the time. -/
def cellOf (p : Fin (d + 1) → ZMod M) : Vertex d M M := (Fin.tail p, p 0)

/-- The directions of space and time. -/
def dirOf (k : Fin (d + 1)) : Option (Fin d) := Fin.cases none some k

theorem dirOf_injective : Function.Injective (dirOf (d := d)) := fun k l h ↦ by
  induction k using Fin.cases <;> induction l using Fin.cases <;> simp_all [dirOf]

theorem cellOf_add (p : Fin (d + 1) → ZMod M) (k : Fin (d + 1)) :
    cellOf (p + Pi.single k 1) = cellOf p + step (dirOf k) := by
  induction k using Fin.cases with
  | zero =>
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · simp [cellOf, dirOf, step, Fin.tail]
    · simp [cellOf, dirOf, step]
  | succ k =>
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · simp only [cellOf, dirOf, step, Fin.tail, Pi.add_apply, Fin.cases_succ, Prod.fst_add]
      by_cases h : i = k
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' ↦ h (Fin.succ_injective _ h'))]
    · simp [cellOf, dirOf, step]

theorem Near.cellAdj_cellOf {p q : Fin (d + 1) → ZMod M} (h : Near p q) :
    CellAdj (cellOf p) (cellOf q) := by
  obtain ⟨z, k, l, hkl, hp, hq⟩ := h
  have key : ∀ p ∈ corners z k l, (cellOf p = cellOf z ∨ cellOf p = cellOf z + step (dirOf k) ∨
      cellOf p = cellOf z + step (dirOf l) ∨
        cellOf p = cellOf z + step (dirOf k) + step (dirOf l)) := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl (cellOf_add z k))
    · exact .inr (.inr (.inl (cellOf_add z l)))
    · exact .inr (.inr (.inr (by rw [cellOf_add, cellOf_add])))
  exact ⟨cellOf z, dirOf k, dirOf l, fun h ↦ hkl (dirOf_injective h), key p hp, key q hq⟩

/-! ### A twist in time -/

variable [Fintype K] [DecidableEq K]

/-- The first time step of a slab. -/
theorem slabTime_add_eq_zero_iff (n : ZMod M) {j : ℕ} (hj : j < r) :
    slabTime r n j + 1 = 0 ↔ n = -1 ∧ j + 1 = r := by
  have hr : 0 < r := NeZero.pos r
  have hM : 0 < M := NeZero.pos M
  have h1 := slabTime_val n hj
  have h2 : slabTime r n j + 1 = 0 ↔ n.val * r + j + 1 = M * r := by
    rw [← h1]
    constructor
    · intro h
      have h3 : (((slabTime r n j).val + 1 : ℕ) : ZMod (M * r)) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, h]
      have h4 := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
      have h5 := ZMod.val_lt (slabTime r n j)
      omega
    · intro h
      have h3 : (((slabTime r n j).val + 1 : ℕ) : ZMod (M * r)) = 0 := by
        rw [h, ZMod.natCast_self]
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h3
  have h3 : n = -1 ↔ n.val + 1 = M := by
    rw [← ZMod.val_injective M |>.eq_iff]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [ZMod.val_neg_one]
    omega
  rw [h2, h3]
  have h4 := ZMod.val_lt n
  constructor
  · intro h
    have h5 : M * r ≤ (n.val + 1) * r := by nlinarith
    have h6 := Nat.le_of_mul_le_mul_right h5 hr
    have h7 : n.val + 1 = M := by omega
    have h8 : (n.val + 1) * r = M * r := by rw [h7]
    rw [add_mul] at h8
    exact ⟨h7, by omega⟩
  · rintro ⟨h5, h6⟩
    have h8 : (n.val + 1) * r = M * r := by rw [h5]
    rw [add_mul] at h8
    omega

/-- The condition of a bond with a twist in time only. -/
theorem isSlit_iff {t : (Fin d → ZMod M) → K} {g : Vertex d M (M * r) → K}
    {e : Bond d M (M * r)} : IsSlit (1 : Fin d → K) t g e ↔
      g e.1 = g (e.1 + step e.2) * if e.2 = none ∧ e.1.2 + 1 = 0 then t e.1.1 else 1 := by
  unfold IsSlit
  rw [twist_one, mul_one]
  split_ifs <;> simp

/-- In a good cell, all spins in the column agree, also with twists in both
space and time. Only steps strictly inside the slab are used here. -/
theorem slit_column_eq {γ : Fin d → K} {t : (Fin d → ZMod M) → K} {O : Finset (Bond d M (M * r))}
    {g : Vertex d M (M * r) → K} (hg : g ∈ slitSpins γ t O)
    (x : Vertex d M M) (hx : IsOpenCell r x O) (j : ℕ) (hj : j < r) :
    g (x.1, slabTime r x.2 j) = g (x.1, slabTime r x.2 0) := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)]
    have h := (mem_filter.1 hg).2 _ (hx.1 j (by omega))
    rw [IsSlit, ite_eq_right fun h' ↦ by
      have := ((slabTime_add_eq_zero_iff x.2 (by omega : j < r)).1 h'.2).2
      omega, twist, mul_one] at h
    rw [h]
    simp [step, slabTime, add_assoc]

/-- The bad cells, and those before the time `0` where `t` is not trivial. -/
def IsBadOrShifted (r : ℕ) [NeZero r] (t : (Fin d → ZMod M) → K) (O : Finset (Bond d M (M * r)))
    (z : Vertex d M M) : Prop := IsBadCell r z O ∨ (z.2 = -1 ∧ t z.1 ≠ 1)

/-- **A cluster across the torus.** If there are spins that are multiplied by `t(v) k`, `k ≠ 1`,
once around the torus in time, the bad cells and the cells where `t` is not trivial contain a
cluster across the torus in a direction of space. -/
theorem exists_time_cluster (hd : 1 ≤ d) {t : (Fin d → ZMod M) → K} {k : K} (hk : k ≠ 1)
    {O : Finset (Bond d M (M * r))}
    (hO : (slitSpins (1 : Fin d → K) (fun v ↦ t v * k) O).Nonempty) :
    ∃ C : (badGraph fun p ↦ IsBadOrShifted r t O (cellOf p)).ConnectedComponent, ∀ c : ZMod M,
      ∃ p, p (⟨0, hd⟩ : Fin d).succ = c ∧ IsBadOrShifted r t O (cellOf p) ∧
        (badGraph fun p ↦ IsBadOrShifted r t O (cellOf p)).connectedComponentMk p = C := by
  classical
  obtain ⟨g, hg⟩ := hO
  have hcol := slit_column_eq hg
  have hg : ∀ e ∈ O, g e.1 = g (e.1 + step e.2) * if e.2 = none ∧ e.1.2 + 1 = 0 then
      t e.1.1 * k else 1 := fun e he ↦ isSlit_iff.1 ((mem_filter.1 hg).2 e he)
  have hr : 0 < r := NeZero.pos r
  have hnext : ∀ n : ZMod M, slabTime r n (r - 1) + 1 = slabTime r (n + 1) 0 := fun n ↦ by
    by_cases h : n = -1
    · subst h
      rw [(slabTime_add_eq_zero_iff (-1 : ZMod M) (by omega)).2 ⟨rfl, by omega⟩, neg_add_cancel]
      simp [slabTime]
    · have h1 : (n + 1).val = n.val + 1 := by
        have h4 : ((n.val + 1 : ℕ) : ZMod M) = n + 1 := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← h4]
        refine ZMod.val_cast_of_lt (lt_of_le_of_ne (ZMod.val_lt n) fun h2 ↦ h ?_)
        have h3 : ((n.val + 1 : ℕ) : ZMod M) = 0 := by
          rw [show n.val + 1 = M from h2, ZMod.natCast_self]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h3
        exact eq_neg_of_add_eq_zero_left h3
      rw [slabTime, slabTime, h1, ← Nat.cast_add_one]
      congr 1
      rw [add_mul]
      omega
  exact exists_bad_cluster (K := K) (γ := Pi.mulSingle 0 k⁻¹) (i := (0 : Fin (d + 1)))
    (j := (⟨0, hd⟩ : Fin d).succ) (Fin.succ_ne_zero _).symm (by simpa using hk)
    (Bad := fun p ↦ IsBadOrShifted r t O (cellOf p))
    (f := fun p ↦ g (p |> Fin.tail, slabTime r (p 0) 0))
    fun p l h1 h2 ↦ by
      have h1' : IsOpenCell r (cellOf p) O := not_not.1 fun h ↦ h1 (.inl h)
      have h2' : IsOpenCell r (cellOf (p + Pi.single l 1)) O := not_not.1 fun h ↦ h2 (.inl h)
      induction l using Fin.cases with
      | zero =>
        have h3 := hg _ (h1'.1 (r - 1) (by omega))
        have h4 := hcol _ h1' (r - 1) (by omega)
        have h5 : (((cellOf p).1, slabTime r (cellOf p).2 (r - 1)) : Vertex d M (M * r)) +
            step none = (Fin.tail (p + Pi.single 0 1),
              slabTime r ((p + Pi.single 0 1 : Fin (d + 1) → ZMod M) 0) 0) := by
          refine Prod.ext ?_ ?_
          · funext i
            simp [cellOf, step, Fin.tail]
          · simp only [cellOf, step, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
            exact hnext (p 0)
        rw [h5, h4] at h3
        change g (Fin.tail p, slabTime r (p 0) 0) = _ at h3
        rw [h3]
        have h6 : ((none : Option (Fin d)) = none ∧ slabTime r (cellOf p).2 (r - 1) + 1 = 0) ↔
            p 0 + 1 = 0 := by
          rw [slabTime_add_eq_zero_iff _ (by omega), eq_neg_iff_add_eq_zero]
          exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨rfl, h, by omega⟩⟩
        by_cases h7 : p 0 + 1 = 0
        · have h8 : t (cellOf p).1 = 1 := by_contra fun h ↦
            h1 (.inr ⟨eq_neg_of_add_eq_zero_left h7, h⟩)
          dsimp only at h8 ⊢
          rw [spaceTwist, ite_eq_left (h6.2 h7), ite_eq_left h7, Pi.mulSingle_eq_same, h8, one_mul,
            mul_inv_cancel_right]
        · rw [spaceTwist, ite_eq_right (mt h6.1 h7), ite_eq_right h7, mul_one, mul_one]
      | succ l =>
        obtain ⟨j, hj, h3⟩ := (h1'.2 l).1
        have h4 := hg _ h3
        have h5 := hcol _ h1' j hj
        have h6 := hcol _ h2' j hj
        rw [ite_eq_right (fun h ↦ by simp at h), mul_one] at h4
        have h7 : (((cellOf p).1, slabTime r (cellOf p).2 j) : Vertex d M (M * r)) +
            step (some l) = ((cellOf (p + Pi.single l.succ 1)).1,
              slabTime r (cellOf (p + Pi.single l.succ 1)).2 j) := by
          rw [cellOf_add]
          simp [dirOf, step]
        rw [h7, h5, h6] at h4
        have h8 : spaceTwist (Pi.mulSingle 0 k⁻¹ : Fin (d + 1) → K) (p, l.succ) = 1 := by
          simp [spaceTwist]
        rw [h8, mul_one]
        exact h4

/-- Along a walk of such cells the bad cells are joined up to the first cell where `t` is not
trivial. -/
theorem badReach_or_of_walk {t : (Fin d → ZMod M) → K} {O : Finset (Bond d M (M * r))}
    {u v : Fin (d + 1) → ZMod M} (w : (badGraph fun p ↦ IsBadOrShifted r t O (cellOf p)).Walk u v)
    (hu : IsBadCell r (cellOf u) O) : BadReach (IsBadCell r) CellAdj O {cellOf u} (cellOf v) ∨
      ∃ y z : Vertex d M M, BadReach (IsBadCell r) CellAdj O {cellOf u} y ∧ CellAdj y z ∧
        t z.1 ≠ 1 := by
  induction w with
  | nil => exact .inl (.start rfl hu)
  | @cons u v z ha w ih =>
    by_cases hv : IsBadCell r (cellOf v) O
    · have h1 := BadReach.step (Bad := IsBadCell r) (b := {cellOf u})
        (.start rfl hu) ha.2.2.cellAdj_cellOf hv
      exact (ih hv).imp h1.trans fun ⟨y, z, h2, h3⟩ ↦ ⟨y, z, h1.trans h2, h3⟩
    · exact .inr ⟨_, _, .start rfl hu, ha.2.2.cellAdj_cellOf, (ha.2.1.2.resolve_left hv).2⟩

/-- **Bad chains across the torus**, if `t` is trivial outside of a box. -/
theorem exists_time_chain_of_local (hd : 1 ≤ d) {t : (Fin d → ZMod M) → K} {k : K} (hk : k ≠ 1)
    {x₀ : Fin d → ZMod M} {ℓ : ℕ} (hℓ : ℓ < M / 2)
    (ht : ∀ v, t v ≠ 1 → ∀ i, (v i - x₀ i).valMinAbs.natAbs ≤ ℓ) {O : Finset (Bond d M (M * r))}
    (hO : (slitSpins (1 : Fin d → K) (fun v ↦ t v * k) O).Nonempty) :
    ∃ x y : Vertex d M M, M / 2 - (ℓ + 2) ≤ cellDist x y ∧
      BadReach (IsBadCell r) CellAdj O {x} y := by
  have H := isSystem_cells d M M r
  obtain ⟨C, hC⟩ := exists_time_cluster hd hk hO
  set i₀ : Fin d := ⟨0, hd⟩ with hi₀
  obtain ⟨p, hp, hpB, hpC⟩ := hC (x₀ i₀ + ((M / 2 : ℕ) : ZMod M))
  obtain ⟨q, hq, hqB, hqC⟩ := hC (x₀ i₀)
  have hcoord : ∀ x y : Vertex d M M, (x.1 i₀ - y.1 i₀).valMinAbs.natAbs ≤ cellDist x y :=
    fun x y ↦ (cellDist_le_iff.1 le_rfl).1 i₀
  have hp' : ((cellOf p).1 i₀ - x₀ i₀).valMinAbs.natAbs = M / 2 := by
    change (p i₀.succ - x₀ i₀).valMinAbs.natAbs = _
    rw [hp, add_sub_cancel_left, natAbs_valMinAbs_natCast_le _ (by omega)]
  have hpb : IsBadCell r (cellOf p) O := hpB.resolve_right fun h ↦ by
    have := ht _ h.2 i₀
    omega
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.1 (hpC.trans hqC.symm)
  rcases badReach_or_of_walk w hpb with h | ⟨y, z, h1, h2, h3⟩
  · refine ⟨_, _, le_trans ?_ (hcoord (cellOf p) (cellOf q)), h⟩
    have h4 : (cellOf q).1 i₀ = x₀ i₀ := hq
    rw [h4, hp']
    exact Nat.sub_le _ _
  · refine ⟨_, _, ?_, h1⟩
    -- the triangle inequality for the coordinate
    have h4 := ht _ h3 i₀
    have h5 := ZMod.natAbs_valMinAbs_add_le ((cellOf p).1 i₀ - z.1 i₀) (z.1 i₀ - x₀ i₀)
    rw [sub_add_sub_cancel, hp'] at h5
    have h6 := hcoord (cellOf p) z
    have h7 := H.dist_triangle (cellOf p) y z
    have h8 := H.dist_adj y z h2
    omega

/-- **Bad chains across the torus.** See the module docstring. -/
theorem exists_time_chain (hd : 1 ≤ d) {k : K} (hk : k ≠ 1) {O : Finset (Bond d M (M * r))}
    (hO : (slitSpins (1 : Fin d → K) (fun _ ↦ k) O).Nonempty) :
    ∃ x y : Vertex d M M, M / 2 ≤ cellDist x y ∧ BadReach (IsBadCell r) CellAdj O {x} y := by
  obtain ⟨C, hC⟩ := exists_time_cluster (t := 1) hd hk (by simpa using hO)
  obtain ⟨p, hp, hpB, hpC⟩ := hC 0
  obtain ⟨q, hq, hqB, hqC⟩ := hC ((M / 2 : ℕ) : ZMod M)
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.1 (hpC.trans hqC.symm)
  refine ⟨cellOf p, cellOf q, ?_, (badReach_or_of_walk w
    (hpB.resolve_right fun h ↦ h.2 rfl)).resolve_right fun ⟨_, _, _, _, h⟩ ↦ h rfl⟩
  refine le_trans (le_of_eq ?_) ((cellDist_le_iff.1 le_rfl).1 (⟨0, hd⟩ : Fin d))
  change _ = (p (Fin.succ _) - q (Fin.succ _)).valMinAbs.natAbs
  rw [hp, hq, zero_sub, ZMod.natAbs_valMinAbs_neg, natAbs_valMinAbs_natCast_le _ (by omega)]

/-! ### The probability -/

open scoped Classical in
/-- **An event that needs a long bad chain somewhere is improbable.** -/
theorem prob_le_of_chain {α β τ v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) {n : ℕ}
    (hv0 : 0 ≤ v) (hv : ∀ y : Vertex d M M, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn K (ends e)) (constOn K ∅) (odds (Fintype.card K) α β τ) n y ≤ v)
    {P : Finset (Bond d M (M * r)) → Prop} (hP : ∀ O, P O → ∃ x y : Vertex d M M,
      n ≤ cellDist x y ∧ BadReach (IsBadCell r) CellAdj O {x} y) :
    prob (M := M) (T := M * r) K (Fintype.card K) α β τ P ≤ M ^ (d + 1) * v := by
  have ha := odds_pos (d := d) (M := M) (T := M * r)
    (Nat.cast_pos.2 Fintype.card_pos : (0 : ℝ) < Fintype.card K) hα hβ hτ
  have H := isSystem_cells d M M r
  refine (mean_exists_le (clusterWeight_pos ha ∅) univ
    (fun x O ↦ FarBad (IsBadCell r) CellAdj cellDist x n O) fun O hO ↦ ?_).trans
      ((sum_le_card_nsmul _ _ v fun x _ ↦ ?_).trans (le_of_eq ?_))
  · obtain ⟨x, y, h1, h2⟩ := hP O hO
    exact ⟨x, mem_univ x, farBad_of_chain H.dist_self H.dist_triangle H.dist_adj h2 h1⟩
  · have h1 := mean_all_farBad_le (K := fun e ↦ constOn K (ends e)) (D := constOn K ∅)
      (a := odds (Fintype.card K) α β τ) (Bl := cellBlock r) (Bad := IsBadCell r) (Adj := CellAdj)
      (ρ := cellDist) H.bad_iff H.bad_anti ha (N := n) hv0 (Y := {x}) (fun y _ ↦ hv y)
        fun y hy z hz h ↦ (h ((mem_singleton.1 hy).trans (mem_singleton.1 hz).symm)).elim
    rw [card_singleton, pow_one] at h1
    refine le_trans (mean_mono (clusterWeight_pos ha ∅) fun O ↦ ?_) h1
    by_cases h : FarBad (IsBadCell r) CellAdj cellDist x n O
    · rw [ite_eq_left h, ite_eq_left fun y hy ↦ by rwa [mem_singleton.1 hy]]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  · rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
      pow_succ]
    push_cast
    rfl

open scoped Classical in
/-- **The clusters that fit a twist in time.** -/
theorem prob_timeTwist_le (hd : 1 ≤ d) {α β τ v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)
    (hv0 : 0 ≤ v) (hv : ∀ y : Vertex d M M, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn K (ends e)) (constOn K ∅) (odds (Fintype.card K) α β τ) (M / 2) y ≤ v)
    {k : K} (hk : k ≠ 1) :
    prob (M := M) (T := M * r) K (Fintype.card K) α β τ
      (fun O ↦ (slitSpins (1 : Fin d → K) (fun _ ↦ k) O).Nonempty) ≤ M ^ (d + 1) * v :=
  prob_le_of_chain hα hβ hτ hv0 hv fun _ hO ↦ exists_time_chain hd hk hO

/-! ### The traces -/

/-- **The invariant functions have only the share `1/q` of the trace**, with constants that depend
on `C`, `c` and `R` only. See the module docstring. -/
theorem exists_trace_globalSum_le_uniform (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) (C : ℝ) (R : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ M₀ : ℕ, ∀ α' β' : ℝ, 0 < α' → 0 < β' →
      BadDecaysWith K d (Fintype.card K) α' β' C c R → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        (globalSum d M K * NormedSpace.exp ((M : ℝ) •
          pottsMatrix (M := M) (1 : Fin d → K) α' β')).trace ≤
          (1 + Real.exp (-(c' * M))) * (NormedSpace.exp ((M : ℝ) •
            pottsMatrix (M := M) (1 : Fin d → K) α' β')).trace := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hc4 : c / 4 < c / 2 := by linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (eventually_mul_pow_le hc4
    (Fintype.card K * (max C 0 * Real.exp c)) (d + 1))
  refine ⟨c / 4, by positivity, max M₀ R, fun α' β' hα' hβ' H M _ hM ↦ ?_⟩
  have hM1 := hM₀ M ((le_max_left _ _).trans hM)
  have hlim := (tendsto_sum_slitSum (M := M) (1 : Fin d → K) α' β' M).div
    (tendsto_trace_one (M := M) (1 : Fin d → K) α' β' M)
      (trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α' β' M).ne'
  rw [← div_le_iff₀ (trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α' β' M)]
  refine le_of_tendsto hlim (Eventually.mono H fun m hm ↦ ?_)
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set v := max C 0 * Real.exp (-(c * (M / 2 : ℕ))) with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 : ∀ k : K, k ≠ 1 → prob (M := M) (T := M * (m + 1)) K (Fintype.card K) α' β'
      ((m : ℝ) + 1) (fun O ↦ (slitSpins (1 : Fin d → K) (fun _ ↦ k) O).Nonempty) ≤
        M ^ (d + 1) * v := fun k hk ↦
    prob_timeTwist_le hd hα' hβ' hτ hv0 (fun y ↦ (hm M M ((le_max_right _ _).trans hM)
      ((le_max_right _ _).trans hM) (M / 2) y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) hk
  rw [Pi.div_apply, sum_div]
  simp only [slitSum_one_div _ _ hβ' hτ]
  rw [← add_sum_erase univ _ (mem_univ (1 : K))]
  refine add_le_add (prob_mem_Icc hq hα' hβ' hτ _).2 ((sum_le_card_nsmul _ _ (M ^ (d + 1) * v)
    fun k hk ↦ h1 k (ne_of_mem_erase hk)).trans (le_trans ?_ hM1))
  have h2 : Real.exp (-(c * (M / 2 : ℕ))) ≤ Real.exp c * Real.exp (-(c / 2 * M)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : (M : ℝ) ≤ 2 * (M / 2 : ℕ) + 2 := by exact_mod_cast (by omega : M ≤ 2 * (M / 2) + 2)
    nlinarith
  have h3 : ((univ.erase (1 : K)).card : ℝ) ≤ Fintype.card K :=
    Nat.cast_le.2 (card_le_card (erase_subset _ _) |>.trans_eq card_univ)
  have h4 : v ≤ max C 0 * (Real.exp c * Real.exp (-(c / 2 * M))) :=
    mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  rw [nsmul_eq_mul]
  calc ((univ.erase (1 : K)).card : ℝ) * (M ^ (d + 1) * v)
      ≤ Fintype.card K * (M ^ (d + 1) * (max C 0 * (Real.exp c * Real.exp (-(c / 2 * M))))) := by
        gcongr
    _ = _ := by ring

/-- The same for one pair of couplings. -/
theorem BadDecays.exists_trace_globalSum_le {α β t : ℝ} (hd : 1 ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (H : BadDecays K d (Fintype.card K) α β t) : ∃ c' : ℝ, 0 < c' ∧ ∃ M₀ : ℕ,
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        (globalSum d M K * NormedSpace.exp ((M : ℝ) •
          pottsMatrix (M := M) (1 : Fin d → K) (α * Real.exp t) (β * Real.exp (-t)))).trace ≤
          (1 + Real.exp (-(c' * M))) * (NormedSpace.exp ((M : ℝ) •
            pottsMatrix (M := M) (1 : Fin d → K) (α * Real.exp t) (β * Real.exp (-t)))).trace := by
  obtain ⟨C, c, hc, R, H⟩ := H.exists_with
  obtain ⟨c', hc', M₀, h⟩ := exists_trace_globalSum_le_uniform (K := K) hd hc C R
  exact ⟨c', hc', M₀, h _ _ (by positivity) (by positivity) H⟩

end LGT.SpaceTime

end
