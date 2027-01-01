/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SeparatedBadCells
import LGTLean.Net.SpaceTimeCells
import LGTLean.Net.TwistedBadCells

/-!
# The clusters that fit a twist

The cells of `LGTLean/Net/SpaceTimeCells.lean`: the torus `(ℤ/M)^d × ℤ/(N r)` in space and time in
slabs of `r` time steps.

* `LGT.SpaceTime.exists_layer_chain`: **if the open bonds fit a twist `γ` with `γ i ≠ 1`, then in
  every slab there is a chain of bad cells whose ends have at least the distance `⌊M/2⌋`**, in every
  dimension `d ≥ 2`. In an open cell all spins of the column are equal, and between two open
  neighbours the spins satisfy the condition with the twist, so
  `LGTLean/Net/TwistedBadCells.lean` applies.
* `LGT.SpaceTime.mean_isCompatible_le`: **if a bad chain reaches the distance `n` with at most the
  probability `v` in every free box, then the open bonds fit the twist `γ` with at most the
  probability `(M^d Δ^s v^{s+1})^m`**, `Δ = (4 R + 1)^d` and `R = 4n + 2`, if there are at least
  `m R` slabs and `4 R (s + 1) ≤ M`. This is an exponential of the area `m M`.

The number `r` of the time steps in a slab enters only by `v`. This file mentions no gauge theory.
It moves to QICLean together with `LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M S r : ℕ} [NeZero M] [NeZero S] [NeZero r]

/-! ### Cells of a layer -/

theorem cellDist_layer (p q : Fin d → ZMod M) (n : ZMod S) :
    cellDist (p, n) (q, n) = univ.sup fun i ↦ (p i - q i).valMinAbs.natAbs := by
  simp [cellDist]

/-- Corners of one square of space are neighbours. -/
theorem Near.cellAdj {p q : Fin d → ZMod M} (h : Near p q) (n : ZMod S) :
    CellAdj (p, n) (q, n) := by
  obtain ⟨z, k, l, hkl, hp, hq⟩ := h
  have key : ∀ p, p ∈ corners z k l → ((p, n) = ((z, n) : Vertex d M S) ∨
      (p, n) = ((z, n) : Vertex d M S) + step (some k) ∨
        (p, n) = ((z, n) : Vertex d M S) + step (some l) ∨
          (p, n) = ((z, n) : Vertex d M S) + step (some k) + step (some l)) := by
    rintro p (rfl | rfl | rfl | rfl) <;> simp [step]
  exact ⟨(z, n), some k, some l, fun h ↦ hkl (Option.some.inj h), key p hp, key q hq⟩

/-- Cells with a common bond have at most the distance one. -/
theorem cellDist_le_of_mem {x y : Vertex d M S} {e : Bond d M (S * r)}
    (hx : e ∈ cellBlock r x) (hy : e ∈ cellBlock r y) : cellDist x y ≤ 1 := by
  obtain ⟨j, hj, h1, h2⟩ := mem_cellBlock.1 hx
  obtain ⟨j', hj', h1', h2'⟩ := mem_cellBlock.1 hy
  have hn : x.2 = y.2 := ZMod.val_injective S
    ((slab_eq_of_slabTime hj h1).trans (slab_eq_of_slabTime hj' h1').symm)
  refine cellDist_le_iff.2 ⟨fun l ↦ natAbs_le_one ?_, by simp [hn]⟩
  have hs : ∀ k : Fin d, (Pi.single k 1 : Fin d → ZMod M) l = 0 ∨
      (Pi.single k 1 : Fin d → ZMod M) l = 1 := fun k ↦ by
    by_cases h : l = k
    · subst h; simp
    · simp [h]
  rcases h2 with h2 | ⟨k, hk, h2⟩ <;> rcases h2' with h2' | ⟨k', hk', h2'⟩
  · exact .inl (sub_eq_zero.2 (congrFun (h2.symm.trans h2') l))
  · rw [← h2, h2', Pi.sub_apply, sub_sub_cancel_left]
    rcases hs k' with h4 | h4 <;> rw [h4] <;> simp
  · rw [← h2', h2, Pi.sub_apply, sub_sub_cancel]
    rcases hs k with h4 | h4 <;> rw [h4] <;> simp
  · obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
    exact .inl (sub_eq_zero.2 (congrFun (sub_left_injective (h2.symm.trans h2')) l))

theorem disjoint_ball {y z : Vertex d M S} {N : ℕ}
    (h : 4 * N + 2 ≤ cellDist y z) : Disjoint (ball (cellBlock r) cellDist y (2 * N))
      (ball (cellBlock r) cellDist z (2 * N)) := by
  refine disjoint_left.2 fun e he he' ↦ ?_
  obtain ⟨u, hu, hue⟩ := mem_biUnion.1 he
  obtain ⟨w, hw, hwe⟩ := mem_biUnion.1 he'
  have h1 := (mem_filter.1 hu).2
  have h2 := (mem_filter.1 hw).2
  have h3 := cellDist_le_of_mem hue hwe
  have H := isSystem_cells d M S r
  have h4 := H.dist_triangle y u z
  have h5 := H.dist_triangle u w z
  rw [H.dist_symm z w] at h2
  omega

/-! ### Chains across the torus -/

section Twist

variable {K : Type*} [CommGroup K]

/-- The spins in the column of an open cell are equal. -/
theorem column_eq {c : (Fin d → ZMod M) × Fin d → K} {O : Finset (Bond d M (S * r))}
    {g : Vertex d M (S * r) → K} (hg : IsLinkTwisted c O g) {x : Vertex d M S}
    (hx : IsOpenCell r x O) {j : ℕ} (hj : j < r) :
    g (x.1, slabTime r x.2 j) = g (x.1, slabTime r x.2 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)]
    have h := hg _ (hx.1 j (by omega))
    simp only [linkTwist, mul_one] at h
    rw [h]
    simp [step, slabTime, add_assoc]

/-- **Spins of the open cells of a slab** that satisfy the condition at open neighbours. -/
theorem exists_slab_spins {c : (Fin d → ZMod M) × Fin d → K} {O : Finset (Bond d M (S * r))}
    (hO : FitsTwist c O) (n : ZMod S) : ∃ f : (Fin d → ZMod M) → K, ∀ p k,
      ¬IsBadCell r (p, n) O → ¬IsBadCell r (p + Pi.single k 1, n) O →
        f p * c (p, k) = f (p + Pi.single k 1) := by
  obtain ⟨g, hg⟩ := hO
  refine ⟨fun p ↦ g (p, slabTime r n 0), fun p k h1 h2 ↦ ?_⟩
  have h1' : IsOpenCell r (p, n) O := not_not.1 h1
  have h2' : IsOpenCell r (p + Pi.single k 1, n) O := not_not.1 h2
  obtain ⟨l, hl, h3⟩ := (h1'.2 k).1
  have h4 := hg _ h3
  have h5 := column_eq hg h1' hl
  have h6 := column_eq hg h2' hl
  dsimp only at h5 h6 ⊢
  rw [← h5, ← h6]
  simpa [linkTwist, step] using h4

/-- Clusters of bad vertices of a slab as chains of bad cells. -/
theorem badReach_of_reachable {O : Finset (Bond d M (S * r))} {n : ZMod S} {p q : Fin d → ZMod M}
    (hp : IsBadCell r (p, n) O) (h : (badGraph fun p ↦ IsBadCell r (p, n) O).Reachable p q) :
    BadReach (fun z O ↦ z ∈ univ.filter (fun z : Vertex d M S ↦ z.2 = n) ∧ IsBadCell r z O)
      CellAdj O {(p, n)} (q, n) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .start rfl ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hp⟩
  | @cons u v z ha w ih =>
    exact (BadReach.step (.start rfl ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hp⟩)
      (ha.2.2.cellAdj n) ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, ha.2.1.2⟩).trans (ih ha.2.1.2)

/-- The layer obstruction only needs twisted spins on the good cells of that layer. -/
theorem exists_layer_chain_of_spins {γ : Fin d → K} {i j : Fin d} (hij : i ≠ j) (hγ : γ i ≠ 1)
    {O : Finset (Bond d M (S * r))} {n : ZMod S} {f : (Fin d → ZMod M) → K}
    (hf : ∀ p k, ¬IsBadCell r (p, n) O → ¬IsBadCell r (p + Pi.single k 1, n) O →
      f p * spaceTwist γ (p, k) = f (p + Pi.single k 1)) :
    ∃ x y : Vertex d M S, M / 2 ≤ cellDist x y ∧
      BadReach (fun z O ↦ z ∈ univ.filter (fun z : Vertex d M S ↦ z.2 = n) ∧ IsBadCell r z O)
        CellAdj O {x} y := by
  obtain ⟨C, hC⟩ := exists_bad_cluster (j := j) hij hγ (Bad := fun p ↦ IsBadCell r (p, n) O) hf
  obtain ⟨p, hp, hpB, hpC⟩ := hC 0
  obtain ⟨q, hq, hqB, hqC⟩ := hC ((M / 2 : ℕ) : ZMod M)
  refine ⟨(p, n), (q, n), ?_, ?_⟩
  · rw [cellDist_layer]
    refine le_trans (le_of_eq ?_) (le_sup (f := fun i ↦ (p i - q i).valMinAbs.natAbs) (mem_univ j))
    rw [hp, hq, zero_sub, ZMod.natAbs_valMinAbs_neg, natAbs_valMinAbs_natCast_le _ (by omega)]
  · exact badReach_of_reachable hpB (SimpleGraph.ConnectedComponent.eq.1 (hpC.trans hqC.symm))

/-- **Bad chains across the torus in every slab.** See the module docstring. -/
theorem exists_layer_chain {γ : Fin d → K} {i j : Fin d} (hij : i ≠ j) (hγ : γ i ≠ 1)
    {O : Finset (Bond d M (S * r))}
    (hO : IsCompatible γ O) (n : ZMod S) : ∃ x y : Vertex d M S, M / 2 ≤ cellDist x y ∧
      BadReach (fun z O ↦ z ∈ univ.filter (fun z : Vertex d M S ↦ z.2 = n) ∧ IsBadCell r z O)
        CellAdj O {x} y := by
  obtain ⟨f, hf⟩ := exists_slab_spins (isCompatible_iff.1 hO) n
  exact exists_layer_chain_of_spins hij hγ hf

/-! ### The probability -/

theorem card_layer (n : ZMod S) :
    (univ.filter fun z : Vertex d M S ↦ z.2 = n).card = M ^ d := by
  have h : (univ.filter fun z : Vertex d M S ↦ z.2 = n) =
      (univ : Finset (Fin d → ZMod M)).map ⟨fun p ↦ (p, n), fun p q h ↦ (Prod.ext_iff.1 h).1⟩ := by
    ext z
    refine ⟨fun h ↦ Finset.mem_map.2 ⟨z.1, mem_univ _, Prod.ext rfl (mem_filter.1 h).2.symm⟩,
      fun h ↦ ?_⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 h
    exact mem_filter.2 ⟨mem_univ _, rfl⟩
  rw [h, card_map, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_layer_ball_le (n : ZMod S) (R : ℕ) (x : Vertex d M S) :
    ((univ.filter fun z : Vertex d M S ↦ z.2 = n).filter fun z ↦ cellDist x z ≤ R).card ≤
      (2 * R + 1) ^ d := by
  have h1 : (Fintype.piFinset fun _ : Fin d ↦ Icc (-(R : ℤ)) R).card = (2 * R + 1) ^ d := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  rw [← h1]
  refine card_le_card_of_injOn (fun z k ↦ (x.1 k - z.1 k).valMinAbs) (fun z hz ↦ ?_)
    fun z hz w hw h ↦ ?_
  · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    refine Fintype.mem_piFinset.2 fun k ↦ ?_
    have h2 : (x.1 k - z.1 k).valMinAbs.natAbs ≤ R :=
      (le_sup (f := fun i ↦ ((x - z).1 i).valMinAbs.natAbs) (mem_univ k)).trans
        ((le_max_left _ _).trans hz2)
    exact mem_Icc.2 (by constructor <;> dsimp only <;> omega)
  · have h2 := (mem_filter.1 (mem_filter.1 hz).1).2
    have h3 := (mem_filter.1 (mem_filter.1 hw).1).2
    refine Prod.ext (funext fun k ↦ ?_) (h2.trans h3.symm)
    exact sub_right_injective (ZMod.injective_valMinAbs (congrFun h k))

theorem le_cellDist_of_layers {R m : ℕ} (hm : m * R ≤ S) {k k' : Fin m} (hk : k ≠ k')
    {x y : Vertex d M S} (hx : x.2 = ((k * R : ℕ) : ZMod S)) (hy : y.2 = ((k' * R : ℕ) : ZMod S)) :
    R ≤ cellDist x y := by
  wlog h : k' < k generalizing k k' x y
  · rw [(isSystem_cells d M S 1).dist_symm]
    exact this hk.symm hy hx (lt_of_le_of_ne (not_lt.1 h) hk)
  refine le_trans ?_ (le_max_right _ _)
  have h1 : k'.1 * R + R ≤ k.1 * R := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  have h2 : k.1 * R + R ≤ m * R := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ k.2
  have h3 : x.2 - y.2 = ((k.1 * R - k'.1 * R : ℕ) : ZMod S) := by
    rw [hx, hy, Nat.cast_sub (by omega)]
  rw [h3, ZMod.valMinAbs_natAbs_eq_min]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact Nat.zero_le _
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

variable [Finite K] {a : Bond d M (S * r) → ℝ}

open scoped Classical in
/-- **The clusters that fit a twist.** See the module docstring. -/
theorem mean_isCompatible_le (ha : ∀ e, 0 < a e) {N : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Vertex d M S, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn K (ends e)) (constOn K ∅) a N y ≤ v)
    {γ : Fin d → K} {i j : Fin d} (hij : i ≠ j) (hγ : γ i ≠ 1) {m s : ℕ}
    (hm : m * (4 * N + 2) ≤ S) (hs : 2 * (4 * N + 2) * (s + 1) ≤ M / 2) :
    mean (clusterWeight K ends a ∅) (fun O ↦ if IsCompatible γ O then 1 else 0) ≤
      ((M : ℝ) ^ d * (((4 * (4 * N + 2) + 1) ^ d : ℕ) : ℝ) ^ s * v ^ (s + 1)) ^ m := by
  have H := isSystem_cells d M S r
  have h1 := mean_layers_le (K := fun e ↦ constOn K (ends e)) (D := constOn K ∅) (a := a)
    (Bl := cellBlock r) (Bad := IsBadCell r) (Adj := CellAdj) (ρ := cellDist)
    H.bad_iff H.bad_anti H.dist_self H.dist_symm H.dist_triangle H.dist_adj H.adj_symm ha
    (N := N) (R := 4 * N + 2) (s := s) (Δ := (4 * (4 * N + 2) + 1) ^ d) (by omega) (by omega)
    (fun y z h ↦ disjoint_ball h) hv0 hv
    (Z := fun k : Fin m ↦ univ.filter fun z : Vertex d M S ↦
      z.2 = ((k * (4 * N + 2) : ℕ) : ZMod S))
    (W := fun k : Fin m ↦ univ.filter fun z : Vertex d M S ↦
      z.2 = ((k * (4 * N + 2) : ℕ) : ZMod S))
    (A := fun k : Fin m ↦ univ.filter fun z : Vertex d M S ↦
      z.2 = ((k * (4 * N + 2) : ℕ) : ZMod S)) (fun _ _ _ _ hz _ ↦ hz)
    (fun k k' hk y hy z hz ↦ le_cellDist_of_layers hm hk (mem_filter.1 hy).2 (mem_filter.1 hz).2)
    fun k x _ ↦ by
      have h2 := card_layer_ball_le ((k * (4 * N + 2) : ℕ) : ZMod S) (2 * (4 * N + 2)) x
      rwa [← mul_assoc] at h2
  simp only [card_layer, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow (M : ℕ)] at h1
  refine le_trans (mean_mono (clusterWeight_pos ha ∅) fun O ↦ ?_) h1
  by_cases hO : IsCompatible γ O
  · rw [ite_eq_left hO, ite_eq_left fun k ↦ ?_]
    obtain ⟨x, y, h2, h3⟩ := exists_layer_chain hij hγ hO ((k * (4 * N + 2) : ℕ) : ZMod S)
    exact ⟨x, (h3.symm fun _ _ h ↦ h.symm).bad.1, y, hs.trans h2, h3⟩
  · rw [ite_eq_right hO]
    split_ifs <;> norm_num

end Twist

end LGT.SpaceTime

end
