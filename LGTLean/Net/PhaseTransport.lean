/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseDerivative
import LGTLean.Net.SpaceTimeBox

/-!
# Box rates per cell do not depend on the torus

The setting is that of `LGTLean/Net/PhaseDerivative.lean`: random clusters on the torus `(ℤ/M)²`
with `M r` time steps, `r` of them in a unit of time. `LGT.SpaceTime.freeRate K M r q a b R` and
`LGT.SpaceTime.wiredRate K M r q a b R` are the sums over the `M³` cells of the mean number of open
spatial bonds of the cell, in the box of radius `R` around it with a free or a wired boundary. If
`R ≥ 1` and `2 (R + 1) < M`, such a box does not wrap around the torus. Then each of the means is
that of a box in `ℤ² × ℤ`, and the two rates are `M³` times numbers that depend on `r` and `R` but
not on `M`.

For the proof, the box in the torus is the image of a box in `ℤ² × ℤ` (`LGT.SpaceTime.boxEmb`). With
a free boundary the vertices next to the box are kept; with a wired boundary all vertices outside of
the box are identified with one point.

## Main results

* `LGT.SpaceTime.outerEnds_radialBox`: the vertices that belong to a bond outside of the box of
  radius `R` are those at a distance of at least `R`.
* `LGT.SpaceTime.exists_box_rates`: the numbers per cell.
-/

open Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open RandomCluster

variable {M N r R : ℕ} [NeZero M] [NeZero N] [NeZero r]

local notation "E" => Bond 2 M (M * r)
local notation "V" => Vertex 2 M (M * r)
local notation "Y" => Vertex 2 M M
local notation "J" => BoxBond 2 (r : ℝ) (R : ℝ)

/-- The vertices that belong to a bond outside of the box of radius `R` around a cell are exactly
the vertices at a distance of at least `R` from its corner. These are the vertices that a wired
boundary identifies. -/
theorem outerEnds_radialBox (x : Y) (R : ℕ) :
    outerEnds (radialBox r x R) = far (dist r) (slabOrigin r x) R := by
  ext v
  rw [mem_far]
  refine ⟨outside_radialBox, fun h ↦ ?_⟩
  have hex : ∃ o : Option (Fin 2), (R : ℝ) ≤ dist r (slabOrigin r x) (v + step o) := by
    unfold dist len at h ⊢
    rcases le_max_iff.mp h with hs | ht
    · exact ⟨none, le_max_of_le_left (by simpa only [step, Prod.fst_sub, Prod.fst_add,
        add_zero] using hs)⟩
    · exact ⟨some 0, le_max_of_le_right (by simpa only [step, Prod.snd_sub, Prod.snd_add,
        add_zero] using ht)⟩
  obtain ⟨o, ho⟩ := hex
  refine mem_biUnion.mpr ⟨(v, o), mem_compl.mpr ?_, mem_ends.mpr (.inl rfl)⟩
  intro hi
  obtain ⟨z, hz, hz'⟩ := mem_radialBox.mp hi
  rcases mem_ends.mp hz with rfl | rfl
  · exact h.not_gt hz'
  · exact ho.not_gt hz'

omit [NeZero r] in
private theorem nearDst (hr : 0 < (r : ℝ)) (e : J) :
    IsNear r R (e.val.1 + pointStep e.val.2) :=
  e.property.elim (isNear_add_step hr) (isNear_of_lt hr)

private theorem dist_cast (hM : IsLarge M (M * r) r R) (x : V)
    {z : Point 2} (hz : IsNear r R z) :
    dist r x (toTorus z + x) = pointLen r z := by
  rw [dist_comm, dist, add_sub_cancel_right, ← pointLen_ofTorus, ofTorus_toTorus hM hz]

section Graph

variable [Fintype (BoxBond 2 (r : ℝ) (R : ℝ))]

private theorem emb_bij (hr : 0 < (r : ℝ)) (hM : IsLarge M (M * r) r R) (x : Y) :
    Set.BijOn (boxEmb hr hM (slabOrigin r x) : J → E) (univ : Finset J) (radialBox r x R) := by
  classical
  let _ := finite_boxPoint (d := 2) hr R
  let _ := Fintype.ofFinite (BoxVertex 2 (r : ℝ) (R : ℝ))
  let ι := (boxEmb hr hM (slabOrigin r x) : J ↪ E)
  refine ⟨fun e _ ↦ mem_radialBox.mpr ?_, ι.injective.injOn, fun e he ↦ ?_⟩
  · rcases e.property with h | h
    · refine ⟨(ι e).1, mem_ends.mpr (.inl rfl), ?_⟩
      exact (dist_cast hM (slabOrigin r x) (isNear_boxBond hr e)).trans_lt h
    · refine ⟨(ι e).1 + step (ι e).2, mem_ends.mpr (.inr rfl), ?_⟩
      change dist r _ (toTorus e.val.1 + slabOrigin r x + step e.val.2) < R
      rw [← toTorus_pointStep, add_right_comm, ← toTorus_add, dist_cast hM _ (nearDst hr e)]
      exact h
  · obtain ⟨v, hv, hd⟩ := mem_radialBox.mp he
    by_contra h
    have hu := (isCollapse_box hr hM (slabOrigin r x)).inside e
      (fun z hz ↦ h ⟨z, mem_univ _, hz⟩) hv
    exact hd.not_ge (mem_far.mp hu)

/-- The spatial bonds of the box in `ℤ² × ℤ` that start at the spatial coordinate `0` and at one of
the times `0, …, r - 1`. -/
def originColumn (r R : ℕ) [NeZero r] [Fintype (BoxBond 2 (r : ℝ) (R : ℝ))] :
    Finset (BoxBond 2 (r : ℝ) (R : ℝ)) := by
  classical
  exact univ.filter fun e ↦ (∃ j : ℕ, j < r ∧ e.val.1 = (0, (j : ℤ))) ∧ e.val.2 ≠ none

omit [Fintype (BoxBond 2 (r : ℝ) (R : ℝ))] in
private theorem toVertex_add (x : Y) (j : ℕ) :
    toVertex r x j = toTorus ((0, (j : ℤ)) : Point 2) + slabOrigin r x := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp [toVertex, slabOrigin, toTorus]
  · simp [toVertex, slabOrigin, toTorus, slabTime, add_comm]

private theorem col_image (hr : 0 < (r : ℝ)) (hM : IsLarge M (M * r) r R) (hR : 1 ≤ R) (x : Y)
    (e : J) : e ∈ originColumn r R ↔ boxEmb hr hM (slabOrigin r x) e ∈ spatialColumn r x := by
  simp only [originColumn, spatialColumn, mem_filter, mem_univ, true_and]
  refine and_congr ?_ Iff.rfl
  change _ ↔ toCell r (toTorus e.val.1 + slabOrigin r x) = x
  constructor
  · rintro ⟨j, hj, hj'⟩
    rw [hj', ← toVertex_add, toCell_toVertex _ hj]
  intro hx
  let v : V := toTorus e.val.1 + slabOrigin r x
  let j := v.2.val % r
  have hj : j < r := Nat.mod_lt _ (NeZero.pos _)
  have he := toVertex_toCell (r := r) v
  change toVertex r (toCell r v) j = v at he
  change toCell r v = x at hx
  rw [hx, toVertex_add] at he
  have hz : IsNear r R ((0, (j : ℤ)) : Point 2) := by
    refine ⟨fun _ ↦ ?_, ?_⟩
    · simp only [Pi.zero_apply, Int.natAbs_zero, CharP.cast_eq_zero]
      positivity
    have hj' : (j : ℝ) < r := Nat.cast_lt.mpr hj
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    simp only [Int.natAbs_natCast]
    nlinarith
  have h := congrArg (ofTorus (M := M) (T := M * r)) (add_right_cancel
    (show (toTorus ((0, (j : ℤ)) : Point 2) : V) + slabOrigin r x =
      toTorus e.val.1 + slabOrigin r x from he))
  rw [ofTorus_toTorus hM hz, ofTorus_toTorus hM (isNear_boxBond hr e)] at h
  exact ⟨j, hj, h.symm⟩



private theorem origin_image (hr : 0 < (r : ℝ)) (hM : IsLarge M (M * r) r R) (hR : 1 ≤ R)
    (x : Y) : (originColumn r R).map (boxEmb hr hM (slabOrigin r x)) = spatialColumn r x := by
  ext e
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_map.mp h
    exact (col_image hr hM hR x e).mp he
  intro he
  have h1 := (mem_filter.mp he).2.1
  let j := e.1.2.val % r
  have hj : j < r := Nat.mod_lt _ (NeZero.pos _)
  have he' : e.1 = toTorus ((0, (j : ℤ)) : Point 2) + slabOrigin r x := by
    rw [← toVertex_add, ← h1]
    exact (toVertex_toCell e.1).symm
  have hz : pointLen r ((0, (j : ℤ)) : Point 2) < R := by
    have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
    have hj' : (j : ℝ) < r := Nat.cast_lt.mpr hj
    rw [pointLen, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hzero : (univ.sup (fun _ : Fin 2 ↦ (0 : ℕ))) = 0 := by simp
      simp only [Pi.zero_apply, Int.natAbs_zero, hzero, Nat.cast_zero]
      exact zero_lt_one.trans_le hr'
    · simpa using ((div_lt_one hr).mpr hj').trans_le hr'
  let u : J := ⟨((0, (j : ℤ)), e.2), Or.inl hz⟩
  have heu : boxEmb hr hM (slabOrigin r x) u = e := Prod.ext he'.symm rfl
  exact mem_map.mpr ⟨u, (col_image hr hM hR x u).mpr (heu.symm ▸ he), heu⟩

private abbrev NearPoint (r R : ℕ) := {z : Point 2 // IsNear r R z}

private def liftedEnds (hr : 0 < (r : ℝ)) (e : J) : Finset (NearPoint r R) := by
  classical
  exact {⟨e.val.1, isNear_boxBond hr e⟩, ⟨e.val.1 + pointStep e.val.2, nearDst hr e⟩}

omit [Fintype (BoxBond 2 (r : ℝ) (R : ℝ))] in
private theorem inj_near (hM : IsLarge M (M * r) r R) (x : Y) :
    Function.Injective (fun z : NearPoint r R ↦ (toTorus z.val : V) + slabOrigin r x) := by
  intro z w h
  have he := congrArg (ofTorus (M := M) (T := M * r)) (add_right_cancel
    (show (toTorus z.val : V) + slabOrigin r x = toTorus w.val + slabOrigin r x from h))
  rw [ofTorus_toTorus hM z.property, ofTorus_toTorus hM w.property] at he
  exact Subtype.ext he

private def boxOdds (q a b : ℝ) (e : J) : ℝ :=
  if e.val.2 = none then q * r / b else a / r

variable [DecidableEq (BoxBond 2 (r : ℝ) (R : ℝ))]
    {K : Type*} [CommGroup K] [Finite K] {q a b : ℝ}

variable [Finite (NearPoint r R)] in
private theorem free_eq (hr : 0 < (r : ℝ)) (hM : IsLarge M (M * r) r R) (hR : 1 ≤ R) (x : Y) :
    boxMean (fun e ↦ constOn K (liftedEnds (R := R) hr e)) (constOn K ∅)
      (boxOdds q a b) univ (openCount (originColumn r R)) =
    boxMean (fun e ↦ constOn K (ends e)) (constOn K ∅) (odds q a b r)
      (radialBox r x R) (openCount (spatialColumn r x)) := by
  classical
  let _ := Fintype.ofFinite (NearPoint r R)
  refine boxMean_transport (G := K) (S := liftedEnds (R := R) hr)
    (S' := ends (d := 2) (M := M) (T := M * r))
    (J' := radialBox r x R) (a := boxOdds q a b) (a' := odds q a b r)
    (f := openCount (originColumn r R)) (f' := openCount (spatialColumn r x))
    (h := boxEmb hr hM (slabOrigin r x)) (k := fun z ↦ toTorus z.val + slabOrigin r x)
    (emb_bij hr hM x) (inj_near hM x).injOn ?_ (fun _ _ ↦ rfl) ?_
  · intro e _ v
    let u : NearPoint r R := ⟨e.val.1, isNear_boxBond hr e⟩
    let w : NearPoint r R := ⟨e.val.1 + pointStep e.val.2, nearDst hr e⟩
    have hw : (toTorus w.val : V) + slabOrigin r x =
        toTorus e.val.1 + slabOrigin r x + step e.val.2 := by
      unfold w
      rw [toTorus_add, toTorus_pointStep, add_right_comm]
    rw [mem_ends]
    change v = toTorus u.val + slabOrigin r x ∨ v = toTorus e.val.1 + slabOrigin r x +
      step e.val.2 ↔ ∃ z ∈ ({u, w} : Finset (NearPoint r R)), toTorus z.val + slabOrigin r x = v
    rw [← hw]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨u, .inl rfl, rfl⟩, ⟨w, .inr rfl, rfl⟩]
    · rintro ⟨z, rfl | rfl, hz⟩
      exacts [.inl hz.symm, .inr hz.symm]
  intro O _
  rw [openCount, openCount, ← origin_image hr hM hR x, ← map_eq_image, ← map_inter, card_map]

variable [Finite (BoxVertex 2 (r : ℝ) (R : ℝ))] in
private theorem wired_eq (hr : 0 < (r : ℝ)) (hM : IsLarge M (M * r) r R) (hR : 1 ≤ R) (x : Y)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    mean (clusterWeight K (boxEnds r R) (boxOdds (r := r) (R := R) q a b) ∅)
      (openCount (originColumn r R)) =
    boxMean (fun e ↦ constOn K (ends e)) (constOn K (outerEnds (radialBox r x R)))
      (odds q a b r) (radialBox r x R) (openCount (spatialColumn r x)) := by
  classical
  let _ := Fintype.ofFinite (BoxVertex 2 (r : ℝ) (R : ℝ))
  let ι : J ↪ E := boxEmb hr hM (slabOrigin r x)
  have h1 := (isCollapse_box hr hM (slabOrigin r x)).mean_eq (G := K)
    (odds_pos hq ha hb hr) (openCount (originColumn r R))
  have he : (fun O : Finset E ↦ openCount (originColumn r R) (restrictBonds ι O)) =
      openCount (spatialColumn r x) := by
    funext O
    have hmap : (restrictBonds ι O ∩ originColumn r R).map ι =
        O ∩ spatialColumn r x := by
      rw [← origin_image hr hM hR x]
      ext e
      simp only [mem_map, mem_inter, mem_restrictBonds]
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨hz, z, hz', rfl⟩
      · rintro ⟨hz, z, hz', rfl⟩
        exact ⟨z, ⟨hz, hz'⟩, rfl⟩
    rw [openCount, openCount, ← hmap, card_map]
  rw [he, ← outerEnds_radialBox] at h1
  refine h1.symm.trans ?_
  have hloc : ∀ O, openCount (spatialColumn r x) O =
      openCount (spatialColumn r x) (O ∩ radialBox r x R) := by
    intro O
    have hsub : spatialColumn r x ⊆ radialBox r x R := by
      rw [← origin_image hr hM hR x]
      intro e he
      obtain ⟨z, -, rfl⟩ := mem_map.mp he
      exact (emb_bij hr hM x).mapsTo (mem_univ z)
    rw [openCount, openCount, inter_assoc, inter_eq_right.mpr hsub]
  have hw : ∀ e : E, 0 < odds q a b r e := odds_pos hq ha hb hr
  refine le_antisymm (mean_le_boxMean hw le_rfl ?_ (openCount_mono _) hloc)
    (boxMean_le_mean hw (openCount_mono _) hloc)
  exact fun e he ↦ constOn_anti K (fun _ hv ↦ mem_biUnion.mpr ⟨e, mem_compl.mpr he, hv⟩)

end Graph

/-- **The free and the wired rate per cell.** For given couplings, `r` and `R ≥ 1` there are numbers
`F` and `W` such that `freeRate = M³ F` and `wiredRate = M³ W` for every `M > 2 (R + 1)`. -/
theorem exists_box_rates (K : Type*) [CommGroup K] [Fintype K] {q a b : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (r : ℕ) [NeZero r] (hR : 1 ≤ R) :
    ∃ F W : ℝ, ∀ (M : ℕ) [NeZero M], 2 * (R + 1) < M →
      freeRate K M r q a b R = M ^ 3 * F ∧ wiredRate K M r q a b R = M ^ 3 * W := by
  classical
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have size (M : ℕ) (h : 2 * (R + 1) < M) : IsLarge M (M * r) r R := by
    refine ⟨by exact_mod_cast h, ?_⟩
    have hu : 2 * (R * r + 1) < M * r := by
      have := Nat.mul_lt_mul_of_pos_right h (NeZero.pos r)
      nlinarith [NeZero.pos r]
    exact_mod_cast hu
  let _ := finite_boxBond (d := 2) hr R
  let _ := finite_boxPoint (d := 2) hr R
  let _ := Fintype.ofFinite (BoxBond 2 (r : ℝ) (R : ℝ))
  let _ := Fintype.ofFinite (BoxVertex 2 (r : ℝ) (R : ℝ))
  let _ := Fintype.ofInjective _
    (inj_near (size (2 * (R + 1) + 1) (by omega)) 0)
  refine ⟨boxMean (fun e ↦ constOn K (liftedEnds (R := R) hr e)) (constOn K ∅)
      (boxOdds q a b) univ (openCount (originColumn r R)),
    mean (clusterWeight K (boxEnds r R) (boxOdds (r := r) (R := R) q a b) ∅)
      (openCount (originColumn r R)), fun M _ hM ↦ ?_⟩
  have hc : Fintype.card (Vertex 2 M M) = M ^ 3 := by simp [Vertex, ZMod.card, pow_succ]
  constructor
  · unfold freeRate
    simp_rw [← free_eq hr (size M hM) hR, sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow]
  · unfold wiredRate
    simp_rw [← wired_eq hr (size M hM) hR _ hq ha hb, sum_const, card_univ, hc, nsmul_eq_mul,
      Nat.cast_pow]

end LGT.SpaceTime

end
