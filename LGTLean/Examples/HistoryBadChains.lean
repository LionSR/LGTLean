/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryDecay
import LGTLean.Net.ContourSquares
import LGTLean.Net.SpaceTimeBadDecay

/-!
# Bad chains of the dual clusters below the corner

Let `G` be a finite abelian group of large order.

* `LGT.HistoryCells.isOpenCell_of_wild`: **a disordered cell of the histories is an open cell of the
  clusters** (`LGT.SpaceTime.IsOpenCell`): no plaquette is flat, so there is no mark, and all links
  have a cut.
* `LGT.HistoryCells.mean_cluster_le_history`: the random clusters have more open bonds than the
  histories at the same couplings: decreasing events are less probable.
* `LGT.HistoryCells.eventually_torusBadProb_le`, `LGT.HistoryCells.smallOnTori_of_slope`: if the
  pressure has a slope of at most `1/4` after the coupling, long bad chains are improbable on large
  tori, since the disordered cells are a sea (`LGT.ContourField.IsTwoPhase.square_chain_le`). The
  bound does not depend on the coupling.
* `LGT.HistoryCells.badDecays_of_slope`: **then bad chains decay exponentially with a free
  boundary** at all couplings below, uniformly in the number of the time steps
  (`LGT.SpaceTime.BadDecays`). The unit of time is that of a slab, in which the electric coupling is
  `4 log |G|`.
-/

open Finset Function Filter Topology LGT.Clusters LGT.ContourField LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HistoryCells

open GroupElement TorusDensity HomogeneousClusters SpaceTime AbelianPotts RandomCluster BadChains

/-! ### Disordered cells are open -/

section Cells

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The cell in the coordinates of the contours. -/
def toCube (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ)) : TorusSite 3 (2 * ℓ) := cellAt y.1 y.2

theorem slabTime_eq (n : ZMod (2 * ℓ)) (j : ℕ) :
    slabTime r n j = slabStart ℓ r n + (j : ZMod (2 * ℓ * r)) := by
  have h1 := slabStart_natCast (ℓ := ℓ) (r := r) n.val
  rw [ZMod.natCast_zmod_val] at h1
  rw [h1, slabTime]
  push_cast
  ring

/-- **A disordered cell is open.** -/
theorem isOpenCell_of_wild {x w : ℝ} {ω : Data G ℓ r} (h : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0)
    {y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ)} (hy : toCube y ∈ wildSet ω) :
    IsOpenCell r y (openBonds ω.2.1 ω.2.2) := by
  have hb : IsDisordered r (toCube y 0, toCube y 1) (slice ω.1 (toCube y 2)) := hy
  refine ⟨fun j hj ↦ mem_openBonds.2 fun hM ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · refine hb.2 (j + 1) hj ?_
    have h1 := (of_jointWeight_ne_zero h).1 _ hM
    dsimp only at h1
    rw [slabTime_eq, conf_slab] at h1
    exact h1
  · obtain ⟨j, hj, h1⟩ := exists_cut h hb (dualLink_mem y.1 y.2 i).1
    refine ⟨j, hj, mem_openBonds.2 ?_⟩
    change (dualLink y.1 i, slabTime r y.2 j) ∈ ω.2.1
    rw [slabTime_eq]
    exact h1
  · have h0 := (dualLink_mem (y.1 - Pi.single i 1) y.2 i).2
    rw [sub_add_cancel] at h0
    obtain ⟨j, hj, h1⟩ := exists_cut h hb h0
    refine ⟨j, hj, mem_openBonds.2 ?_⟩
    change (dualLink (y.1 - Pi.single i 1) i, slabTime r y.2 j) ∈ ω.2.1
    rw [slabTime_eq]
    exact h1

/-- The direction in the coordinates of the contours. -/
def cubeDir : Option (Fin 2) → Fin 3
  | none => 2
  | some i => Fin.castSucc i

theorem toCube_add_step (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ)) (k : Option (Fin 2)) :
    toCube (y + step k) = toCube y + torusUnit (cubeDir k) := by
  funext c
  cases k with
  | none => fin_cases c <;> simp [toCube, cellAt, step, torusUnit, cubeDir]
  | some i => fin_cases i <;> fin_cases c <;> simp [toCube, cellAt, step, torusUnit, cubeDir]

theorem inSquare_toCube {z x : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ)} {k l : Option (Fin 2)}
    (h : x = z ∨ x = z + step k ∨ x = z + step l ∨ x = z + step k + step l) :
    InSquare (toCube z) (cubeDir k) (cubeDir l) (toCube x) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl (toCube_add_step z k))
  · exact .inr (.inr (.inl (toCube_add_step z l)))
  · exact .inr (.inr (.inr (by rw [toCube_add_step, toCube_add_step])))

/-- **A bad chain is a chain of cells that are not disordered.** -/
theorem chain_of_farBad {x w : ℝ} {ω : Data G ℓ r} (h : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0)
    {y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ)} {n : ℕ} (hn : 1 ≤ n)
    (hf : FarBad (IsBadCell r) CellAdj cellDist y n (openBonds ω.2.1 ω.2.2)) :
    toCube y ∉ wildSet ω ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∉ wildSet ω ∧ y ∉ wildSet ω ∧ ∃ z i j, InSquare z i j x ∧ InSquare z i j y)
        (toCube y) b' ∧ ∃ i, n ≤ (b' i - toCube y i).valMinAbs.natAbs := by
  obtain ⟨z, hz, hch⟩ := hf.resolve_left (by omega)
  have hbad : ∀ u, IsBadCell r u (openBonds ω.2.1 ω.2.2) → toCube u ∉ wildSet ω :=
    fun u hu hw ↦ hu (isOpenCell_of_wild h hw)
  have key : ∀ u, BadReach (Near (IsBadCell r) cellDist y n) CellAdj (openBonds ω.2.1 ω.2.2) {y} u →
      toCube y ∉ wildSet ω ∧ Relation.ReflTransGen
        (fun x y ↦ x ∉ wildSet ω ∧ y ∉ wildSet ω ∧ ∃ z i j, InSquare z i j x ∧ InSquare z i j y)
          (toCube y) (toCube u) := fun u hu ↦ by
    induction hu with
    | start hx hB =>
      rw [Set.mem_singleton_iff.1 hx] at hB ⊢
      exact ⟨hbad _ hB.2, .refl⟩
    | step hu ha hB ih =>
      obtain ⟨c, k, l, -, h1, h2⟩ := ha
      exact ⟨ih.1, ih.2.tail ⟨hbad _ hu.bad.2, hbad _ hB.2, toCube c, cubeDir k, cubeDir l,
        inSquare_toCube h1, inSquare_toCube h2⟩⟩
  obtain ⟨h1, h2⟩ := key z hch
  refine ⟨h1, toCube z, h2, ?_⟩
  by_contra! h3
  have h4 : cellDist y z ≤ n - 1 := cellDist_le_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · omega
  · have h5 := h3 (Fin.castSucc i)
    rw [natAbs_valMinAbs_sub_comm] at h5
    refine Nat.le_sub_one_of_lt (lt_of_le_of_lt (le_of_eq ?_) h5)
    fin_cases i <;> rfl
  · have h5 := h3 2
    rw [natAbs_valMinAbs_sub_comm] at h5
    exact Nat.le_sub_one_of_lt h5

end Cells

/-! ### The random clusters and the histories -/

section Compare

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

open scoped Classical in
theorem historyMean_event (x w : ℝ) (P : Finset (TBond ℓ r) → Prop) :
    historyMean G ℓ r x w (fun O ↦ if P O then 1 else 0) =
      eventWeight (law G ℓ r x w) {ω | P (openBonds ω.2.1 ω.2.2)} := by
  rw [historyMean, eventWeight_law]
  congr 1
  refine sum_congr rfl fun g _ ↦ sum_congr rfl fun K _ ↦ sum_congr rfl fun M _ ↦ ?_
  by_cases h : P (openBonds K M)
  · rw [ite_eq_left h, one_mul]
    exact (ite_eq_left h).symm
  · rw [ite_eq_right h, zero_mul]
    exact (ite_eq_right h).symm

/-- **Decreasing functions have smaller means for the random clusters** than for the histories. -/
theorem mean_cluster_le_history {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hτ : 0 < τ)
    {t x w : ℝ} (hx : x = α * Real.exp t / (Fintype.card G * τ))
    (hw : w ^ 4 = 1 + β * Real.exp (-t) / τ) {f : Finset (TBond ℓ r) → ℝ} (hf : Antitone f) :
    mean (clusterWeight (Dual G) ends (odds (Fintype.card G) (α * Real.exp t)
      (β * Real.exp (-t)) τ) ∅) f ≤ historyMean G ℓ r x w f := by
  classical
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hτr : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have hx0 : 0 < x := by rw [hx]; positivity
  set a := odds (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r) (Fintype.card G) (α * Real.exp t)
    (β * Real.exp (-t)) τ with ha
  have ha0 : ∀ e, 0 < a e :=
    odds_pos hq0 (mul_pos hα (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _)) hτr
  have hclosed : closedOdds x w = fun e : TBond ℓ r ↦ Fintype.card G / a e := by
    funext e
    have := Real.exp_pos t
    have := Real.exp_pos (-t)
    rw [closedOdds, ha, odds]
    split_ifs
    · rw [hw]
      field_simp
      ring
    · rw [hx]
      field_simp
  have h1 : ∀ e : TBond ℓ r, 0 < (Fintype.card G : ℝ) / a e := fun e ↦ div_pos hq0 (ha0 e)
  rw [mean_clusterWeight_eq ha0, historyMean_eq hx0, hclosed]
  exact RandomCluster.mean_le_mean (K := vanish G) h1
    (range_historyCycle_le (G := G) (ℓ := ℓ) (r := r)) (f := fun η ↦ f ηᶜ)
      fun η η' hη ↦ hf (compl_subset_compl.2 hη)

variable {α β t₀ b b' s : ℝ} {l l' : ℕ → ℝ}

/-- **Below the corner long bad chains are improbable on large tori**, with a bound that does not
depend on the couplings. A slab is a unit of time. -/
theorem eventually_torusBadProb_le (hG : IsLargeOrder (Fintype.card G)) (hα : 0 < α) (hβ : 0 < β)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l' L - l L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b < b')
    (hsb : s ≤ 1 / 4 * (b' - b)) (hab : 4 * Real.log (Fintype.card G) ≤ b - (b' - b) / 2)
    (hunit : α * Real.exp t₀ = 4 * Real.log (Fintype.card G))
    (hlo : b - (b' - b) / 2 < β * Real.exp (-t₀)) (hhi : β * Real.exp (-t₀) < b) (m : ℕ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∀ y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ),
        torusBadProb (Dual G) 2 (2 * ℓ) (2 * ℓ) r (Fintype.card G) α β t₀ (4 * (m + 1)) y ≤
          750 * (1 / 24000) ^ (m + 1) + η := by
  classical
  have hlg := hG.log_pos
  set lg := Real.log (Fintype.card G) with hlgd
  have hA : 0 < 4 * lg := by linarith
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨hv0, hw0, hw1⟩ := spoiled_bounds
  have hη2 : 0 < η / 2 := by positivity
  -- the size of the torus
  have herr := (tendsto_error (w := 13122 * spoiled) (by positivity) (by linarith)).comp
    tendsto_two_mul
  filter_upwards [eventually_high hA hl hl' hs hb hsb hη2, herr.eventually (gt_mem_nhds hη2),
    eventually_ge_atTop 232] with ℓ hhigh herr hℓ _
  -- the number of the steps
  have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hblim : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (1 + β * Real.exp (-t₀) / (k : ℝ))) atTop
      (𝓝 (β * Real.exp (-t₀))) := by
    refine (Real.tendsto_mul_log_one_add_of_tendsto (g := fun z ↦ β * Real.exp (-t₀) / z)
      (tendsto_const_nhds.congr' ?_)).comp h0
    filter_upwards [eventually_gt_atTop 0] with z hz
    field_simp
  filter_upwards [hhigh, hblim.eventually (lt_mem_nhds hlo),
    hblim.eventually (gt_mem_nhds hhi), h0.eventually (eventually_ge_atTop (4 * lg)),
    eventually_ge_atTop 2] with r hp1 hb1 hb2 hp2 hp3 _ y
  have hrr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (NeZero.pos r)
  set b₁ := (r : ℝ) * Real.log (1 + β * Real.exp (-t₀) / (r : ℝ)) with hb₁
  set x := (r : ℝ)⁻¹ * (4 * lg / Fintype.card G) with hxd
  set w := Real.exp ((r : ℝ)⁻¹ * b₁ / 4) with hwd
  have hx0 : 0 < x := by positivity
  have hb₁0 : 0 ≤ b₁ := by linarith
  have hw1' : 1 ≤ w := Real.one_le_exp (by positivity)
  have hx : x = α * Real.exp t₀ / (Fintype.card G * r) := by
    rw [hunit, hxd]
    field_simp
  have hw : w ^ 4 = 1 + β * Real.exp (-t₀) / r := by
    have h1 : 0 < 1 + β * Real.exp (-t₀) / r := by have := Real.exp_pos (-t₀); positivity
    rw [hwd, ← Real.exp_natCast_mul, hb₁]
    have h2 : ((4 : ℕ) : ℝ) * ((r : ℝ)⁻¹ * (r * Real.log (1 + β * Real.exp (-t₀) / r)) / 4) =
        Real.log (1 + β * Real.exp (-t₀) / r) := by
      push_cast
      field_simp
    rw [h2, Real.exp_log h1]
  have hph := (isTwoPhase_of_large (ℓ := ℓ) (r := r) hG (by omega) hp2 hp3
    (hab.trans hb1.le)).symm
  have hK1 : 2 ≤ (2 * ℓ).sqrt := Nat.le_sqrt.2 (by omega)
  have hK2 : 2 * (2 * ℓ).sqrt ≤ 2 * ℓ :=
    (Nat.mul_le_mul_right _ hK1).trans (Nat.sqrt_le _)
  have hcalm : eventWeight (law G ℓ r x w)
      {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (calmSet ω)} ≤ η / 2 :=
    calm_le hx0 (hp1 b₁ hb2.le hb1.le) hw1'
  have hchain := hph.square_chain_le hv0 hw0 (by omega) hK2 (toCube y) (m + 1)
  rw [hw1] at hchain
  simp only [Function.comp_apply] at herr
  -- the event
  set P : Finset (TBond ℓ r) → Prop := fun O ↦
    FarBad (IsBadCell r) CellAdj cellDist y (4 * (m + 1)) O with hP
  have hanti : Antitone fun O : Finset (TBond ℓ r) ↦ if P O then (1 : ℝ) else 0 := fun O O' h ↦ by
    beta_reduce
    by_cases h1 : P O'
    · rw [ite_eq_left h1, ite_eq_left (show P O from
        FarBad.anti (isSystem_cells 2 (2 * ℓ) (2 * ℓ) r).bad_anti h h1)]
    · rw [ite_eq_right h1]
      split_ifs <;> norm_num
  have h1 := mean_cluster_le_history (G := G) (ℓ := ℓ) (r := r) hα hβ (NeZero.pos r) hx hw hanti
  rw [historyMean_event] at h1
  have h2 : eventWeight (law G ℓ r x w) {ω | P (openBonds ω.2.1 ω.2.2)} ≤
      eventWeight (law G ℓ r x w) {ω | toCube y ∉ wildSet ω ∧ ∃ b', Relation.ReflTransGen
        (fun x y ↦ x ∉ wildSet ω ∧ y ∉ wildSet ω ∧ ∃ z i j, InSquare z i j x ∧ InSquare z i j y)
          (toCube y) b' ∧ ∃ i, 4 * (m + 1) ≤ (b' i - toCube y i).valMinAbs.natAbs} := by
    refine sum_le_sum fun ω _ ↦ ?_
    by_cases hz : law G ℓ r x w ω = 0
    · simp [Set.indicator_apply, hz]
    have hj : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 := fun h ↦ hz (by rw [law, h, zero_div])
    have h0 := law_nonneg (G := G) (ℓ := ℓ) (r := r) hx0.le hw1'
    by_cases hω : P (openBonds ω.2.1 ω.2.2)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | P (openBonds ω.2.1 ω.2.2)} from hω),
        Set.indicator_of_mem (chain_of_farBad hj (by omega) hω)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | P (openBonds ω.2.1 ω.2.2)} from hω)]
      exact Set.indicator_nonneg (fun ω _ ↦ h0 ω) ω
  have h3 : torusBadProb (Dual G) 2 (2 * ℓ) (2 * ℓ) r (Fintype.card G) α β t₀ (4 * (m + 1)) y =
      mean (clusterWeight (Dual G) ends (odds (Fintype.card G) (α * Real.exp t₀)
        (β * Real.exp (-t₀)) r) ∅) fun O ↦ if P O then 1 else 0 := by
    rw [torusBadProb, clusterWeight, odds_eq_expOdds]
  rw [h3]
  linarith

/-- **Below the corner long bad chains are improbable on large tori.** A slab is a unit of time. -/
theorem smallOnTori_of_slope (hG : IsLargeOrder (Fintype.card G)) (hα : 0 < α) (hβ : 0 < β)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l' L - l L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b < b')
    (hsb : s ≤ 1 / 4 * (b' - b)) (hab : 4 * Real.log (Fintype.card G) ≤ b - (b' - b) / 2)
    (hunit : α * Real.exp t₀ = 4 * Real.log (Fintype.card G))
    (hlo : b - (b' - b) / 2 < β * Real.exp (-t₀)) (hhi : β * Real.exp (-t₀) < b) :
    SmallOnTori (Dual G) 2 (Fintype.card G) α β t₀ := by
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 750 * (1 / 24000 : ℝ) ^ (m + 1) < ε / 2 := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 24000 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 750
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨4 * (m + 1), fun A R hA0 ↦ ?_⟩
  have hmul : Tendsto (fun p : ℕ ↦ A * p) atTop atTop :=
    tendsto_id.const_mul_atTop' hA0
  obtain ⟨p, ⟨h1, hℓ⟩, hp⟩ := ((hmul.eventually ((eventually_torusBadProb_le hG hα hβ hl hl' hs hb
    hsb hab hunit hlo hhi m (half_pos hε)).and (eventually_ge_atTop (R + 1)))).and
      (eventually_ge_atTop 1)).exists
  have : NeZero (A * p) := ⟨by omega⟩
  refine ⟨2 * (A * p), 2 * p, inferInstance, by ring, by omega, ?_⟩
  exact ((tendsto_add_atTop_nat 1).eventually h1).mono fun k hk y ↦ by linarith [hk y]

/-- **Below the corner bad chains decay exponentially with a free boundary.** -/
theorem badDecays_of_slope (hG : IsLargeOrder (Fintype.card G)) (hα : 0 < α) (hβ : 0 < β)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l' L - l L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b < b')
    (hsb : s ≤ 1 / 4 * (b' - b)) (hab : 4 * Real.log (Fintype.card G) ≤ b - (b' - b) / 2)
    (hunit : α * Real.exp t₀ = 4 * Real.log (Fintype.card G))
    (hlo : b - (b' - b) / 2 < β * Real.exp (-t₀)) (hhi : β * Real.exp (-t₀) < b) {t : ℝ}
    (ht : t₀ < t) : BadDecays (Dual G) 2 (Fintype.card G) α β t :=
  badDecays_of_torus (Nat.cast_pos.2 Fintype.card_pos) hα hβ ht
    (smallOnTori_of_slope hG hα hβ hl hl' hs hb hsb hab hunit hlo hhi)

end Compare

end LGT.HistoryCells

end
