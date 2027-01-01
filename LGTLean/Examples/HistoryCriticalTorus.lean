/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistorySameCoupling
import LGTLean.Examples.HistoryBadChains

/-!
# Large clusters and long bad chains on the same periodic torus

With high probability the open clusters are short or the bad chains are short. This
is the exclusion of mixed configurations in step 4 of §4 of
`docs/conjectures/large_group_quantum_transition.md`, for a cubic torus of slabs.
The estimate is exponential in the side for cutoffs proportional to it. It applies
also at coexistence and does not determine the relative weights of the two phases.
-/

open Filter Topology Finset Relation LGT.Clusters LGT.ContourField LGT.DecisionTree

noncomputable section

namespace LGT.HistoryCells

open SpaceTime AbelianPotts BadChains HomogeneousClusters

variable {G : Type*} {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- At least one open cluster and at least one chain of bad cells are long.
There is no requirement that they start at the same place. -/
def Mixed (K : ℕ) (O : Finset (TBond ℓ r)) : Prop :=
  (∃ y, Reach ends O (far (dist r) y (4 * (K + 1) + 4)) y) ∧
  ∃ z, FarBad (IsBadCell r) CellAdj cellDist z (4 * (K + 1)) O

theorem not_calm_sea_of_long [CommGroup G] [Finite G] {K : ℕ} (hK : K ≤ ℓ)
    {ω : Data G ℓ r}
    (hm : ∃ y, Reach ends (openBonds ω.2.1 ω.2.2) (far (dist r) y (4 * (K + 1) + 4)) y) :
    ¬ IsSea K (calmSet ω) := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨y, hy⟩ := hm
  have hKL := Nat.mul_le_mul_left 2 hK
  intro hs
  obtain ⟨n, j, hj, he⟩ := exists_slab y.2
  obtain ⟨b, -, hb, b', hc, hi⟩ := exists_chained (m := 4 * (K + 1))
    (τ := r) (n := 4 * (K + 1) + 4) (ω := ω) (y := y) (NeZero.pos r) (by omega)
    (Nat.mul_le_mul_right _ (by omega)) hj he hy
  have hc' : ReflTransGen (fun u v ↦ u ∉ calmSet ω ∧ v ∉ calmSet ω ∧
      ∃ z i j, InSquare z i j u ∧ InSquare z i j v) b b' := by
    refine ReflTransGen.mono ?_ _ _ hc
    rintro u v ⟨hu, hv, i, h | h⟩
    · exact ⟨hu, hv, u, i, i, .inl rfl, .inr (.inl h)⟩
    · exact ⟨hu, hv, v, i, i, .inr (.inl h), .inl rfl⟩
  obtain ⟨γ, hγ, hm, -⟩ := hs.exists_contour_of_square_chain hKL ⟨hb, b', hc', hi⟩
  exact (Nat.not_succ_le_self K) (hm.trans (hs.1 γ hγ))

set_option linter.unusedFintypeInType false in
theorem not_wild_sea_of_long [CommGroup G] [Fintype G] [DecidableEq G] {K : ℕ} (hK : K ≤ ℓ)
    {x w : ℝ} {ω : Data G ℓ r}
    (hm : ∃ z, FarBad (IsBadCell r) CellAdj cellDist z (4 * (K + 1))
      (openBonds ω.2.1 ω.2.2))
    (hω : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0) : ¬ IsSea K (wildSet ω) := by
  obtain ⟨z, hz⟩ := hm
  have hKL := Nat.mul_le_mul_left 2 hK
  intro hs
  obtain ⟨γ, hγ, hm, -⟩ :=
    hs.exists_contour_of_square_chain hKL (chain_of_farBad hω (by omega) hz)
  exact (Nat.not_succ_le_self K) (hm.trans (hs.1 γ hγ))

set_option linter.unusedFintypeInType false in
/-- An open connection is incompatible with a sea of calm cells, and a chain of
bad cells with a sea of disordered cells. -/
theorem Mixed.neither_sea [CommGroup G] [Fintype G] [DecidableEq G] {K : ℕ} (hK : K ≤ ℓ)
    {x w : ℝ} {ω : Data G ℓ r} (hm : Mixed K (openBonds ω.2.1 ω.2.2))
    (hω : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0) :
    ¬ IsSea K (calmSet ω) ∧ ¬ IsSea K (wildSet ω) := by
  exact ⟨not_calm_sea_of_long hK hm.1, not_wild_sea_of_long hK hm.2 hω⟩

variable [CommGroup G] [Fintype G] [DecidableEq G]

open scoped Classical in
theorem historyMean_mixed_le {K : ℕ} (h1 : 1 ≤ K) (hK : K ≤ ℓ)
    {x w : ℝ} (h : IsTwoPhase (law G ℓ r x w) calmSet wildSet spoiled) :
    historyMean G ℓ r x w (fun O ↦ if Mixed K O then 1 else 0) ≤
      (1 / 4) ^ (2 * ℓ) ^ 3 + 2 * (6 * ((2 * ℓ : ℕ) : ℝ) ^ 3 *
        (13122 * spoiled) ^ (K + 1) + Real.exp (-(((2 * ℓ : ℕ) : ℝ) ^ 3 / (4000 * K ^ 2)))) := by
  rw [historyMean_event]
  refine le_trans ?_ (h.neither_sea_le spoiled_bounds.1 spoiled_bounds.2.1 h1
    (Nat.mul_le_mul_left 2 hK))
  refine sum_le_sum fun ω _ ↦ ?_
  by_cases hz : law G ℓ r x w ω = 0
  · simp [Set.indicator_apply, hz]
  have hj : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 := fun h ↦ hz (by rw [law, h, zero_div])
  by_cases hm : Mixed K (openBonds ω.2.1 ω.2.2)
  · rw [Set.indicator_of_mem (show ω ∈ {ω | Mixed K (openBonds ω.2.1 ω.2.2)} from hm),
      Set.indicator_of_mem (hm.neither_sea hK hj)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | Mixed K (openBonds ω.2.1 ω.2.2)} from hm)]
    exact Set.indicator_nonneg (fun ω _ ↦ h.nonneg ω) ω


/-- The probability bound for a torus of `L³` cells. -/
def mixedBound (q L K : ℕ) : ℝ :=
  4 * (q : ℝ) ^ 3 * ((1 / 4) ^ L ^ 3 + 2 * (6 * (L : ℝ) ^ 3 *
    (13122 * spoiled) ^ (K + 1) + Real.exp (-((L : ℝ) ^ 3 / (4000 * K ^ 2)))))

def meshCoupling (r : ℕ) (b : ℝ) : ℝ := r * Real.log (1 + b / r)

theorem tendsto_meshCoupling (b : ℝ) :
    Tendsto (fun r : ℕ ↦ meshCoupling r b) atTop (𝓝 b) := by
  refine (Real.tendsto_mul_log_one_add_of_tendsto (g := fun z ↦ b / z)
    (tendsto_const_nhds.congr' ?_)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0] with z hz
  field_simp

/-- Two-phase history law and domination of the periodic cluster law at a fixed mesh. -/
def MeshControl (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (ℓ r : ℕ) [NeZero ℓ] [NeZero r] (a b : ℝ) : Prop :=
  let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
  let w := Real.exp ((r : ℝ)⁻¹ * meshCoupling r b / 4)
  IsTwoPhase (law G ℓ r x w) calmSet wildSet spoiled ∧
    ∀ f : Finset (TBond ℓ r) → ℝ, (∀ O, 0 ≤ f O) →
      mean (clusterWeight (Dual G) ends (odds (Fintype.card G) a b r) ∅) f ≤
        4 * (Fintype.card G : ℝ) ^ 3 * historyMean G ℓ r x w f

set_option maxRecDepth 3000 in
theorem IsLargeOrderFor.positive {p a : ℝ} {q : ℕ} (hG : IsLargeOrderFor q p)
    (hp : 1 ≤ p) (ha : a = p * (4 * Real.log q)) : 0 < a := by
  obtain ⟨t, ht, hq, -⟩ := hG
  have hlg : 0 < Real.log q :=
    Real.log_pos (by rw [← hq]; exact one_lt_pow₀ ht (by norm_num))
  rw [ha]
  exact mul_pos (zero_lt_one.trans_le hp) (by positivity)

theorem IsLargeOrderFor.mono {p p' : ℝ} {q : ℕ} (h : IsLargeOrderFor q p) (hle : p' ≤ p) :
    IsLargeOrderFor q p' := by
  obtain ⟨t, ht, hq, h₁, h₂⟩ := h
  have hl := Real.log_nonneg (one_le_pow₀ ht.le (n := 4))
  have hl' : 0 ≤ Real.log q := Real.log_nonneg (hq ▸ one_le_pow₀ ht.le)
  refine ⟨t, ht, hq, le_trans ?_ h₁, le_trans ?_ h₂⟩ <;> gcongr

/-- Uniform in both couplings on the interval used for integration. -/
theorem eventually_control_on {p : ℝ} (hp : 1 ≤ p)
    (hG : IsLargeOrderFor (Fintype.card G) p) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ],
      ∀ a ∈ Set.Icc (4 * Real.log (Fintype.card G)) (p * (4 * Real.log (Fintype.card G))),
      ∀ b : ℝ, a < b → b ≤ B →
      ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a b := by
  classical
  let z := 4 * Real.log (Fintype.card G)
  have hz : 0 < z := (hG.mono hp).positive le_rfl (one_mul z).symm
  have hlu : z ≤ p * z := le_mul_of_one_le_left hz.le hp
  have h0 : Tendsto (fun r : ℕ ↦ (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_mean_le_history_on G hz hlu hB,
    eventually_ge_atTop 232] with ℓ ht hℓ inst a ha0 b hb hbB
  let p' := a / z
  have hp' : 1 ≤ p' := (le_div_iff₀ hz).mpr (by simpa using ha0.1)
  have ha : a = p' * (4 * Real.log (Fintype.card G)) := (div_mul_cancel₀ _ hz.ne').symm
  have hG' := hG.mono ((div_le_iff₀ hz).mpr ha0.2)
  have hb0 := (hz.trans_le ha0.1).trans hb
  have hblim := tendsto_meshCoupling b
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (ht a ha0 b hb0 hbB)
  filter_upwards [hblim.eventually (lt_mem_nhds hb), h0.eventually (eventually_ge_atTop a),
    eventually_ge_atTop 2, eventually_gt_atTop m₀] with r hb1 hr hr2 hlarge
  intro inst'
  let b₁ := (r : ℝ) * Real.log (1 + b / r)
  let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
  let w := Real.exp ((r : ℝ)⁻¹ * b₁ / 4)
  have hw : w ^ 4 = 1 + b / r := by
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
    rw [show w = Real.exp ((r : ℝ)⁻¹ * b₁ / 4) by rfl, ← Real.exp_natCast_mul]
    rw [show ((4 : ℕ) : ℝ) * ((r : ℝ)⁻¹ * b₁ / 4) = Real.log (1 + b / r) by
      unfold b₁; push_cast; field_simp, Real.exp_log (by positivity)]
  have hx : x = a / Fintype.card G / r := by rw [div_eq_inv_mul (a / _)]
  have hp := isTwoPhase_of_large_for (ℓ := ℓ) (r := r) hp' hG' hℓ (ha ▸ hr) hr2
    (b₁ := b₁) (ha ▸ hb1.le)
  rw [← ha] at hp
  refine ⟨hp, ?_⟩
  intro f hf
  have hcmp : mean (clusterWeight (Dual G) ends (odds (Fintype.card G) a b r) ∅) f ≤
      4 * (Fintype.card G : ℝ) ^ 3 * historyMean G ℓ r x w f := by
    cases r with
    | zero => omega
    | succ m =>
      have h := hm₀ m (by omega) x w
        (by simpa only [Nat.cast_succ] using hx)
        (by simpa only [Nat.cast_succ] using hw) (Real.exp_pos _) f
        hf
      simpa only [Nat.cast_succ] using h
  exact hcmp

/-- Uniform in the magnetic coupling before the time mesh is chosen. -/
theorem eventually_control {p : ℝ} (hp : 1 ≤ p)
    (hG : IsLargeOrderFor (Fintype.card G) p) {a B : ℝ}
    (ha : a = p * (4 * Real.log (Fintype.card G))) (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ b : ℝ, a < b → b ≤ B →
      ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a b := by
  have hz : 0 < 4 * Real.log (Fintype.card G) :=
    (hG.mono hp).positive le_rfl (one_mul _).symm
  filter_upwards [eventually_control_on hp hG hB] with ℓ h inst
  exact h a ⟨ha ▸ le_mul_of_one_le_left hz.le hp, ha.le⟩

omit [DecidableEq G] in
open scoped Classical in
/-- **Exclusion of mixed configurations on the periodic torus.** One unit of time has
electric coupling `p * (4 log q)`, and the magnetic coupling can be any fixed larger number.
The time discretization is taken fine at fixed spatial size, before the latter grows. -/
theorem eventually_mixed_le_for {p : ℝ} (hp : 1 ≤ p)
    (hG : IsLargeOrderFor (Fintype.card G) p) {a b : ℝ}
    (ha : a = p * (4 * Real.log (Fintype.card G))) (hb : a < b) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ K, 1 ≤ K → K ≤ ℓ →
      SpaceTime.prob (Dual G) (Fintype.card G) a b r (Mixed (ℓ := ℓ) (r := r) K) ≤
        mixedBound (Fintype.card G) (2 * ℓ) K := by
  classical
  have ha0 := hG.positive hp ha
  filter_upwards [eventually_control hp hG ha (ha0.trans hb)] with ℓ hℓ inst
  filter_upwards [hℓ b hb le_rfl] with r hr inst' K hK hKℓ
  exact (hr.2 (fun O ↦ if Mixed K O then 1 else 0) (fun O ↦ by split <;> norm_num)).trans
    (mul_le_mul_of_nonneg_left (historyMean_mixed_le hK hKℓ hr.1) (by positivity))

omit [DecidableEq G] in
open scoped Classical in
/-- **Exclusion of mixed configurations on the periodic torus.** One unit of time has
electric coupling `4 log q`, and the magnetic coupling can be any fixed larger number.
The time discretization is taken fine at fixed spatial size, before the latter grows. -/
theorem eventually_mixed_le (hG : IsLargeOrder (Fintype.card G)) {a b : ℝ}
    (ha : a = 4 * Real.log (Fintype.card G)) (hb : a < b) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ K, 1 ≤ K → K ≤ ℓ →
      SpaceTime.prob (Dual G) (Fintype.card G) a b r (Mixed (ℓ := ℓ) (r := r) K) ≤
        mixedBound (Fintype.card G) (2 * ℓ) K := by
  have hp : IsLargeOrderFor (Fintype.card G) 1 := by
    simpa only [IsLargeOrderFor, IsLargeOrder, one_mul] using hG
  exact eventually_mixed_le_for le_rfl hp (by simpa only [one_mul] using ha) hb

/-- A range of cutoffs allows a common box for resampling and exploration. -/
theorem eventually_mixedBound_le_range (q : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ K, L / 128 ≤ K → K ≤ L / 32 →
      mixedBound q L K ≤ Real.exp (-(L : ℝ) / 64) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (Real.exp_pos (-(1 / 64))).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul (4 * (q : ℝ) ^ 3 * 15)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 128] with L hp hL
  intro K hK₁ hK₂
  have hK : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 := zero_lt_one.trans_le hL1
  have hL3 : 1 ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  have he : 1 / 4 ≤ Real.exp (-1) := by
    have hh := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  let d := Real.exp (-(L : ℝ) / 32)
  have h1 : (1 / 4 : ℝ) ^ L ^ 3 ≤ d := by
    refine le_trans (pow_le_pow_left₀ (by norm_num) he _) ?_
    unfold d
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_pow]
    linarith [le_self_pow₀ hL1 (by decide : 3 ≠ 0)]
  have he2 : 1 / 16 ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    exact (by norm_num : (1 : ℝ) / 16 ≤ 1 / 4 * (1 / 4)).trans
      (mul_le_mul he he (by norm_num) (Real.exp_pos _).le)
  have he4 : 1 / 192000 ≤ Real.exp (-4) := by
    rw [show (-4 : ℝ) = -2 + -2 by norm_num, Real.exp_add]
    exact (by norm_num : (1 : ℝ) / 192000 ≤ 1 / 16 * (1 / 16)).trans
      (mul_le_mul he2 he2 (by norm_num) (Real.exp_pos _).le)
  have h2 : (13122 * spoiled) ^ (K + 1) ≤ d := by
    refine le_trans (pow_le_pow_left₀ (by have := spoiled_bounds.1; positivity)
      (spoiled_bounds.2.1.trans he4) _) ?_
    unfold d
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have h : (L : ℝ) ≤ 128 * (↑(K + 1) : ℝ) := by
      exact_mod_cast (show L ≤ 128 * (K + 1) by omega)
    linarith
  have h3 : Real.exp (-((L : ℝ) ^ 3 / (4000 * (K : ℝ) ^ 2))) ≤ d := by
    have h : (32 : ℝ) * K ≤ L := by
      exact_mod_cast (show 32 * K ≤ L by omega)
    have h' := pow_le_pow_left₀ (by positivity) h 2
    unfold d
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h' hL0.le]
  have hd : 0 < d := Real.exp_pos _
  have h4 : mixedBound q L K ≤ 4 * (q : ℝ) ^ 3 * (15 * L ^ 3 * d) := by
    unfold mixedBound
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [h1, h3, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (L : ℝ) ^ 3),
      mul_le_mul_of_nonneg_right hL3 hd.le]
  change 4 * (q : ℝ) ^ 3 * 15 * ((L : ℝ) ^ 3 * Real.exp (-(1 / 64)) ^ L) < 1 at hp
  rw [← Real.exp_natCast_mul, show (L : ℝ) * -(1 / 64) = -L / 64 by ring] at hp
  have h5 : d = Real.exp (-(L : ℝ) / 64) * Real.exp (-(L : ℝ) / 64) := by
    unfold d
    rw [← Real.exp_add]; congr 1; ring
  refine h4.trans ?_
  rw [h5]
  linarith only [mul_le_mul_of_nonneg_right hp.le (Real.exp_pos (-(L : ℝ) / 64)).le]

/-- With cutoff `⌊L/32⌋`, the polynomial prefactor can be absorbed at fixed group order. -/
theorem eventually_mixedBound_le (q : ℕ) :
    ∀ᶠ L : ℕ in atTop, mixedBound q L (L / 32) ≤ Real.exp (-(L : ℝ) / 64) := by
  filter_upwards [eventually_mixedBound_le_range q] with L hL
  exact hL _ (by omega) le_rfl

end LGT.HistoryCells

end
