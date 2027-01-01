/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryConnections
import LGTLean.Examples.HistoryTilt
import LGTLean.Net.SpaceTimeFree

/-!
# Decay and long connections on the two sides of the corner

Let `G` be a finite abelian group of large order (`LGT.HistoryCells.IsLargeOrder`, true for all
large numbers by `LGT.HistoryCells.eventually_isLargeOrder`). The electric coupling of a slab is
`4 log |G|`.

* `LGT.HistoryCells.isTwoPhase_of_large`: the calm and the disordered cells are two phases with a
  small number `v`, at all magnetic couplings of at least `4 log |G|`. This holds for every finite
  group of large order.
* `LGT.HistoryCells.decays_of_slope`: **the random clusters decay exponentially**
  (`LGT.SpaceTime.Decays`, for infinitely many numbers of time steps) if the pressure has a slope of
  at least `3/4` before the coupling.
* `LGT.HistoryCells.not_decays_of_slope`: **they do not decay** if it has a slope of at most `1/4`
  after the coupling.

In both the magnetic couplings are at least `4 log |G|`, and the coupling of the clusters lies in a
small window behind (or before) the interval where the slope is known.

*Proof.* In the first case the disordered cells do not have the part `3/4` of the cells
(`LGTLean/Examples/HistoryTilt.lean`), so the calm cells are a sea and chains outside of them are
short (`LGT.ContourField.IsTwoPhase.chain_le`). This is a statement on the law of the histories; the
random clusters have all cycles and not only those of the histories, and
`LGT.HistoryCells.freeProb_le_of_history` compares the two at couplings that differ a little. In the
second case the disordered cells are the sea, and a given cell belongs to a large component of them
(`LGT.ContourField.IsTwoPhase.not_joined_le`). Here the comparison is a monotonicity,
`LGT.HistoryCells.historyProb_le_freeProb`.

The first section, on the namespace `LGT.SpaceTime`, belongs with
`LGTLean/Net/SpaceTimeFree.lean`.
-/

open Finset Function Filter Topology LGT.Clusters LGT.ContourField LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

open HomogeneousClusters

variable {G : Type*} [CommGroup G] [Finite G] {d : ℕ} {q α β : ℝ}

/-- A wired boundary makes connections more probable. -/
theorem freeProb_le_curveProb (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {τ : ℝ} (hτ : 0 < τ)
    (M T : ℕ) [NeZero M] [NeZero T] (n : ℕ) (t : ℝ) :
    freeProb G d M T q α β τ n t ≤ curveProb G d M T q α β τ n t := by
  classical
  exact HomogeneousClusters.mean_le_mean (G := G) (S := ends)
    (odds_pos hq (mul_pos hα (Real.exp_pos t)) (mul_pos hβ (Real.exp_pos (-t))) hτ)
      (empty_subset (far (dist τ) (0 : Vertex d M T) (2 * n)))
        (reach_nonneg (S := ends) (far (dist τ) (0 : Vertex d M T) n) 0) (monotone_reach _ _)

/-- **Long connections without a wired boundary exclude decay.** -/
theorem not_decays_of_freeProb (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {κ t : ℝ} (hκ : 0 < κ)
    (H : ∀ n : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (M T : ℕ) (_ : NeZero M) (_ : NeZero T),
      IsLarge M T ((m : ℝ) + 1) (2 * n : ℕ) ∧ κ ≤ freeProb G d M T q α β (m + 1) n t) :
    ¬ Decays G d q α β t := by
  rintro ⟨c, hc, h⟩
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(c * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hκ)).exists
  obtain ⟨m, hm, M, T, _, _, hL, h2⟩ := (h.and_eventually (H n)).exists
  have h3 := freeProb_le_curveProb (G := G) (d := d) hq hα hβ (by positivity : (0 : ℝ) < m + 1)
    M T n t
  linarith [hm n M T hL]

end LGT.SpaceTime

namespace LGT.HistoryCells

open GroupElement TorusDensity HomogeneousClusters SpaceTime AbelianPotts RandomCluster

/-! ### The constants -/

/-- The number `v` of `LGT.ContourField.IsTwoPhase`. The probability that a cell is outside of the
two phases is at most its sixth power. -/
def spoiled : ℝ := 1 / (13122 * 192000)

/-- The four conditions for slabs with electric coupling `p * (4 log q)`. -/
def IsLargeOrderFor (q : ℕ) (p : ℝ) : Prop := ∃ t : ℝ, 1 < t ∧ t ^ 224 = q ∧
  p * 4928 * Real.log (t ^ 4) ≤ t ^ 4 ∧
    24 / t + 4 * √(p * (4 * Real.log q) / q) + (q : ℝ)⁻¹ ≤ spoiled ^ 6

theorem eventually_isLargeOrderFor {p : ℝ} (hp : 0 < p) :
    ∀ᶠ q : ℕ in atTop, IsLargeOrderFor q p := by
  have hcast : Tendsto (fun q : ℕ ↦ (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 / 224 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hcast
  have h1 : Tendsto (fun s : ℝ ↦ Real.log s / s) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun q : ℕ ↦ 24 / (q : ℝ) ^ (1 / 224 : ℝ) + 4 * √(p * (4 * Real.log q) / q) +
      (q : ℝ)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun q : ℕ ↦ p * (4 * Real.log q) / (q : ℝ)) atTop (𝓝 0) := by
      have := ((h1.comp hcast).const_mul (p * 4))
      rw [mul_zero] at this
      exact this.congr fun q ↦ by simp only [Function.comp_apply]; ring
    have h4 := ((tendsto_const_nhds (x := (24 : ℝ))).div_atTop ht).add
      ((h3.sqrt).const_mul 4) |>.add hcast.inv_tendsto_atTop
    simpa using h4
  have h5 : ∀ᶠ q : ℕ in atTop, Real.log (((q : ℝ) ^ (1 / 224 : ℝ)) ^ 4) /
      ((q : ℝ) ^ (1 / 224 : ℝ)) ^ 4 < 1 / (p * 4928) :=
    (h1.comp ((tendsto_pow_atTop four_ne_zero).comp ht)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [ht.eventually (eventually_gt_atTop 1), h5,
    h2.eventually (gt_mem_nhds (show 0 < spoiled ^ 6 by rw [spoiled]; positivity))] with q h6 h7 h8
  refine ⟨(q : ℝ) ^ (1 / 224 : ℝ), h6, ?_, ?_, h8.le⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  · rw [div_lt_iff₀ (by positivity)] at h7
    field_simp at h7
    nlinarith

/-- **The order of the group is large**: the four conditions of the proof. -/
def IsLargeOrder (q : ℕ) : Prop := ∃ t : ℝ, 1 < t ∧ t ^ 224 = q ∧
  4928 * Real.log (t ^ 4) ≤ t ^ 4 ∧
    24 / t + 4 * √(4 * Real.log q / q) + (q : ℝ)⁻¹ ≤ spoiled ^ 6

theorem eventually_isLargeOrder : ∀ᶠ q : ℕ in atTop, IsLargeOrder q := by
  simpa only [IsLargeOrderFor, IsLargeOrder, one_mul] using eventually_isLargeOrderFor one_pos

/-! ### The two phases for a large group -/

section Phases

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

set_option maxRecDepth 3000 in
theorem IsLargeOrder.log_pos (hG : IsLargeOrder (Fintype.card G)) :
    0 < Real.log (Fintype.card G) := by
  obtain ⟨t, ht, hq, -⟩ := hG
  exact Real.log_pos ((one_lt_pow₀ ht (n := 224) (by decide)).trans_eq hq)

set_option maxRecDepth 3000 in
/-- **The calm and the disordered cells are two phases**, for a group of large order. The electric
coupling of a slab is `4 log |G|`, and the magnetic one is `b₁ ≥ 4 log |G|`. -/
theorem isTwoPhase_of_large_for {p : ℝ} (hp : 1 ≤ p)
    (hG : IsLargeOrderFor (Fintype.card G) p) (hℓ : 232 ≤ ℓ)
    (hr : p * (4 * Real.log (Fintype.card G)) ≤ r) (hr2 : 2 ≤ r) {b₁ : ℝ}
    (hb : p * (4 * Real.log (Fintype.card G)) ≤ b₁) :
    IsTwoPhase (law G ℓ r ((r : ℝ)⁻¹ * (p * (4 * Real.log (Fintype.card G)) / Fintype.card G))
      (Real.exp ((r : ℝ)⁻¹ * b₁ / 4))) calmSet wildSet spoiled := by
  obtain ⟨t, ht, hq, hlog, hv⟩ := hG
  have hp0 := zero_lt_one.trans_le hp
  have hlg : 0 < Real.log (Fintype.card G) :=
    Real.log_pos ((one_lt_pow₀ ht (n := 224) (by decide)).trans_eq hq)
  have hb' : 4 * Real.log (Fintype.card G) ≤ b₁ :=
    (le_mul_of_one_le_left (by positivity) hp).trans hb
  set q : ℝ := (Fintype.card G : ℝ) with hqd
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have ht0 : 0 < t := one_pos.trans ht
  have hx : 0 ≤ (r : ℝ)⁻¹ * (p * (4 * Real.log q) / q) := by positivity
  have hrx : r * ((r : ℝ)⁻¹ * (p * (4 * Real.log q) / q)) = p * (4 * Real.log q) / q := by
    rw [mul_inv_cancel_left₀ hr0.ne']
  have hsmall : spoiled ^ 6 ≤ 1 := pow_le_one₀ (by rw [spoiled]; positivity)
    (by rw [spoiled]; norm_num)
  have h4 : p * (4 * Real.log q) / q ≤ 1 := by
    have h5 : 4 * √(p * (4 * Real.log q) / q) ≤ 1 := by
      have : 0 ≤ 24 / t := by positivity
      have : 0 ≤ q⁻¹ := by positivity
      linarith
    have h6 := (Real.sqrt_le_iff.1 (by linarith [Real.sqrt_nonneg (p * (4 * Real.log q) / q)] :
      √(p * (4 * Real.log q) / q) ≤ 1)).2
    rwa [one_pow] at h6
  have h1 := closedSum_true_le_pow_of_slab (G := G) (ℓ := ℓ) (r := r) (β := b₁ / 4)
    hp ht.le hq hlog
    (by omega) hr (by linarith)
  have hxe : p * (4 * Real.log q) / (r * q) = (r : ℝ)⁻¹ * (p * (4 * Real.log q) / q) := by
    field_simp
  have hwe : Real.exp (b₁ / 4 / r) = Real.exp ((r : ℝ)⁻¹ * b₁ / 4) := by
    apply congrArg Real.exp
    field_simp
  rw [hxe, hwe] at h1
  have h2 := closedSum_le_pow_mul (by positivity : 0 ≤ 24 / t) h1
  have h3 : closedSum G r ((r : ℝ)⁻¹ * (p * (4 * Real.log q) / q)) (Real.exp ((r : ℝ)⁻¹ * b₁ / 4))
      (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) = ∑ g : Site ℓ r → G,
        circleWeight ((r : ℝ)⁻¹ * (p * (4 * Real.log q) / q))
          (Real.exp ((r : ℝ)⁻¹ * b₁ / 4)) g := by
    classical
    rw [closedSum_eq hx]
    simp
  rw [h3] at h2
  refine isTwoPhase_law hx (by rw [hrx]; exact h4) (Real.one_le_exp (by
    have : 0 ≤ b₁ := by linarith
    positivity)) h2 (by positivity) ?_
  rw [hrx]
  refine le_trans (add_le_add_right ?_ _) hv
  rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_log (inv_pos.2 hq0),
    Real.log_inv]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h5 : ((4 * (r - 1) : ℕ) : ℝ) = 4 * (r - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have h6 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  rw [h5, show 4 * ((r : ℝ) - 1) * ((r : ℝ)⁻¹ * b₁ / 4) = (r - 1) * b₁ / r by field_simp,
    le_div_iff₀ hr0]
  nlinarith only [hb', hlg, h6, mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr hb'),
    mul_nonneg (sub_nonneg.mpr h6) hlg.le]

/-- **The calm and the disordered cells are two phases**, for a group of large order. The electric
coupling of a slab is `4 log |G|`, and the magnetic one is `b₁ ≥ 4 log |G|`. -/
theorem isTwoPhase_of_large (hG : IsLargeOrder (Fintype.card G)) (hℓ : 232 ≤ ℓ)
    (hr : 4 * Real.log (Fintype.card G) ≤ r) (hr2 : 2 ≤ r) {b₁ : ℝ}
    (hb : 4 * Real.log (Fintype.card G) ≤ b₁) :
    IsTwoPhase (law G ℓ r ((r : ℝ)⁻¹ * (4 * Real.log (Fintype.card G) / Fintype.card G))
      (Real.exp ((r : ℝ)⁻¹ * b₁ / 4))) calmSet wildSet spoiled := by
  have hp : IsLargeOrderFor (Fintype.card G) 1 := by
    simpa only [IsLargeOrderFor, IsLargeOrder, one_mul] using hG
  simpa only [one_mul] using isTwoPhase_of_large_for (ℓ := ℓ) (r := r) le_rfl hp hℓ
    (by simpa only [one_mul] using hr) hr2 (b₁ := b₁) (by simpa only [one_mul] using hb)

open scoped Classical in
/-- The probability of many disordered cells. -/
theorem wild_le {x b₁ ε : ℝ} (hx : 0 < x)
    (h : ∑ g : Site ℓ r → G, (if flatDensity g ≤ 1 / 4 then tilted x b₁ g else 0) ≤
      ε * ∑ g : Site ℓ r → G, tilted x b₁ g) (hw : 1 ≤ Real.exp ((r : ℝ)⁻¹ * b₁ / 4)) :
    eventWeight (law G ℓ r x (Real.exp ((r : ℝ)⁻¹ * b₁ / 4)))
      {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (wildSet ω)} ≤ ε := by
  refine (eventWeight_mono (law_nonneg hx.le hw)
    (T := {ω | ω.1 ∈ {g : Site ℓ r → G | flatDensity g ≤ 1 / 4}})
      fun ω hω ↦ flatDensity_le_of_wild hω).trans ?_
  rw [eventWeight_law_values]
  exact div_le_of_le_mul₀ (sum_tilted_pos hx b₁).le
    (nonneg_of_mul_nonneg_left ((sum_nonneg fun g _ ↦ by
      split_ifs <;> [exact tilted_nonneg hx.le _ g; exact le_rfl]).trans h)
        (sum_tilted_pos hx b₁)) h

open scoped Classical in
/-- The probability of many calm cells. -/
theorem calm_le {x b₁ ε : ℝ} (hx : 0 < x)
    (h : ∑ g : Site ℓ r → G, (if 3 / 4 ≤ flatDensity g then tilted x b₁ g else 0) ≤
      ε * ∑ g : Site ℓ r → G, tilted x b₁ g) (hw : 1 ≤ Real.exp ((r : ℝ)⁻¹ * b₁ / 4)) :
    eventWeight (law G ℓ r x (Real.exp ((r : ℝ)⁻¹ * b₁ / 4)))
      {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (calmSet ω)} ≤ ε := by
  refine (eventWeight_mono (law_nonneg hx.le hw)
    (T := {ω | ω.1 ∈ {g : Site ℓ r → G | 3 / 4 ≤ flatDensity g}})
      fun ω hω ↦ le_flatDensity_of_calm hω).trans ?_
  rw [eventWeight_law_values]
  exact div_le_of_le_mul₀ (sum_tilted_pos hx b₁).le
    (nonneg_of_mul_nonneg_left ((sum_nonneg fun g _ ↦ by
      split_ifs <;> [exact tilted_nonneg hx.le _ g; exact le_rfl]).trans h)
        (sum_tilted_pos hx b₁)) h

end Phases

section Clusters

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **The histories have fewer connections than the random clusters** at the same couplings: they
have fewer cycles. -/
theorem historyProb_le_freeProb {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {τ : ℕ} (hτ : 0 < τ) (n : ℕ) {t x w : ℝ}
    (hx : x = α * Real.exp t / (Fintype.card G * τ)) (hw : w ^ 4 = 1 + β * Real.exp (-t) / τ) :
    historyProb G ℓ r x w τ n 0 ≤
      freeProb (Dual G) 2 (2 * ℓ) (2 * ℓ * r) (Fintype.card G) α β τ n t := by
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
  rw [freeProb, mean_clusterWeight_eq ha0, historyProb, historyMean_eq hx0, hclosed]
  have h2 := RandomCluster.mean_le_mean (K := vanish G) h1
    (range_historyCycle_le (G := G) (ℓ := ℓ) (r := r))
    (f := fun η ↦ -1 * if Reach ends ηᶜ (far (dist τ) 0 n) 0 then (1 : ℝ) else 0) fun η η' hη ↦ by
      have := monotone_reach (S := ends (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r))
        (far (dist τ) 0 n) 0 (compl_subset_compl.2 hη)
      beta_reduce at this ⊢
      linarith
  rw [mean_const_mul, mean_const_mul] at h2
  linarith

variable {α β t₀ b b' s : ℝ} {l l' : ℕ → ℝ}

theorem tendsto_two_mul : Tendsto (fun ℓ : ℕ ↦ 2 * ℓ) atTop atTop :=
  tendsto_atTop_mono (fun ℓ ↦ by simp only [id]; omega) tendsto_id

theorem spoiled_bounds : 0 ≤ spoiled ∧ 13122 * spoiled ≤ 1 / 192000 ∧
    104976 * spoiled = 1 / 24000 := by
  rw [spoiled]
  norm_num

/-- **Above the corner the clusters decay.** -/
theorem decays_of_slope (hG : IsLargeOrder (Fintype.card G)) (hα : 0 < α) (hβ : 0 < β)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l L - l' L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b' < b)
    (hsb : 3 / 4 * (b - b') ≤ s) (hab : 4 * Real.log (Fintype.card G) ≤ b)
    (hlo : b < 4 * Real.log (Fintype.card G) * (β * Real.exp (-t₀)) / (α * Real.exp t₀))
    (hhi : 4 * Real.log (Fintype.card G) * (β * Real.exp (-t₀)) / (α * Real.exp t₀) <
      b + (b - b')) {t : ℝ} (ht : t < t₀) :
    Decays (Dual G) 2 (Fintype.card G) α β t := by
  classical
  have hlg := hG.log_pos
  set lg := Real.log (Fintype.card G) with hlgd
  have hA : 0 < 4 * lg := by linarith
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨hv0, hw0, hw1⟩ := spoiled_bounds
  set σ := 4 * lg / (α * Real.exp t₀) with hσ
  have hσ0 : 0 < σ := by have := Real.exp_pos t₀; positivity
  set t₂ := (t + t₀) / 2 with ht₂
  set d := (t₀ - t₂) / 2 with hd
  have hd0 : 0 < d := by rw [hd, ht₂]; linarith
  refine decays_of_freeProb hq0 hα hβ (show t < t₂ by rw [ht₂]; linarith) fun ε hε ↦ ?_
  have hε18 : 0 < ε / 18 := by positivity
  -- the length of the chains
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 750 * (1 / 24000 : ℝ) ^ m < ε / 18 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 24000 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 750
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds hε18)).exists
  set n := (4 * m + 3) * (⌈σ⌉₊ + 1) + 1 with hn
  have hn1 : 4 * m + 2 < n := by
    have : 4 * m + 3 ≤ (4 * m + 3) * (⌈σ⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  refine ⟨n, by omega, fun R ↦ ?_⟩
  set C := 3 * (2 * n + 3 : ℝ) ^ 3 * lg with hC
  have hC0 : 0 ≤ C := by positivity
  -- the size of the torus
  have hcomp : Tendsto (fun ℓ : ℕ ↦ C / (d * (2 * σ)) / (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have herr := (tendsto_error (w := 13122 * spoiled) (by positivity) (by linarith)).comp
    tendsto_two_mul
  obtain ⟨ℓ, hlow, herr, hcomp, hℓσ, hℓ⟩ := ((eventually_low hA hl hl' hs hb hsb hε18).and
    ((herr.eventually (gt_mem_nhds hε18)).and ((hcomp.eventually (gt_mem_nhds (half_pos hε))).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((R + 2) / σ))).and
        (eventually_ge_atTop (R + 232)))))).exists
  have : NeZero ℓ := ⟨by omega⟩
  have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.2 (by omega)
  -- the number of the steps
  have hlow := hlow
  have hsteps := eventually_steps (d := d) hA hα hβ hσ hd0 hlo hhi (hlow.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * lg))).and
      (eventually_ge_atTop 2)))
  refine (hsteps.mono ?_).frequently
  rintro k ⟨r, t₃, b₁, hr0, ⟨hp1, hp2, hp3⟩, ht3, hb1, hb2, hx, hw, hσ1, hσ2⟩
  have : NeZero r := ⟨hr0.ne'⟩
  have hrr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set τ := k + 1 with hτ
  have hτ0 : 0 < τ := Nat.succ_pos k
  have hτr : (0 : ℝ) < τ := Nat.cast_pos.2 hτ0
  have hτ1 : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ0
  have hτc : (k : ℝ) + 1 = τ := by rw [hτ]; push_cast; ring
  rw [hτc]
  have hσℓ : (R + 2 : ℝ) ≤ ℓ * σ := (div_le_iff₀ hσ0).1 hℓσ
  refine ⟨2 * ℓ, 2 * ℓ * r, inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · have : (R + 232 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    push_cast
    linarith
  · have h1 : (R + 2 : ℝ) * τ ≤ ℓ * r := by
      calc (R + 2 : ℝ) * τ ≤ ℓ * σ * τ := mul_le_mul_of_nonneg_right hσℓ hτr.le
        _ = ℓ * (σ * τ) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hσ1 hℓ0.le
    push_cast
    nlinarith
  -- the two phases
  set x := (r : ℝ)⁻¹ * (4 * lg / Fintype.card G) with hxd
  set w := Real.exp ((r : ℝ)⁻¹ * b₁ / 4) with hwd
  have hx0 : 0 < x := by positivity
  have hb₁ : 0 ≤ b₁ := by linarith
  have hw1' : 1 ≤ w := Real.one_le_exp (by positivity)
  have hph := isTwoPhase_of_large (ℓ := ℓ) (r := r) hG (by omega) hp2 hp3 (hab.trans hb1.le)
  have hK1 : 2 ≤ (2 * ℓ).sqrt := Nat.le_sqrt.2 (by omega)
  have hK2 : 2 * (2 * ℓ).sqrt ≤ 2 * ℓ :=
    (Nat.mul_le_mul_right _ hK1).trans (Nat.sqrt_le _)
  have hwild : eventWeight (law G ℓ r x w)
      {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (wildSet ω)} ≤ ε / 18 :=
    wild_le hx0 (hp1 b₁ hb1.le hb2.le) hw1'
  have hchain : ∀ c, eventWeight (law G ℓ r x w) (chained calmSet (4 * m) c) ≤ ε / 6 := fun c ↦ by
    have h1 := hph.chain_le hv0 hw0 (by omega) hK2 c m
    rw [hw1] at h1
    refine h1.trans ?_
    simp only [Function.comp_apply] at herr
    linarith
  -- the comparison
  have ht23 : d ≤ t₃ - t₂ := by
    have := (abs_lt.1 ht3).1
    linarith
  have hfree := freeProb_le_of_history (G := G) (ℓ := ℓ) (r := r) hα hβ hτ0 (n := n) (t₁ := t₂)
    (t₂ := t₃) (ε := 3 * (ε / 6)) (x := x) (w := w) (by linarith) (by
      rw [hxd, mul_comm (Fintype.card G : ℝ), ← div_div, ← hx]
      field_simp) (by
      rw [← hw, hwd, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp)
    (historyProb_le hx0.le hw1' hτ0 (m := 4 * m) hn1 (by
      have h1 : (r : ℝ) ≤ ((⌈σ⌉₊ + 1) * τ : ℕ) := by
        refine hσ2.trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil σ]) hτr.le
      calc (4 * m + 3) * r ≤ (4 * m + 3) * ((⌈σ⌉₊ + 1) * τ) :=
            Nat.mul_le_mul_left _ (Nat.cast_le.1 h1)
        _ = _ := by rw [hn, Nat.add_sub_cancel, mul_assoc]) hchain)
  refine hfree.trans ?_
  have h2 : C / ((t₃ - t₂) * (2 * ℓ * r / τ)) ≤ C / (d * (2 * σ)) / ℓ := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hC0 (by positivity) ?_
    have h3 : 2 * ℓ * σ ≤ 2 * ℓ * r / τ := by
      rw [le_div_iff₀ hτr, mul_assoc (2 * (ℓ : ℝ))]
      exact mul_le_mul_of_nonneg_left hσ1 (by positivity)
    calc d * (2 * σ) * ℓ = d * (2 * ℓ * σ) := by ring
      _ ≤ _ := mul_le_mul ht23 h3 (by positivity) (hd0.le.trans ht23)
  linarith

/-- **Below the corner the clusters do not decay.** -/
theorem not_decays_of_slope (hG : IsLargeOrder (Fintype.card G)) (hα : 0 < α) (hβ : 0 < β)
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l' L - l L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b < b')
    (hsb : s ≤ 1 / 4 * (b' - b)) (hab : 4 * Real.log (Fintype.card G) ≤ b - (b' - b) / 2)
    (hlo : b - (b' - b) / 2 <
      4 * Real.log (Fintype.card G) * (β * Real.exp (-t₀)) / (α * Real.exp t₀))
    (hhi : 4 * Real.log (Fintype.card G) * (β * Real.exp (-t₀)) / (α * Real.exp t₀) < b)
    {t : ℝ} (ht : t₀ < t) : ¬ Decays (Dual G) 2 (Fintype.card G) α β t := by
  classical
  have hlg := hG.log_pos
  set lg := Real.log (Fintype.card G) with hlgd
  have hA : 0 < 4 * lg := by linarith
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨hv0, hw0, hw1⟩ := spoiled_bounds
  set σ := 4 * lg / (α * Real.exp t₀) with hσ
  have hσ0 : 0 < σ := by have := Real.exp_pos t₀; positivity
  refine not_decays_of_freeProb hq0 hα hβ (one_half_pos (α := ℝ)) fun n ↦ ?_
  set D := n * (⌈σ⁻¹⌉₊ + 1) with hD
  -- the size of the torus
  have herr := (tendsto_error (w := 13122 * spoiled) (by positivity) (by linarith)).comp
    tendsto_two_mul
  obtain ⟨ℓ, hhigh, herr, hℓσ, hℓ⟩ := ((eventually_high hA hl hl' hs hb hsb
    (show (0 : ℝ) < 1 / 16 by norm_num)).and
      ((herr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))).and
        ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2 * n + 2) / σ))).and
          (eventually_ge_atTop (2 * n + 232 + 31 * (2 * D + 1) ^ 3))))).exists
  have : NeZero ℓ := ⟨by omega⟩
  have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.2 (by omega)
  have hhigh := hhigh
  have hsteps := eventually_steps (d := t - t₀) hA hα hβ hσ (sub_pos.2 ht) hlo hhi (hhigh.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * lg))).and
      (eventually_ge_atTop 2)))
  refine hsteps.mono ?_
  rintro k ⟨r, t₃, b₁, hr0, ⟨hp1, hp2, hp3⟩, ht3, hb1, hb2, hx, hw, hσ1, hσ2⟩
  have : NeZero r := ⟨hr0.ne'⟩
  have hrr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set τ := k + 1 with hτ
  have hτ0 : 0 < τ := Nat.succ_pos k
  have hτr : (0 : ℝ) < τ := Nat.cast_pos.2 hτ0
  have hτ1 : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ0
  have hτc : (k : ℝ) + 1 = τ := by rw [hτ]; push_cast; ring
  rw [hτc]
  have hσℓ : (2 * n + 2 : ℝ) ≤ ℓ * σ := (div_le_iff₀ hσ0).1 hℓσ
  refine ⟨2 * ℓ, 2 * ℓ * r, inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · have : (2 * n + 232 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.le_add_right _ _).trans hℓ
    push_cast
    linarith
  · have h1 : (2 * n + 2 : ℝ) * τ ≤ ℓ * r := by
      calc (2 * n + 2 : ℝ) * τ ≤ ℓ * σ * τ := mul_le_mul_of_nonneg_right hσℓ hτr.le
        _ = ℓ * (σ * τ) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hσ1 hℓ0.le
    push_cast
    nlinarith
  -- the two phases
  set x := (r : ℝ)⁻¹ * (4 * lg / Fintype.card G) with hxd
  set w := Real.exp ((r : ℝ)⁻¹ * b₁ / 4) with hwd
  have hx0 : 0 < x := by positivity
  have hb₁ : 0 ≤ b₁ := by linarith
  have hw1' : 1 ≤ w := Real.one_le_exp (by positivity)
  have hph := (isTwoPhase_of_large (ℓ := ℓ) (r := r) hG (by omega) hp2 hp3
    (hab.trans hb1.le)).symm
  have hK1 : 2 ≤ (2 * ℓ).sqrt := Nat.le_sqrt.2 (by omega)
  have hK2 : 2 * (2 * ℓ).sqrt ≤ 2 * ℓ :=
    (Nat.mul_le_mul_right _ hK1).trans (Nat.sqrt_le _)
  have hcalm : eventWeight (law G ℓ r x w)
      {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (calmSet ω)} ≤ 1 / 16 :=
    calm_le hx0 (hp1 b₁ hb2.le hb1.le) hw1'
  have hD1 : n * τ ≤ D * r := by
    have h1 : (τ : ℝ) ≤ ((⌈σ⁻¹⌉₊ + 1) * r : ℕ) := by
      push_cast
      calc (τ : ℝ) = σ⁻¹ * (σ * τ) := by rw [inv_mul_cancel_left₀ hσ0.ne']
        _ ≤ σ⁻¹ * r := mul_le_mul_of_nonneg_left hσ1 (inv_pos.2 hσ0).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil σ⁻¹]) hrr.le
    calc n * τ ≤ n * ((⌈σ⁻¹⌉₊ + 1) * r) := Nat.mul_le_mul_left _ (Nat.cast_le.1 h1)
      _ = _ := by rw [hD, mul_assoc]
  have hhist := le_historyProb (G := G) (ℓ := ℓ) (r := r) hx0 hw1' hτ0 (n := n) (D := D)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hD1 (ε := 1 / 2) (fun c ↦ by
      have h1 := hph.not_joined_le hv0 hw0 (by omega) hK2 c (n := D) (by omega)
      rw [hw1] at h1
      refine h1.trans ?_
      simp only [Function.comp_apply] at herr
      linarith) 0
  have hfree := historyProb_le_freeProb (G := G) (ℓ := ℓ) (r := r) hα hβ hτ0 n (t := t₃)
    (x := x) (w := w) (by
      rw [hxd, mul_comm (Fintype.card G : ℝ), ← div_div, ← hx]
      field_simp) (by
      rw [← hw, hwd, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp)
  have hmono := monotone_freeProb (G := Dual G) (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r) hq0 hα hβ
    hτr n (show t₃ ≤ t by linarith [(abs_lt.1 ht3).2])
  linarith

end Clusters

end LGT.HistoryCells

end
