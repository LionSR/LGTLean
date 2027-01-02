/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CriticalTwists
import LGTLean.Examples.LargeAbelianBadChains
import LGTLean.Net.CriticalBoxes

/-!
# Two phases of the dual clusters at the critical coupling

For a finite abelian gauge group `G` in two space dimensions the theory
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` is dual to random clusters in space and time for `q = |G|`,
with the couplings `s a` in space and `s b` in time; `s` is the unit of time.

* `LGT.HistoryCells.eventually_freeProb_le`: above the corner of the energy the clusters are small
  on large tori, with a bound that does not depend on the couplings.
* `LGT.AbelianPotts.exists_two_phases`: **if `|G|` is large, then at the critical ratio `a = λ b`
  itself the open clusters decay exponentially in every box with a free boundary
  (`LGT.SpaceTime.FreeClustersDecay`), and the chains of bad cells do so in every box with a wired
  boundary (`LGT.SpaceTime.WiredBadDecays`).** Here `λ` is the end of the topological order.

* `LGT.AbelianPotts.exists_two_phases_and_separation` adds exponential suppression of
  simultaneous long open connections and long bad chains on periodic tori, at exactly
  that ratio, and agreement of all nontrivially twisted heat traces at three inverse temperatures.

So at the critical coupling the boundary decides between the two phases, however large the box is.

*Proof.* On large tori near the critical coupling one of the two phases fills the torus, by the
contour bounds of `LGTLean/Net/ContourSea.lean`, whose constants do not depend on the coupling. Then
`LGT.SpaceTime.freeClustersDecay_of_tori` and `LGT.SpaceTime.wiredBadDecays_of_tori`.

The limits are taken in this order: for a given box the number of the time steps in a unit of time
is large, and how large may depend on the box. Two states of the gauge theory on the plane at the
critical coupling, for every finite group of large order, are in
`LGT.GroupPlane.exists_two_groundStates`; that they come from these two boundaries is not shown.
-/

open Finset Filter LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree
open LGT.RandomCluster LGT.ContourField LGT.SpaceTime LGT.TorusDensity
open LGT.AbelianPotts
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.HistoryCells

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {b b' s B δ : ℝ} {l l' : ℕ → ℝ}

/-- **Above the corner the clusters are small on large tori**, with a bound that does not depend on
the couplings. A slab is a unit of time, with the electric coupling `4 log |G|`. -/
theorem eventually_freeProb_le (hG : IsLargeOrder (Fintype.card G))
    (hl : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b * flatNumber L h) (l L) φ)
    (hl' : ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      LinkPotential.IsTop (4 * Real.log (Fintype.card G)) (fun h ↦ b' * flatNumber L h) (l' L) φ)
    (hs : Tendsto (fun L : ℕ ↦ (l L - l' L) / (L : ℝ) ^ 2) atTop (𝓝 s)) (hb : b' < b)
    (hsb : 3 / 4 * (b - b') ≤ s) (hab : 4 * Real.log (Fintype.card G) ≤ b)
    (hlo : b < B) (hhi : B < b + (b - b')) (hδ : 0 < δ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      freeProb (Dual G) 2 (2 * ℓ) (2 * ℓ * r) (Fintype.card G) (4 * Real.log (Fintype.card G)) B r
        (4 * m + 4) (-δ) ≤ 2250 * (1 / 24000) ^ m + η := by
  classical
  have hlg := hG.log_pos
  set lg := Real.log (Fintype.card G) with hlgd
  have hA : 0 < 4 * lg := by linarith
  have hB : 0 < B := by linarith
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨hv0, hw0, hw1⟩ := spoiled_bounds
  have hη9 : 0 < η / 9 := by positivity
  set C := 3 * (2 * (4 * m + 4 : ℕ) + 3 : ℝ) ^ 3 * lg with hC
  -- the size of the torus
  have hcomp : Tendsto (fun ℓ : ℕ ↦ C / (δ * 2) / (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have herr := (tendsto_error (w := 13122 * spoiled) (by positivity) (by linarith)).comp
    tendsto_two_mul
  filter_upwards [eventually_low hA hl hl' hs hb hsb hη9, herr.eventually (gt_mem_nhds hη9),
    hcomp.eventually (gt_mem_nhds hη9), eventually_ge_atTop 232] with ℓ hlow herr hcomp hℓ _
  -- the number of the steps
  have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hblim : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (1 + B / (k : ℝ))) atTop (𝓝 B) := by
    refine (Real.tendsto_mul_log_one_add_of_tendsto (g := fun z ↦ B / z)
      (tendsto_const_nhds.congr' ?_)).comp h0
    filter_upwards [eventually_gt_atTop 0] with z hz
    field_simp
  filter_upwards [hlow, hblim.eventually (lt_mem_nhds hlo),
    hblim.eventually (gt_mem_nhds hhi), h0.eventually (eventually_ge_atTop (4 * lg)),
    eventually_ge_atTop 2] with r hp1 hb1 hb2 hp2 hp3 _
  have hrr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (NeZero.pos r)
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (NeZero.pos ℓ)
  set b₁ := (r : ℝ) * Real.log (1 + B / (r : ℝ)) with hb₁
  set x := (r : ℝ)⁻¹ * (4 * lg / Fintype.card G) with hxd
  set w := Real.exp ((r : ℝ)⁻¹ * b₁ / 4) with hwd
  have hx0 : 0 < x := by positivity
  have hb₁0 : 0 ≤ b₁ := by linarith
  have hw1' : 1 ≤ w := Real.one_le_exp (by positivity)
  have hx : x = 4 * lg * Real.exp 0 / (Fintype.card G * r) := by
    rw [Real.exp_zero, hxd]
    field_simp
  have hw : w ^ 4 = 1 + B * Real.exp (-0) / r := by
    have h1 : 0 < 1 + B / r := by positivity
    rw [neg_zero, Real.exp_zero, mul_one, hwd, ← Real.exp_natCast_mul, hb₁]
    have h2 : ((4 : ℕ) : ℝ) * ((r : ℝ)⁻¹ * (r * Real.log (1 + B / r)) / 4) =
        Real.log (1 + B / r) := by
      push_cast
      field_simp
    rw [h2, Real.exp_log h1]
  have hph := isTwoPhase_of_large (ℓ := ℓ) (r := r) hG (by omega) hp2 hp3 (hab.trans hb1.le)
  have hK1 : 2 ≤ (2 * ℓ).sqrt := Nat.le_sqrt.2 (by omega)
  have hK2 : 2 * (2 * ℓ).sqrt ≤ 2 * ℓ :=
    (Nat.mul_le_mul_right _ hK1).trans (Nat.sqrt_le _)
  have hwild : eventWeight (law G ℓ r x w)
      {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (wildSet ω)} ≤ η / 9 :=
    wild_le hx0 (hp1 b₁ hb1.le hb2.le) hw1'
  have hchain : ∀ c, eventWeight (law G ℓ r x w) (chained calmSet (4 * m) c) ≤
      750 * (1 / 24000) ^ m + 2 * (η / 9) := fun c ↦ by
    have h1 := hph.chain_le hv0 hw0 (by omega) hK2 c m
    rw [hw1] at h1
    refine h1.trans ?_
    simp only [Function.comp_apply] at herr
    linarith
  -- the comparison
  have hfree := freeProb_le_of_history (G := G) (ℓ := ℓ) (r := r) hA hB (NeZero.pos r)
    (n := 4 * m + 4) (t₁ := -δ) (t₂ := 0) (x := x) (w := w) (by linarith) hx hw
    (historyProb_le hx0.le hw1' (NeZero.pos r) (m := 4 * m) (by omega)
      (Nat.mul_le_mul_right _ (by omega)) hchain)
  refine hfree.trans ?_
  have h2 : C / ((0 - -δ) * (2 * ℓ * r / r)) = C / (δ * 2) / ℓ := by
    rw [div_div]
    congr 1
    field_simp
    ring
  rw [hC] at h2 hcomp
  rw [h2]
  linarith

end LGT.HistoryCells

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TorusDensity HistoryCells

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {a b_c : ℝ} {e : ℝ → ℝ}

/-- **Small clusters with a free boundary at the corner.** -/
theorem freeClustersDecay_of_corner (hG : IsLargeOrder (Fintype.card G)) (ha : 0 < a)
    (he : ∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) (hac : a < b_c)
    (hslope : ∀ x y, b_c < x → x < y → e y - e x ≤ 1 / 4 * (y - x)) :
    FreeClustersDecay (Dual G) 2 (Fintype.card (Dual G)) (4 * Real.log (Fintype.card G) / a * a)
      (4 * Real.log (Fintype.card G) / a * b_c) := by
  obtain ⟨l, h1, h2⟩ := exists_tops ha he
  have hlg := hG.log_pos
  set c := 4 * Real.log (Fintype.card G) / a with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  have hb0 : 0 < b_c := ha.trans hac
  rw [card_dual, hca]
  refine freeClustersDecay_of_tori (C := 2250) (δ₀ := 1) (le_of_eq ?_) (by linarith)
    (mul_pos hc0 hb0) (by norm_num) one_pos fun m δ η hδ _ hη ↦ ?_
  · rw [Nat.card_eq_fintype_card, card_dual]
  set u := δ / c with hu
  have hu0 : 0 < u := div_pos hδ hc0
  have hcu : c * u = δ := mul_div_cancel₀ _ hc0.ne'
  refine eventually_freeProb_le hG (b := c * (b_c + 3 / 4 * u)) (b' := c * (b_c + 1 / 4 * u))
    (h1 _) (h1 _) (h2 (b_c + 1 / 4 * u) (b_c + 3 / 4 * u) (by linarith) (by linarith))
      (mul_lt_mul_of_pos_left (by linarith) hc0) ?_ ?_ ?_ ?_ hδ m hη
  · rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    linarith [hslope (b_c + 1 / 4 * u) (b_c + 3 / 4 * u) (by linarith) (by linarith)]
  · rw [← hca]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  · linarith
  · linarith

/-- **Short bad chains with a wired boundary at the corner.** -/
theorem wiredBadDecays_of_corner (hG : IsLargeOrder (Fintype.card G)) (ha : 0 < a)
    (he : ∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) (hac : a < b_c)
    (hslope : ∀ x y, 0 ≤ x → x < y → y < b_c → 3 / 4 * (y - x) ≤ e y - e x) :
    WiredBadDecays (Dual G) 2 (Fintype.card (Dual G)) (4 * Real.log (Fintype.card G) / a * a)
      (4 * Real.log (Fintype.card G) / a * b_c) := by
  obtain ⟨l, h1, h2⟩ := exists_tops ha he
  have hlg := hG.log_pos
  set c := 4 * Real.log (Fintype.card G) / a with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  have hb0 : 0 < b_c := ha.trans hac
  rw [card_dual, hca]
  refine wiredBadDecays_of_tori (C := 750) (δ₀ := c * ((b_c - a) / 2)) (le_of_eq ?_) (by linarith)
    (mul_pos hc0 hb0) (by norm_num) (mul_pos hc0 (by linarith)) fun m δ η hδ hδ1 hη ↦ ?_
  · rw [Nat.card_eq_fintype_card, card_dual]
  set u := δ / c with hu
  have hu0 : 0 < u := div_pos hδ hc0
  have hcu : c * u = δ := mul_div_cancel₀ _ hc0.ne'
  have hu1 : u < (b_c - a) / 2 := by
    rw [← hcu] at hδ1
    exact lt_of_mul_lt_mul_left hδ1 hc0.le
  have h3 : 0 < c * b_c - δ := by
    rw [← hcu, ← mul_sub]
    exact mul_pos hc0 (by linarith)
  refine (eventually_torusBadProb_le hG (α := 4 * Real.log (Fintype.card G)) (β := c * b_c - δ)
    (t₀ := 0) (b := c * (b_c - 7 / 8 * u)) (b' := c * (b_c - 1 / 8 * u)) (by linarith) h3
    (h1 _) (h1 _) (h2 (b_c - 7 / 8 * u) (b_c - 1 / 8 * u) (by linarith) (by linarith))
      (mul_lt_mul_of_pos_left (by linarith) hc0) ?_ ?_ (by rw [Real.exp_zero, mul_one]) ?_ ?_
        m hη).mono fun ℓ hℓ _ ↦ hℓ.mono fun r hr _ y ↦ (hr y).trans ?_
  · rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    linarith [hslope (b_c - 7 / 8 * u) (b_c - 1 / 8 * u) (by linarith) (by linarith) (by linarith)]
  · rw [← hca]
    nlinarith
  · rw [neg_zero, Real.exp_zero, mul_one]
    linarith
  · rw [neg_zero, Real.exp_zero, mul_one]
    linarith
  · rw [pow_succ]
    have : (0 : ℝ) < (1 / 24000) ^ m := by positivity
    linarith

/-- **Two phases of the dual clusters at the critical coupling**, for every finite abelian gauge
group of large order, in two space dimensions. There is one `λ > 0` with `|2 λ - 1| ≤ 4 / √q` such
that the theory `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` has topological order for `a < λ b` and none for
`a > λ b`, and for `a = λ b` there is a unit of time `s > 0` such that in the dual random clusters
with the couplings `s a` in space and `s b` in time

* the open clusters decay exponentially in every box with a free boundary,
* the chains of cells that are not open decay exponentially in every box with a wired boundary,
* on large periodic tori the probability of both long open connections and long bad
  chains is exponentially small for slabs of length `s`, `2s` and `3s`. For each such
  length, *all* nontrivially twisted spin traces coincide to within `exp(-L/64)` times
  the untwisted trace. See `TwistsAgree.physical` for the projected gauge trace. -/
theorem exists_two_phases_and_separation : ∃ q₀ : ℕ,
    ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G],
    q₀ ≤ Fintype.card G → ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasTopologicalOrder G a b) ∧ (a = lam * b → ∃ s : ℝ, 0 < s ∧
          FreeClustersDecay (Dual G) 2 (Fintype.card (Dual G)) (s * a) (s * b) ∧
            WiredBadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * a) (s * b) ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
              Separated G (k * (s * a)) (k * (s * b))) := by
  obtain ⟨C, q₀, hC, hq₀, H⟩ := exists_corner_eq_end
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1 eventually_isLargeOrder
  have hk : ∀ᶠ q : ℕ in atTop, ∀ k ∈ Icc 1 (3 : ℕ), IsLargeOrderFor q k :=
    (eventually_all_finset _).mpr fun k hk ↦
      eventually_isLargeOrderFor (Nat.cast_pos.mpr (mem_Icc.mp hk).1)
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.mp hk
  refine ⟨max (max q₀ q₁) (max 17 q₂), fun G _ _ _ hG ↦ ?_⟩
  have hG0 : q₀ ≤ Fintype.card G := by omega
  have hG1 : q₁ ≤ Fintype.card G := by omega
  have hG2 : 17 ≤ Fintype.card G := by omega
  obtain ⟨lam, hlam, h1, h2, h3⟩ := H G hG0 _ rfl
  refine ⟨lam, hlam, h1, fun a b ha hb ↦ ⟨(h2 a b ha hb).1, fun h ↦ ((h2 a b ha hb).2 h).2,
    fun hab ↦ ?_⟩⟩
  obtain ⟨e, he, h4, h5, -⟩ := h3 a ha
  -- the corner is above `a`
  have hlam1 : lam < 1 := by
    have h5 : (4 : ℝ) < √(Fintype.card G) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      have : (17 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG2
      linarith
    have h6 : 4 / √(Fintype.card G) < 1 := (div_lt_one (by linarith)).2 h5
    linarith [(abs_le.1 h1).2]
  have hbc : a / lam = b := by rw [hab, mul_div_cancel_left₀ _ hlam.ne']
  have hac : a < b := by
    rw [hab]
    exact mul_lt_of_lt_one_left hb hlam1
  rw [hbc] at h4 h5
  have hε := hq₀ _ hG0
  have hlg := (hq₁ _ hG1).log_pos
  refine ⟨4 * Real.log (Fintype.card G) / a, by positivity,
    freeClustersDecay_of_corner (hq₁ _ hG1) ha he hac fun x y hx hxy ↦
      (h5 x y hx hxy).trans (mul_le_mul_of_nonneg_right hε (by linarith)),
    wiredBadDecays_of_corner (hq₁ _ hG1) ha he hac fun x y hx hxy hy ↦
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans (h4 x y hx hxy hy), ?_⟩
  let s := 4 * Real.log (Fintype.card G) / a
  have hs : s * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  intro k hk hk'
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine separated_of_large hp (hq₂ _ (by omega) k (mem_Icc.mpr ⟨hk, hk'⟩))
    (congrArg (fun z : ℝ ↦ (k : ℝ) * z) hs) ?_
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hac (by unfold s; positivity : 0 < s))
    (by linarith)

/-- **Two phases of the dual clusters at the critical coupling**, for every finite abelian gauge
group of large order, in two space dimensions. There is one `λ > 0` with `|2 λ - 1| ≤ 4 / √q` such
that the theory `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` has topological order for `a < λ b` and none for
`a > λ b`, and for `a = λ b` there is a unit of time `s > 0` such that in the dual random clusters
with the couplings `s a` in space and `s b` in time

* the open clusters decay exponentially in every box with a free boundary;
* the chains of cells that are not open decay exponentially in every box with a wired boundary. -/
theorem exists_two_phases : ∃ q₀ : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G],
    q₀ ≤ Fintype.card G → ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasTopologicalOrder G a b) ∧ (a = lam * b → ∃ s : ℝ, 0 < s ∧
          FreeClustersDecay (Dual G) 2 (Fintype.card (Dual G)) (s * a) (s * b) ∧
            WiredBadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * a) (s * b)) := by
  obtain ⟨q₀, h⟩ := exists_two_phases_and_separation
  refine ⟨q₀, fun G _ _ _ hG ↦ ?_⟩
  obtain ⟨lam, hp, hd, hx⟩ := h G hG
  refine ⟨lam, hp, hd, fun a b ha hb ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx a b ha hb
  refine ⟨h1, h2, fun hab ↦ ?_⟩
  obtain ⟨s, hs, hf, hw, -⟩ := h3 hab
  exact ⟨s, hs, hf, hw⟩

end LGT.AbelianPotts

end
