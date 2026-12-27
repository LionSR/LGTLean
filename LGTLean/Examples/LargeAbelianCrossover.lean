/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CriticalCrossover
import LGTLean.Examples.CriticalPhaseMeans
import LGTLean.Examples.LargeAbelianOrder

/-!
# Location and width at the large abelian endpoint

The end of topological order is the common limit of the finite-volume twist
crossings. For each of three fixed slab lengths and each sufficiently large
even side, the location error is at most `72 (2 c + log q + 1) / L`. The
rounding width between fixed quantiles is of order `1/L³` by `Crossover.width`.
Distinct slab lengths can have different finite-volume crossings.
-/

open Filter Topology Finset

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]
    {a c p ε : ℝ} {e : ℝ → ℝ}

private theorem agree_of_control {b : ℝ} {K : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h1 : 1 ≤ K) (hn : 2 * (4 * (K + 1) + 4) < 2 * ℓ)
    (hε : mixedBound (Fintype.card G) (2 * ℓ) K ≤ ε)
    (hm : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a b) :
    TwistsAgree G (2 * ℓ) a b ε := by
  classical
  intro γ γ' k k' h h'
  refine abs_twistedTrace_sub_le h h' ha hb
    (n := 4 * (K + 1) + 4) (m := 4 * (K + 1)) hn (by omega) ?_
  rw [card_dual]
  filter_upwards [hm] with r hr inst
  exact ((hr.2 (fun O ↦ if Mixed K O then 1 else 0) (fun O ↦ by split <;> norm_num)).trans
    (mul_le_mul_of_nonneg_left (historyMean_mixed_le h1 (by omega) hr.1) (by positivity))).trans hε

/-- Location bound for the magnetic coupling in units of one time slab. -/
def crossingRadius (q L : ℕ) (c : ℝ) : ℝ := 72 * (2 * c + Real.log q + 1) / L

/-- A finite-size criterion using the slopes and the comparison of the two measures. -/
theorem crossover_of_corner (he : IsBulkEnergy G a e) (ha : 0 < a) (hac : a < c)
    (hlo : ∀ x y, 0 ≤ x → x < y → y < c → 3 / 4 * (y - x) ≤ e y - e x)
    (hhi : ∀ x y, c < x → x < y → e y - e x ≤ 1 / 4 * (y - x))
    (hsize : 32 ≤ ℓ)
    (hw : crossingRadius (Fintype.card G) (2 * ℓ) c < c - a)
    (hε : mixedBound (Fintype.card G) (2 * ℓ) (2 * ℓ / 32) ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hm : ∀ b : ℝ, a < b → b ≤ 2 * c →
      ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a b) :
    Crossover G (2 * ℓ) a c (crossingRadius (Fintype.card G) (2 * ℓ) c) ε := by
  let K := 2 * ℓ / 32
  have hK : 1 ≤ K := by unfold K; omega
  have hn : 2 * (4 * (K + 1) + 4) < 2 * ℓ := by unfold K; omega
  have hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2 := by
    have hu : 2 * ℓ ≤ 64 * K := by unfold K; omega
    exact_mod_cast hu.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) K] :
      64 * K ≤ 4000 * K ^ 2)
  let d := 32 * (2 * c + Real.log (Fintype.card G) + 1) / (2 * (ℓ : ℝ))
  have hc : 0 < c := ha.trans hac
  have hlg := Real.log_nonneg (by exact_mod_cast Fintype.card_pos : 1 ≤ (Fintype.card G : ℝ))
  have hℓ : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * (2 * ℓ) = 32 * (2 * c + Real.log (Fintype.card G) + 1) :=
    div_mul_cancel₀ _ (by positivity)
  have heq : crossingRadius (Fintype.card G) (2 * ℓ) c = 9 / 4 * d := by
    unfold crossingRadius d
    push_cast
    ring
  rw [heq] at hw ⊢
  have hl : ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
      twistRatio (2 * ℓ) γ k a (c - 9 / 4 * d) ≤ ε := by
    intro γ k h
    refine le_trans ?_ hε
    refine he.twist_le (B := 2 * c) (b := c - 2 * d) (c := c - d) ha
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      (hlo _ _ (by linarith) (by linarith) (by linarith)) (by linarith only [hd'])
      (u := c - 9 / 4 * d) (by linarith) ⟨by linarith, by linarith⟩
      (hm _ (by linarith) (by linarith)) hK (by omega) hL h
  have hu : ∀ (γ : Fin 2 → Dual G) (k : Dual G),
      1 - twistRatio (2 * ℓ) γ k a (c + 9 / 4 * d) ≤ ε := by
    intro γ k
    refine le_trans ?_ hε
    refine he.one_sub_twist_le (B := 2 * c) (b := c + 2 * d) (c := c + d) ha
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      (hhi _ _ (by linarith) (by linarith)) (by linarith only [hd'])
      (u := c + 9 / 4 * d) (by linarith) ⟨by linarith, by linarith⟩
      (hm _ (by linarith) (by linarith)) hK hn hL γ k
  have hctrl : ∀ b ∈ Set.Icc (c - 9 / 4 * d) (c + 9 / 4 * d),
      ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a b :=
    fun b hb ↦ hm _ (by linarith [hb.1]) (by linarith [hb.2])
  refine ⟨by linarith, by positivity, hε0, fun b hb ↦ agree_of_control ha (by linarith [hb.1])
    hK hn hε (hctrl b hb), hl, hu, fun γ k h ↦ ?_, ?_⟩
  · exact twistRatio_strictMono (b := c - 9 / 4 * d) (c := c + 9 / 4 * d) ha
      (by linarith only [hl γ k h, hu γ k, hε1])
  intro b hb b' hb' hbb' γ k h γ' k'
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using twistRatio_product_le ha
    (by linarith [hb.1]) hbb' (hctrl b hb) (hctrl b' hb') hK hn hL h γ' k' hε

/-- The window and width estimates for all sufficiently large even tori. -/
def HasCrossover (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (a c : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ],
    Crossover G (2 * ℓ) a c (crossingRadius (Fintype.card G) (2 * ℓ) c)
      (Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64))

theorem hasCrossover_of_corner (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (ha : a = p * (4 * Real.log (Fintype.card G))) (hac : a < c) (he : IsBulkEnergy G a e)
    (hlo : ∀ x y, 0 ≤ x → x < y → y < c → 3 / 4 * (y - x) ≤ e y - e x)
    (hhi : ∀ x y, c < x → x < y → e y - e x ≤ 1 / 4 * (y - x)) :
    HasCrossover G a c := by
  have ha0 := hG.positive hp ha
  have ht : Tendsto (fun ℓ : ℕ ↦ ((2 * ℓ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_two_mul
  have hw := (tendsto_const_nhds (x := 72 * (2 * c + Real.log (Fintype.card G) + 1))).div_atTop ht
  have hε := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_div_const (by norm_num : (0 : ℝ) < 64))
  filter_upwards [eventually_control hp hG ha (by linarith : 0 < 2 * c),
    tendsto_two_mul.eventually (eventually_mixedBound_le (Fintype.card G)),
    hw.eventually (gt_mem_nhds (sub_pos.mpr hac)),
    hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 32] with ℓ hm h h1 h2 hsize inst
  refine crossover_of_corner he ha0 hac hlo hhi hsize h1 h (Real.exp_pos _).le ?_ hm
  simpa only [Function.comp_apply, neg_div] using h2

/-- **Thermal crossover at the end of topological order.** The electric coupling
is measured in units of `4 log q`. Each of the first three multiples works. -/
theorem exists_critical_crossover : ∃ q₀ : ℕ,
    ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasTopologicalOrder G a b)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        let a := k * (4 * Real.log (Fintype.card G))
        HasCrossover G a (a / lam) ∧ CriticalMeans G a (2 * (a / lam)) := by
  obtain ⟨C, q₀, -, hq₀, H⟩ := exists_corner_eq_end
  have hk : ∀ᶠ q : ℕ in atTop, ∀ k ∈ Icc 1 (3 : ℕ), IsLargeOrderFor q k :=
    (eventually_all_finset _).mpr fun k hk ↦
      eventually_isLargeOrderFor (Nat.cast_pos.mpr (mem_Icc.mp hk).1)
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.mp hk
  refine ⟨max q₀ (max 17 q₁), fun G _ _ _ hG ↦ ?_⟩
  have hG0 : q₀ ≤ Fintype.card G := by omega
  obtain ⟨lam, hlam, h1, h2, h3⟩ := H G hG0 _ rfl
  refine ⟨lam, hlam, h1, fun a b ha hb ↦ ⟨(h2 a b ha hb).1, fun h ↦ ((h2 a b ha hb).2 h).2⟩, ?_⟩
  intro k hk hk'
  let a := (k : ℝ) * (4 * Real.log (Fintype.card G))
  have hG' := hq₁ (Fintype.card G) (by omega) k (mem_Icc.mpr ⟨hk, hk'⟩)
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := hG'.positive hp rfl
  have hlam1 : lam < 1 := by
    have h5 : (4 : ℝ) < √(Fintype.card G) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      have : (17 : ℝ) ≤ Fintype.card G := by exact_mod_cast (show 17 ≤ Fintype.card G by omega)
      linarith
    have h6 : 4 / √(Fintype.card G) < 1 := (div_lt_one (by linarith)).2 h5
    linarith [(abs_le.1 h1).2]
  have hac : a < a / lam := (lt_div_iff₀ hlam).mpr (mul_lt_of_lt_one_right ha hlam1)
  obtain ⟨e, he, hlo, hhi, -⟩ := h3 a ha
  have hε := hq₀ _ hG0
  refine ⟨?_, criticalMeans_of_large hp hG' rfl (by positivity)⟩
  exact hasCrossover_of_corner hp hG' rfl hac (e := e) he
    (fun x y hx hxy hy ↦ (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
      (hlo x y hx hxy hy))
    (fun x y hx hxy ↦ (hhi x y hx hxy).trans (mul_le_mul_of_nonneg_right hε (by linarith)))

end LGT.AbelianPotts

end
