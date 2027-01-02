/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldGap
import LGTLean.Examples.TwoFieldStuck

/-!
# One ground state with a gap at every field but one

The theory in two fields of a finite group `G` with `q` elements, abelian or not, on the `L × L`
torus, `L = 2 ℓ`:

`H = a Σ_e (1 - P_e) + b Σ_p (1 - [g_p = 1]) + J Σ_v (1 - P_v) + h Σ_e (1 - [g_e = 1])`,

where `P_e` and `P_v` are the means over a link and over the gauge transformations at a
vertex. Let `h_c` be the field at which the slope of the energy per vertex jumps.

* `LGT.GroupElement.hasGap_of_slope`: one ground state with a gap `g`, if the difference of the
  lowest energies for `h` and for a field at the distance `λ` is that of one regime, up to
  `λ L² / 32`.
* `LGT.GroupElement.exists_gap_of_corner`: the same on both sides of a corner of the energy.
* `LGT.GroupElement.exists_corner_gap`, and without the energy
  `LGT.GroupElement.exists_gap_of_ne`: **for a group of large order and every `h ≠ h_c` there is
  one ground state with the gap `s / (2 ^ 22 K)` on all tori of even size `L ≥ L₀(h)`**, which does
  not depend on `L`, `q` or `h`, if the quotients of the couplings are at most `K` and
  `s ≤ K (2a - b)`, `s` the least coupling, so that the small fields are in the confined regime; and
  for every `g > 0` there are fields arbitrarily near `h_c` and arbitrarily large tori without a gap
  `g`.

Two copies of a history of events cannot be exchanged only if they are in different regimes on each
of `M₀ / 4` layers, for a time `M₀`. Then one of them is in the regime that is not that of the
ground state for a part of the time and the whole torus, and this costs the energy `λ L²` times
the time. There is no bound for `L₀(h)` here: it comes from the convergence of the energy per
vertex. In the last statement the tori may have an odd size.
-/

open Finset Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-- **One ground state with a gap from the slope of the energy.** -/
theorem hasGap_of_slope {t a b J h τ M v lam g E₀ E₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (horder : τ * b / 2 + Real.log (Fintype.card G) < 2 * (τ * a / 2)) (hg : 0 < g) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (htv : 18 / t ≤ v ^ 81) (hv2 : 8829 ^ 16 * v ^ 12 ≤ Real.exp (-(16 * (g * τ))))
    (ht2 : 2 ^ 32 * (18 / t) ≤ Real.exp (-(16 * (g * τ)))) (hlam : 0 ≤ lam) (κ : Bool)
    (hh' : 0 ≤ h + bif κ then lam else -lam) (hL : 32 * g ≤ lam * (2 * ℓ) ^ 2)
    {f f' : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)}
    (hf : IsLowest a b J h E₀ f) (hf' : IsLowest a b J (h + bif κ then lam else -lam) E₁ f')
    (hslope : E₀ + (bif κ then 2 * lam else 0) * (2 * (ℓ : ℝ)) ^ 2 ≤
      E₁ + lam * (2 * ℓ) ^ 2 / 32) : HasGap G (2 * ℓ) a b J h g := by
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (G := G) (Λ := squareTorus (2 * ℓ))
    (plaq := squareTorusPlaquettes (2 * ℓ)) ha hb hJ.le hh
  obtain ⟨l', Ω', hΩ', hl'⟩ := exists_pos_eigenvector (G := G) (Λ := squareTorus (2 * ℓ))
    (plaq := squareTorusPlaquettes (2 * ℓ)) ha hb hJ.le hh'
  have h1 := lowest_eq_sub ha.le hb hJ.le hh hΩ hl hf.ne_zero hf.energy hf.lowest
  have h2 := lowest_eq_sub ha.le hb hJ.le hh' hΩ' hl' hf'.ne_zero hf'.energy hf'.lowest
  have hcard : (Fintype.card ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) : ℝ) =
      2 * (2 * (ℓ : ℝ)) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have h3 := stuckBound_torus (G := G) (ℓ := ℓ) hτ ha hb hJ hh H
    (eventually_hasEnergy_two (by positivity) (by positivity) (by positivity) horder) hg.le hv hv1
      htv hv2 ht2 hlam κ hL (l := l) (l' := l') (by
        rw [h1, h2, totalCoupling, totalCoupling, hcard]
        cases κ <;> simp only [Bool.cond_false, Bool.cond_true] at hslope ⊢ <;> linarith)
      hΩ hΩ' hl hl'
  rw [h1] at h3
  refine hasGap_of_finrank_le_one hg hf fun W hW ↦ ?_
  exact finrank_le_of_stuckBound one_pos ha hb hJ.le hh linkList_ne_nil hf.ne_zero hf.energy
    hf.lowest hg hτ h3 W (by simpa using hW)

end Torus

/-- The conditions on the order of the group. -/
theorem exists_order_one_level {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    (1 : ℝ) < q ∧ 51 * (8 * K ^ 2 * Real.log q) ≤ ((q : ℝ) ^ (1 / 1024 : ℝ)) ^ 8 ∧
      K ≤ (q : ℝ) ^ (1 / 200 : ℝ) ∧
      18 / (q : ℝ) ^ (1 / 1024 : ℝ) ≤ ((q : ℝ) ^ (-(1 / 90000) : ℝ)) ^ 81 ∧
      8829 ^ 16 * ((q : ℝ) ^ (-(1 / 90000) : ℝ)) ^ 12 ≤ (q : ℝ) ^ (-(1 / 16384) : ℝ) ∧
      2 ^ 32 * (18 / (q : ℝ) ^ (1 / 1024 : ℝ)) ≤ (q : ℝ) ^ (-(1 / 16384) : ℝ) := by
  have h0 : ∀ C δ : ℝ, 0 < δ → ∀ᶠ q : ℕ in atTop, C ≤ (q : ℝ) ^ δ := fun C δ hδ ↦
    ((tendsto_rpow_atTop hδ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _)
  obtain ⟨q₁, hq₁⟩ := exists_order_two_levels hK
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1 ((h0 K (1 / 200) (by norm_num)).and
    ((h0 18 (1 / 1024 - 81 / 90000) (by norm_num)).and
      ((h0 (8829 ^ 16) (12 / 90000 - 1 / 16384) (by norm_num)).and
        (h0 (2 ^ 32 * 18) (1 / 1024 - 1 / 16384) (by norm_num)))))
  refine ⟨max q₁ q₂, fun q hq ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := hq₁ q ((le_max_left _ _).trans hq)
  obtain ⟨h4, h5, h6, h7⟩ := hq₂ q ((le_max_right _ _).trans hq)
  have hq0 : (0 : ℝ) < q := by linarith
  have key : ∀ {C x y : ℝ}, C ≤ (q : ℝ) ^ (x - y) → C * (q : ℝ) ^ (-x) ≤ (q : ℝ) ^ (-y) :=
    fun {C x y} h ↦ (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by
      rw [← Real.rpow_add hq0]
      congr 1
      ring)
  have e1 : ∀ C : ℝ, C / (q : ℝ) ^ (1 / 1024 : ℝ) = C * (q : ℝ) ^ (-(1 / 1024) : ℝ) := fun C ↦ by
    rw [Real.rpow_neg hq0.le, div_eq_mul_inv]
  have e2 : ∀ n : ℕ, ((q : ℝ) ^ (-(1 / 90000) : ℝ)) ^ n = (q : ℝ) ^ (-(n / 90000) : ℝ) := fun n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1
    ring
  refine ⟨h1, h3, h4, ?_, ?_, ?_⟩
  · rw [e1, e2]
    exact key (by exact_mod_cast h5)
  · rw [e2]
    exact key (by exact_mod_cast h6)
  · rw [e1, ← mul_assoc]
    exact key h7

/-- **One ground state with a gap on both sides of a corner of the energy.** -/
theorem exists_gap_of_corner {G : Type*} [Group G] [Fintype G] [DecidableEq G] {K s a b J : ℝ}
    (hK : 1 ≤ K) (h1 : (1 : ℝ) < Fintype.card G)
    (h2 : 51 * (8 * K ^ 2 * Real.log (Fintype.card G)) ≤
      ((Fintype.card G : ℝ) ^ (1 / 1024 : ℝ)) ^ 8)
    (h4 : 18 / (Fintype.card G : ℝ) ^ (1 / 1024 : ℝ) ≤
      ((Fintype.card G : ℝ) ^ (-(1 / 90000) : ℝ)) ^ 81)
    (h5 : 8829 ^ 16 * ((Fintype.card G : ℝ) ^ (-(1 / 90000) : ℝ)) ^ 12 ≤
      (Fintype.card G : ℝ) ^ (-(1 / 16384) : ℝ))
    (h6 : 2 ^ 32 * (18 / (Fintype.card G : ℝ) ^ (1 / 1024 : ℝ)) ≤
      (Fintype.card G : ℝ) ^ (-(1 / 16384) : ℝ))
    (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b) (hsJ : s ≤ J) (haK : a ≤ K * s) (hJK : J ≤ K * s)
    (hab : s ≤ K * (2 * a - b)) {e : ℝ → ℝ} {h_c : ℝ}
    (he : ∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) (hc0 : 0 < h_c)
    (hj1 : ∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - 1 / 128) * (y - x) ≤ e y - e x)
    (hj2 : ∀ x y, h_c < x → x < y → e y - e x ≤ 2 * (1 / 128) * (y - x)) {h : ℝ} (hh : 0 ≤ h)
    (hne : h ≠ h_c) : ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K)) := by
  have hK0 : 0 < K := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  -- a field between `h` and `h_c`
  obtain ⟨κ, lam, hlam, hh', hsl⟩ : ∃ (κ : Bool) (lam : ℝ), 0 < lam ∧
      0 ≤ h + (bif κ then lam else -lam) ∧ e h + (bif κ then 2 * lam else 0) ≤
        e (h + bif κ then lam else -lam) + lam / 64 := by
    rcases lt_or_gt_of_ne hne with h7 | h7
    · refine ⟨true, (h_c - h) / 2, by linarith, ?_, ?_⟩
      · simp only [Bool.cond_true]
        linarith
      · have := hj1 h (h + (h_c - h) / 2) hh (by linarith) (by linarith)
        simp only [Bool.cond_true]
        linarith
    · refine ⟨false, (h - h_c) / 2, by linarith, ?_, ?_⟩
      · simp only [Bool.cond_false]
        linarith
      · have := hj2 (h + -((h - h_c) / 2)) h (by linarith) (by linarith)
        simp only [Bool.cond_false]
        linarith
  set h' := h + bif κ then lam else -lam with hh'd
  obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb.le hh
  obtain ⟨E', hE'⟩ := exists_states (G := G) ha hJ hb.le hh'
  have h7 := (he h hh E hE).sub (he h' hh' E' hE')
  have h8 : ∀ᶠ L : ℕ in atTop, E L / (L : ℝ) ^ 2 - E' L / (L : ℝ) ^ 2 < e h - e h' + lam / 64 :=
    h7.eventually (gt_mem_nhds (by linarith))
  set g := s / (2 ^ 22 * K) with hg
  have hg0 : 0 < g := by positivity
  have h9 : ∀ᶠ L : ℕ in atTop, 32 * g / lam ≤ (L : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h8.and h9)
  refine ⟨L₀, fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h10, h11⟩ := hL₀ _ hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (NeZero.pos ℓ)
  have hℓ2 : 2 ≤ 2 * ℓ := by have := NeZero.pos ℓ; omega
  obtain ⟨f, hf⟩ := hE (2 * ℓ) hℓ2
  obtain ⟨f', hf'⟩ := hE' (2 * ℓ) hℓ2
  push_cast at h10 h11
  have hV : (0 : ℝ) < (2 * ℓ) ^ 2 := by positivity
  set lq := Real.log (Fintype.card G : ℝ) with hlq
  have hlq0 : 0 < lq := Real.log_pos h1
  have hq0 : (0 : ℝ) < Fintype.card G := by linarith
  set τ := 16 * K * lq / s with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨H, horder⟩ := isLarge_scale hK h1 h2 hs hsa hsb hsJ haK hJK hab hτ
  have hexp : (Fintype.card G : ℝ) ^ (-(1 / 16384) : ℝ) = Real.exp (-(16 * (g * τ))) := by
    have h12 : g * τ = lq / 2 ^ 18 := by
      rw [hg, hτ]
      field_simp
      norm_num
    rw [Real.rpow_def_of_pos hq0, h12]
    congr 1
    change lq * _ = _
    ring
  rw [hexp] at h5 h6
  refine hasGap_of_slope hτ0 ha hb.le hJ hh H horder hg0 (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)) h4 h5 h6 hlam.le κ hh' ?_ hf hf' ?_
  · rw [div_le_iff₀ hlam] at h11
    have h12 : (2 * ℓ : ℝ) ≤ (2 * ℓ) ^ 2 := by nlinarith
    have h13 := mul_le_mul_of_nonneg_left h12 hlam.le
    linarith
  · rw [← sub_div, div_lt_iff₀ hV] at h10
    have h12 := mul_le_mul_of_nonneg_right hsl hV.le
    linarith

/-- **The corner of the energy and the gap.** The lowest energy per vertex has a limit `e h` with one
corner `h_c`: its slopes are at least `2 (1 - 1/128)` before `h_c` and at most `2/128` after it. At
every field `h ≠ h_c` there is one ground state with the gap `s / (2 ^ 22 K)` on all tori of large
even size. For every `g > 0` there are fields near `h_c` and large tori without a gap `g`. -/
theorem exists_corner_gap {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - 1 / 128) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * (1 / 128) * (y - x)) ∧
      0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      (∀ h : ℝ, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
      ∀ g r : ℝ, 0 < g → 0 < r → ∀ L₀ : ℕ, ∃ h : ℝ, |h - h_c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧ L ≠ 0 ∧
        ∀ [NeZero L], ¬ HasGap G L a b J h g := by
  obtain ⟨q₁, hq₁⟩ := exists_order_one_level hK
  obtain ⟨q₂, hq₂⟩ := exists_corner_field (ε := 1 / 128) (by norm_num) (by norm_num)
  refine ⟨max q₁ q₂, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq₁ _ ((le_max_left _ _).trans hG)
  have hK0 : 0 < K := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have hba : b ≤ 2 * a := by
    have := (pos_iff_pos_of_mul_pos (hs.trans_le hab)).1 hK0
    linarith
  obtain ⟨e, h_c, he, -, hc1, hc0, hj1, hj2, -⟩ := hq₂ G ((le_max_right _ _).trans hG) a b J ha hb
    hJ ((max_le haK hJK).trans (mul_le_mul h3 (le_min (le_min hsa hsb) hsJ) hs.le (by positivity)))
  rw [min_eq_right hba] at hc1
  exact ⟨e, h_c, he, hj1, hj2, hc0, hc1, fun h hh hne ↦ exists_gap_of_corner hK h1 h2 h4 h5 h6 hs
    hsa hsb hsJ haK hJK hab he hc0 hj1 hj2 hh hne, fun g r hg hr L₀ ↦
      exists_not_hasGap_of_corner ha hb hJ (by norm_num) he hc0 hj1 hj2 hg hr L₀⟩

/-- **One ground state with a gap at every field `h ≠ h_c`**, on all tori of large even size. For
every `g > 0` there are fields near `h_c` and large tori without a gap `g`. -/
theorem exists_gap_of_ne {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ h_c : ℝ, 0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      (∀ h : ℝ, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
      ∀ g r : ℝ, 0 < g → 0 < r → ∀ L₀ : ℕ, ∃ h : ℝ, |h - h_c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧ L ≠ 0 ∧
        ∀ [NeZero L], ¬ HasGap G L a b J h g := by
  obtain ⟨q₀, hq₀⟩ := exists_corner_gap hK
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  obtain ⟨-, h_c, -, -, -, h⟩ := hq₀ G hG s a b J hs hsa hsb hsJ haK hJK hab
  exact ⟨h_c, h⟩

end LGT.GroupElement

end
