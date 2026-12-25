/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltyLattice

/-!
# Protection for times of any power of the strength, with bounded coefficients

The linear protection `λ Σ_v c_v G_v` conserves the charge `G_v` at every vertex if the integer
coefficients `c` separate the values of the charges on the connected regions with at most `R`
vertices (`LGTLean.Reduction.GaussPenaltyConservation`). The bounds there have a free decay rate
`κ'` of the interactions. This file chooses `κ' = (ln λ) / q`, which grows with the strength `λ`.
For terms `h_i` on at most two sites, `R = q k + 1` and `λ ≥ λ₀`,
```
‖τ_t(K) - K‖ ≤ C ‖K‖ (λ^{1/q} / λ + |t| / λ^k),
```
(`LGT.IsGaussFamily.exists_power_protection`), where `C` and `λ₀` depend only on `k`, `q`, the
strength of the terms and the number of terms at a site, and **not on the number of sites**. So for
every power `k` there is a finite range `R` such that coefficients that separate the charges on the
regions with at most `R` vertices protect them for times that are small against `λ^k`. They can be
bounded and periodic. The number `q ≥ 2` is arbitrary, and the first term is close to `1 / λ` for
large `q`.

This is a consequence of `LGT.IsGaussFamily.linear_protection_of_terms_of_commute`.

## Main results

* `LGT.IsGaussFamily.exists_power_protection`.
-/

open Finset NormedSpace

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

namespace IsGaussFamily

/-- **Protection for times of the order `λ^k`, uniformly in the volume.** For all `k ≥ 1`, `q ≥ 2`,
`g` and `M` there are `C` and `λ₀` with the following property. Let `H = Σ_i h_i` with terms of norm
at most `M` on at most two sites, at most `g` of them at every site, let the supports belong to a
class `P` of regions that is closed under unions of regions that meet, and let the integer
coefficients `c` separate the values of `G_v` on the regions of this class with at most `q k + 1`
sites that contain `v`. Then for every `K` in the region `{v}` that commutes with all operators
commuting with `G_v`, for all `λ ≥ λ₀` and all `t`,
`‖τ_t(K) - K‖ ≤ C ‖K‖ (λ^{1/q} / λ + |t| / λ^k)` under `λ Σ_v c_v G_v + H`. -/
theorem exists_power_protection {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (g : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ {V A ι : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V]
      [Fintype ι] {𝔄 : LocalNet ℂ V A} {G : V → A}, IsGaussFamily 𝔄 G → ∀ {T : ι → Finset V}
      {h : ι → A}, star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
      (∀ i, #(T i) ≤ 2) → (∀ x, #{i | x ∈ T i} ≤ g) → (∀ i, ‖h i‖ ≤ M) → ∀ {P : Finset V → Prop},
      (∀ i, P (T i)) → (∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) → ∀ {c : V → ℤ}
      {v : V}, (∀ Z, P Z → v ∈ Z → #Z ≤ q * k + 1 → Separates G (fun u ↦ (c u : ℝ)) Z v) →
      ∀ {K : A}, K ∈ 𝔄.region {v} → (∀ X, Commute X (G v) → Commute X K) → ∀ lam, lam₀ ≤ lam →
      ∀ t : ℝ, ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t K - K‖ ≤
        C * ‖K‖ * (lam ^ (1 / q : ℝ) / lam + |t| / lam ^ k) := by
  have hq0 : (0 : ℝ) < q := by positivity
  -- the strength of the terms at a site is `S E²` with `E = e^{κ'}`
  set S : ℝ := g * M * Real.exp 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set a : ℝ := (q * k + 2) / (q * Real.log 2) * (60 * Real.pi * S) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨2 * (60 * Real.pi * S * Real.exp 1 + 10 * S), max 2 ((4 * a) ^ 4), by positivity,
    one_le_two.trans (le_max_left _ _), ?_⟩
  intro V A ι _ _ _ _ 𝔄 G hG T h hs hh hT2 hTg hM' P hP hPu c v hsep K hK hKG lam hlam t
  have hl2 : 2 ≤ lam := (le_max_left _ _).trans hlam
  have hl0 : 0 < lam := two_pos.trans_le hl2
  have hl1 : 1 ≤ lam := one_le_two.trans hl2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set κ : ℝ := Real.log lam / q with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (Real.log_nonneg hl1) hq0.le
  set E : ℝ := lam ^ (1 / q : ℝ) with hE
  have hEκ : Real.exp κ = E := by
    rw [hE, Real.rpow_def_of_pos hl0, hκ]
    congr 1
    ring
  have hE1 : 1 ≤ E := Real.one_le_rpow hl1 (by positivity)
  have hE0 : 0 < E := one_pos.trans_le hE1
  -- `e^{κ' (R + 1)} = λ^k E²`
  have hpow : Real.exp (κ * (q * k + 1 + 1)) = lam ^ k * E ^ 2 := by
    rw [show κ * (q * k + 1 + 1) = k * Real.log lam + (2 : ℕ) * κ by
      rw [hκ]; field_simp; push_cast; ring, Real.exp_add, Real.exp_natCast_mul,
      Real.exp_natCast_mul, Real.exp_log hl0, hEκ]
  set y : ℝ := κ * (q * k + 1 + 1) / Real.log 2 with hy
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hlog, one_mul]
    have h1 : Real.log lam * k ≤ κ * (q * k + 1 + 1) := by
      rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hq0]
      nlinarith [Real.log_nonneg hl1]
    have h2 : Real.log 2 ≤ Real.log lam := Real.log_le_log two_pos hl2
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  set n : ℕ := ⌊y⌋₊ with hn
  have hn0 : 0 < n := Nat.floor_pos.mpr hy1
  have hny : (n : ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy1)
  have hnR : n * Real.log 2 ≤ κ * ((q * k + 1 : ℕ) + 1) := by
    have := mul_le_mul_of_nonneg_right hny hlog.le
    rw [hy, div_mul_cancel₀ _ hlog.ne'] at this
    exact_mod_cast this
  have hhalf : (1 / 2 : ℝ) ^ n ≤ 2 / (lam ^ k * E ^ 2) := by
    have h1 : y < n + 1 := Nat.lt_floor_add_one y
    have h2 : lam ^ k * E ^ 2 ≤ 2 ^ (n + 1) := by
      rw [← hpow, ← Real.exp_log (show (0 : ℝ) < 2 ^ (n + 1) by positivity), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right h1.le hlog.le
      rw [hy, div_mul_cancel₀ _ hlog.ne'] at this
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity), one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    rwa [pow_succ (2 : ℝ) n] at h2
  -- the strength and the energy scale
  have hJ : (g : ℝ) * (Real.exp ((κ + 1) * (2 : ℕ)) * M) = S * E ^ 2 := by
    rw [show (κ + 1) * (2 : ℕ) = (2 : ℕ) * κ + 2 by push_cast; ring, Real.exp_add,
      Real.exp_natCast_mul, hEκ, hS]
    ring
  have hscale : energyScale (S * E ^ 2) (κ + 1) κ = 60 * Real.pi * S * E := by
    rw [energyScale, Real.exp_neg, hEκ]
    field_simp
    ring
  have hlam' : n * energyScale (S * E ^ 2) (κ + 1) κ ≤ lam := by
    rw [hscale]
    -- `ln λ ≤ 4 λ^{1/4}` and `E ≤ λ^{1/2}`
    set z : ℝ := lam ^ (1 / 4 : ℝ) with hz
    have hz0 : 0 < z := Real.rpow_pos_of_pos hl0 _
    have hz4 : z ^ 4 = lam := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
      norm_num
    have h1 : Real.log lam ≤ 4 * z := by
      rw [← hz4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hz0
      push_cast
      linarith
    have h2 : E ≤ z ^ 2 := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le, hE]
      refine Real.rpow_le_rpow_of_exponent_le hl1 ?_
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
      exact one_div_le_one_div_of_le two_pos this
    have h3 : 4 * a ≤ z := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hz0.le ?_
      rw [hz4]
      exact (le_max_right _ _).trans hlam
    have h4 : n * (60 * Real.pi * S * E) ≤ Real.log lam * a * E := by
      calc _ ≤ y * (60 * Real.pi * S * E) := by gcongr
        _ = _ := by
          rw [hy, hκ, ha]
          field_simp
          ring
    calc _ ≤ Real.log lam * a * E := h4
      _ ≤ (4 * z) * a * z ^ 2 := by gcongr
      _ = (4 * a) * z ^ 3 := by ring
      _ ≤ z * z ^ 3 := by gcongr
      _ = lam := by rw [← hz4]; ring
  have h1 := hG.linear_protection_of_terms_of_commute hs hh hl0 hκ0 (lt_add_one κ) hn0
    (by positivity : 0 ≤ S * E ^ 2) (fun x ↦ (sum_mem_support_le (by positivity) hM (hTg x)
      (fun i _ ↦ hT2 i) fun i _ ↦ hM' i).trans_eq hJ) hlam' hnR hP hPu hsep hK hKG t
  refine h1.trans ?_
  rw [hscale, add_sub_cancel_left]
  have h2 : 5 * |t| * (1 / 2) ^ n * (S * E ^ 2) ≤ 10 * S * (|t| / lam ^ k) := by
    calc _ ≤ 5 * |t| * (2 / (lam ^ k * E ^ 2)) * (S * E ^ 2) := by gcongr
      _ = _ := by
        field_simp
        ring
  have h3 : 0 ≤ E / lam := by positivity
  have h4 : 0 ≤ |t| / lam ^ k := by positivity
  have h5 : 0 ≤ 60 * Real.pi * S * Real.exp 1 := by positivity
  calc _ ≤ 2 * ‖K‖ * (60 * Real.pi * S * Real.exp 1 * (E / lam) + 10 * S * (|t| / lam ^ k)) := by
        have h6 : 60 * Real.pi * S * E / lam * Real.exp 1 =
            60 * Real.pi * S * Real.exp 1 * (E / lam) := by ring
        rw [h6]
        gcongr
    _ ≤ 2 * ‖K‖ * ((60 * Real.pi * S * Real.exp 1 + 10 * S) * (E / lam + |t| / lam ^ k)) := by
        gcongr
        nlinarith [mul_nonneg h5 h4, mul_nonneg hS0 h3]
    _ = _ := by ring

end IsGaussFamily

end LGT
