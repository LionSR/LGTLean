/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltyColouring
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

For terms on at most `s` sites that are connected in a graph of any dimension, there are such
coefficients with a bound that depends on the size of the balls of the graph only
(`LGT.IsGaussFamily.exists_power_protection_of_graph`). The choice of the decay rate is the lemma
`LGT.exists_decay_rate`.

## Main results

* `LGT.IsGaussFamily.exists_power_protection`, `LGT.IsGaussFamily.exists_exponential_protection`.
* `LGT.exists_decay_rate`, `LGT.IsGaussFamily.exists_power_protection_of_graph`.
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

/-- **The range of the separation and the time.** With a fixed decay rate the coefficients that
separate the charges on the regions with at most `R` sites protect for times of the order `e^R`, if
the strength is at least proportional to `R`: there are `C` and `a`, which depend on `g` and `M`
only, such that in the setting of `exists_power_protection`, for all `R` and all `λ ≥ a (R + 1)`,
`‖τ_t(K) - K‖ ≤ C ‖K‖ (1 / λ + |t| e^{-R})`. So `R = k ln λ` is enough for times small against
`λ^k`, and `R` proportional to `λ` gives times exponential in `λ`. -/
theorem exists_exponential_protection (g : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C a : ℝ, 0 ≤ C ∧ 1 ≤ a ∧ ∀ {V A ι : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V]
      [Fintype ι] {𝔄 : LocalNet ℂ V A} {G : V → A}, IsGaussFamily 𝔄 G → ∀ {T : ι → Finset V}
      {h : ι → A}, star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
      (∀ i, #(T i) ≤ 2) → (∀ x, #{i | x ∈ T i} ≤ g) → (∀ i, ‖h i‖ ≤ M) → ∀ {P : Finset V → Prop},
      (∀ i, P (T i)) → (∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) → ∀ {R : ℕ}
      {c : V → ℤ} {v : V}, (∀ Z, P Z → v ∈ Z → #Z ≤ R → Separates G (fun u ↦ (c u : ℝ)) Z v) →
      ∀ {K : A}, K ∈ 𝔄.region {v} → (∀ X, Commute X (G v) → Commute X K) →
      ∀ lam, a * (R + 1) ≤ lam → ∀ t : ℝ,
      ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t K - K‖ ≤
        C * ‖K‖ * (1 / lam + |t| * Real.exp (-R)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set J : ℝ := g * (Real.exp (2 * (2 : ℕ)) * M) with hJ
  have hJ0 : 0 ≤ J := by positivity
  set E := energyScale J 2 1 with hE
  have hE0 : 0 ≤ E := by
    rw [hE, energyScale]
    norm_num
    positivity
  refine ⟨2 * (E * Real.exp 1 + 10 * J), max 1 (E / Real.log 2), by positivity, le_max_left _ _, ?_⟩
  intro V A ι _ _ _ _ 𝔄 G hG T h hs hh hT2 hTg hM' P hP hPu R c v hsep K hK hKG lam hlam t
  have hR0 : (1 : ℝ) ≤ R + 1 := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have hl0 : 0 < lam := by
    have : (1 : ℝ) * 1 ≤ max 1 (E / Real.log 2) * (R + 1) :=
      mul_le_mul (le_max_left _ _) hR0 zero_le_one (by positivity)
    linarith
  set y : ℝ := (R + 1) / Real.log 2 with hy
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hlog]
    linarith
  have hn0 : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr hy1
  have hny : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy1)
  have hylog : y * Real.log 2 = R + 1 := div_mul_cancel₀ _ hlog.ne'
  have h1 := hG.linear_protection_of_terms_of_commute hs hh hl0 zero_le_one one_lt_two hn0 hJ0
    (fun x ↦ sum_mem_support_le zero_le_two hM (hTg x) (fun i _ ↦ hT2 i) fun i _ ↦ hM' i)
    (by
      calc _ ≤ y * E := by gcongr
        _ = E / Real.log 2 * (R + 1) := by rw [hy]; ring
        _ ≤ max 1 (E / Real.log 2) * (R + 1) := by gcongr; exact le_max_right _ _
        _ ≤ lam := hlam)
    (by
      rw [one_mul, ← hylog]
      gcongr) hP hPu hsep hK hKG t
  refine h1.trans ?_
  have h2 : (1 / 2 : ℝ) ^ ⌊y⌋₊ ≤ 2 * Real.exp (-R) := by
    refine (LocalSplitting.half_pow_floor_le y).trans ?_
    rw [mul_comm (Real.log 2), hylog]
    gcongr
    linarith
  have h3 : (0 : ℝ) ≤ 1 / lam := by positivity
  have h4 : 0 ≤ |t| * Real.exp (-R) := by positivity
  calc _ ≤ 2 * ‖K‖ * (E / lam * Real.exp (2 - 1) + 5 * |t| * (2 * Real.exp (-R)) * J) := by gcongr
    _ = 2 * ‖K‖ * (E * Real.exp 1 * (1 / lam) + 10 * J * (|t| * Real.exp (-R))) := by
        rw [show (2 - 1 : ℝ) = 1 by norm_num]
        ring
    _ ≤ 2 * ‖K‖ * ((E * Real.exp 1 + 10 * J) * (1 / lam + |t| * Real.exp (-R))) := by
        gcongr
        nlinarith [mul_nonneg (mul_nonneg hE0 (Real.exp_pos 1).le) h4, mul_nonneg hJ0 h3]
    _ = _ := by ring

end IsGaussFamily

/-! ### Any graph, and terms on any number of sites -/

/-- **The choice of the decay rate.** The bounds of the linear protection have the form
`(λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)}` with `J = J(κ₀)` and
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, for `κ' (R + 1) λ₁ ≤ λ ln 2`. Let `J ≤ S e^{s κ'}` for
`κ₀ = κ' + 1`, let `q ≥ 2 s` and `R + 1 ≥ q k + s`.
Then `κ' = (ln λ) / q` satisfies the condition for all large `λ`, and the bound is at most
`C (λ^{s/q} / λ + |t| / λ^k)`, where `C` and `λ₀` depend on `k`, `q`, `s`, `R` and `S` only. -/
theorem exists_decay_rate {k q s R : ℕ} (hq0 : 1 ≤ q) (hq : 2 * s ≤ q) (hR : q * k + s ≤ R + 1)
    {S : ℝ} (hS : 0 ≤ S) : ∃ C lam₀ : ℝ, 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ lam, lam₀ ≤ lam →
      ∃ κ : ℝ, Real.log 2 ≤ 2 * κ ∧ ∀ J, 0 ≤ J → J ≤ S * Real.exp (s * κ) →
        κ * (R + 1) / Real.log 2 * energyScale J (κ + 1) κ ≤ lam ∧ ∀ t : ℝ,
          energyScale J (κ + 1) κ / lam * Real.exp (κ + 1 - κ) +
            10 * |t| * J * Real.exp (-(κ * (R + 1))) ≤
              C * (lam ^ (s / q : ℝ) / lam + |t| / lam ^ k) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := (R + 1) / (q * Real.log 2) * (60 * Real.pi * S) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨60 * Real.pi * S * Real.exp 1 + 10 * S, max (2 ^ q) ((4 * a) ^ 4), by positivity,
    (one_le_pow₀ one_le_two).trans (le_max_left _ _), fun lam hlam ↦ ?_⟩
  have hl2 : (2 : ℝ) ^ q ≤ lam := (le_max_left _ _).trans hlam
  have hl1 : 1 ≤ lam := (one_le_pow₀ one_le_two).trans hl2
  have hl0 : 0 < lam := one_pos.trans_le hl1
  set κ : ℝ := Real.log lam / q with hκ
  have hκ2 : Real.log 2 ≤ κ := by
    rw [hκ, le_div_iff₀ hq', mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hl2
  have hκ0 : 0 ≤ κ := hlog.le.trans hκ2
  refine ⟨κ, by linarith, fun J hJ0 hJ ↦ ?_⟩
  set F : ℝ := lam ^ (s / q : ℝ) with hF
  have hFκ : Real.exp (s * κ) = F := by
    rw [hF, Real.rpow_def_of_pos hl0, hκ]
    congr 1
    ring
  have hF0 : 0 < F := Real.rpow_pos_of_pos hl0 _
  rw [hFκ] at hJ
  have hscale : energyScale J (κ + 1) κ ≤ 60 * Real.pi * S * F := by
    rw [energyScale, add_sub_cancel_left, div_one]
    have h1 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc _ ≤ 60 * Real.pi * 1 * (S * F) := by gcongr
      _ = _ := by ring
  have hscale0 : 0 ≤ energyScale J (κ + 1) κ := by
    rw [energyScale, add_sub_cancel_left, div_one]
    positivity
  refine ⟨?_, fun t ↦ ?_⟩
  · -- `ln λ ≤ 4 λ^{1/4}` and `F ≤ λ^{1/2}`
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
    have h2 : F ≤ z ^ 2 := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le, hF]
      refine Real.rpow_le_rpow_of_exponent_le hl1 ?_
      have : (2 : ℝ) * s ≤ q := by exact_mod_cast hq
      rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, div_le_iff₀ hq']
      linarith
    have h3 : 4 * a ≤ z := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hz0.le ?_
      rw [hz4]
      exact (le_max_right _ _).trans hlam
    have hln : 0 ≤ Real.log lam := Real.log_nonneg hl1
    calc _ ≤ κ * (R + 1) / Real.log 2 * (60 * Real.pi * S * F) := by gcongr
      _ = Real.log lam * a * F := by
          rw [hκ, ha]
          field_simp
      _ ≤ (4 * z) * a * z ^ 2 := by gcongr
      _ = (4 * a) * z ^ 3 := by ring
      _ ≤ z * z ^ 3 := by gcongr
      _ = lam := by rw [← hz4]; ring
  · have h1 : F * Real.exp (-(κ * (R + 1))) ≤ 1 / lam ^ k := by
      have h2 : Real.exp (-(k * Real.log lam)) = 1 / lam ^ k := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hl0, one_div]
      rw [← hFκ, ← Real.exp_add, ← h2]
      refine Real.exp_le_exp.mpr ?_
      have h3 : Real.log lam = q * κ := by
        rw [hκ]
        field_simp
      have h4 : (q * k + s : ℝ) ≤ R + 1 := by exact_mod_cast hR
      rw [h3]
      nlinarith
    have h5 : 10 * |t| * J * Real.exp (-(κ * (R + 1))) ≤ 10 * S * (|t| / lam ^ k) := by
      calc _ ≤ 10 * |t| * (S * F) * Real.exp (-(κ * (R + 1))) := by gcongr
        _ = 10 * |t| * S * (F * Real.exp (-(κ * (R + 1)))) := by ring
        _ ≤ 10 * |t| * S * (1 / lam ^ k) := by gcongr
        _ = _ := by ring
    have h6 : energyScale J (κ + 1) κ / lam * Real.exp (κ + 1 - κ) ≤
        60 * Real.pi * S * Real.exp 1 * (F / lam) := by
      rw [add_sub_cancel_left]
      calc _ ≤ 60 * Real.pi * S * F / lam * Real.exp 1 := by gcongr
        _ = _ := by ring
    have h7 : 0 ≤ F / lam := by positivity
    have h8 : 0 ≤ |t| / lam ^ k := by positivity
    have h9 : 0 ≤ 60 * Real.pi * S * Real.exp 1 := by positivity
    nlinarith [mul_nonneg h9 h8, mul_nonneg hS h7]

namespace IsGaussFamily

/-- **Protection for times of the order `λ^k` on a graph, uniformly in the volume.** Let every ball
of radius `R - 1` of the graph `Γ` have at most `N` vertices, `R + 1 ≥ q k + s`, `q ≥ 2 s`, and let
the values of every `G_u` lie in an interval of length less than `m`. There are integer coefficients
`1 ≤ c_v ≤ m^{N - 1}`, which depend on `Γ`, `m` and `R` only, such that for all self-adjoint
`H = Σ_i h_i` with terms of norm at most `M` on connected sets of at most `s` vertices, at most `g`
of them at every vertex, for `λ ≥ λ₀` and all `t`, under `λ Σ_v c_v G_v + H`,
`‖τ_t(K) - K‖ ≤ 2 C ‖K‖ (λ^{s/q} / λ + |t| / λ^k)` for the operators `K` at the vertex `v` that
commute with all operators commuting with `G_v`. The constants `C` and `λ₀` depend on `k`, `q`, `s`,
`R`, `g` and `M` only. -/
theorem exists_power_protection_of_graph {k q s R : ℕ} (hq0 : 1 ≤ q) (hq : 2 * s ≤ q)
    (hR : q * k + s ≤ R + 1) (hR1 : 1 ≤ R) (g : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ {V A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V]
      {𝔄 : LocalNet ℂ V A} {G : V → A}, IsGaussFamily 𝔄 G → ∀ {m : ℤ}, 1 ≤ m →
      (∀ u, ∀ μ ∈ spectrum ℝ (G u), ∀ ν ∈ spectrum ℝ (G u), |μ - ν| < m) →
      ∀ (Γ : SimpleGraph V) {N : ℕ}, (∀ x, #(graphBall Γ x (R - 1)) ≤ N) →
      ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
        ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A},
          star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
          (∀ i, IsConnectedIn Γ (T i)) → (∀ i, #(T i) ≤ s) → (∀ x, #{i | x ∈ T i} ≤ g) →
          (∀ i, ‖h i‖ ≤ M) → ∀ {v : V} {K : A}, K ∈ 𝔄.region {v} →
          (∀ X, Commute X (G v) → Commute X K) → ∀ lam, lam₀ ≤ lam → ∀ t : ℝ,
          ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t K - K‖ ≤
            2 * C * ‖K‖ * (lam ^ (s / q : ℝ) / lam + |t| / lam ^ k) := by
  obtain ⟨C, lam₀, hC, hlam₀, hr⟩ := exists_decay_rate hq0 hq hR
    (show 0 ≤ g * M * Real.exp s by positivity)
  refine ⟨C, lam₀, hC, hlam₀, ?_⟩
  intro V A _ _ _ 𝔄 G hG m hm1 hm Γ N hN
  obtain ⟨c, hc, h1⟩ := hG.exists_linear_protection_of_commute hm1 hm Γ hR1 hN
  refine ⟨c, hc, ?_⟩
  intro ι _ T h hs hh hT hTs hTg hhM v K hK hKG lam hlam t
  obtain ⟨κ, hκ, h2⟩ := hr lam hlam
  have hκ0 : 0 ≤ κ := by linarith [Real.log_pos one_lt_two]
  set J : ℝ := g * (Real.exp ((κ + 1) * s) * M) with hJ
  have hJ0 : 0 ≤ J := by positivity
  obtain ⟨h3, h4⟩ := h2 J hJ0 (le_of_eq (by
    rw [hJ, show (κ + 1) * s = s * κ + s by ring, Real.exp_add]
    ring))
  refine (h1 hs hh hT (one_pos.trans_le (hlam₀.trans hlam)) hκ (lt_add_one κ) hJ0
    (fun x ↦ sum_mem_support_le (by positivity) hM (hTg x) (fun i _ ↦ hTs i) fun i _ ↦ hhM i)
    h3 hK hKG t).trans ?_
  calc _ ≤ 2 * ‖K‖ * (C * (lam ^ (s / q : ℝ) / lam + |t| / lam ^ k)) := by gcongr; exact h4 t
    _ = _ := by ring

end IsGaussFamily

end LGT
