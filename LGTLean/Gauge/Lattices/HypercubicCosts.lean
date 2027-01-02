/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBadCubes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The cost of a bad cube for given couplings

Let `a`, `b`, `J`, `h` be the couplings of the electric term, of the plaquettes, of the charges and
of the field. In a slab of the length `τ` with `r` steps the rates and weights of
`LGTLean/Gauge/Lattices/HypercubicBadCubes.lean` are

`x = τ a / (r q)`, `y = τ J / (r q)`, `β = e^{τ b / r}`, `η ^ k = e^{τ h / r}`.

`LGT.Hypercubic.exists_costs`: **for every `d ≥ 2`, `K` and `v > 0` there are `T ≥ T₀` and `q₀` such
that for `q ≥ q₀`, `0 < μ ≤ a, b, J` and `a, J ≤ K μ`, `h ≥ 0` and the length `τ = T / μ` the
hypotheses of the estimate hold and the cost of a bad cube is at most `v`**, for large tori and
short steps. The length of the slab does not depend on `q`.

*Proof.* A wrong type costs `e^{- c τ μ}` and a variable without an update too, with a number `c`
that depends on `d`. This fixes `T`. Then `z = 1 / (2 τ (d a + J))`, so the choice of the places
costs a factor `e`, and the cost `ε` of a cube next to a bound run is a number that depends on `v`
only. A large `q` pays for it.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.Hypercubic

/-- A number that bounds all exponents. -/
def expo (d : ℕ) : ℝ := 2 ^ (d + 2) * (vertexDegree d + 1)

theorem expo_pos (d : ℕ) : 0 < expo d := by unfold expo; positivity

theorem exp_half_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.exp (s / 2) ≤ 1 + s := by
  have h2 := Real.abs_exp_sub_one_le (x := s / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ s / 2)] at h2
  have h3 := abs_le.1 h2
  linarith

theorem exp_half_pow_le {s : ℝ} {r : ℕ} (hr : 0 < r) (h0 : 0 ≤ s) (h1 : s ≤ r) :
    Real.exp (s / 2) ≤ (1 + s / r) ^ r := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h2 := exp_half_le (s := s / r) (by positivity) ((div_le_one hr0).2 h1)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le h2 r)
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

section Costs

variable {d : ℕ} {q a b J h τ μ ε z : ℝ} {r : ℕ}

/-- Small multiples of the exponent. -/
theorem mul_expo_le {c s τ μ : ℝ} (hc : c ≤ expo d) (hs : μ ≤ s) (hμ : 0 ≤ μ) (hτ : 0 ≤ τ) :
    c * (τ * μ / expo d) ≤ τ * s := by
  have h1 : c * (τ * μ / expo d) = c / expo d * (τ * μ) := by ring
  rw [h1]
  calc _ ≤ 1 * (τ * μ) :=
        mul_le_mul_of_nonneg_right ((div_le_one (expo_pos d)).2 hc) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hs hτ

theorem share_mem (d : ℕ) {ε z : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (k : ℕ) : 0 ≤ (z * ε ^ k) ^ 2 / 2 ^ (2 * d + 1) ∧ (z * ε ^ k) ^ 2 / 2 ^ (2 * d + 1) ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ ((pow_le_one₀ (by positivity)
    ((mul_le_of_le_one_left (pow_nonneg hε0 k) hz1).trans (pow_le_one₀ hε0 hε1))).trans
      (one_le_pow₀ one_le_two)) (by positivity)⟩

theorem two_pow_eq (hd : 2 ≤ d) : (2 : ℝ) ^ d = 4 * 2 ^ (d - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel, pow_add]; norm_num; ring

theorem le_expo (hd : 2 ≤ d) :
    4 * 2 ^ d ≤ expo d ∧ 16 * (2 ^ (d - 2) * vertexDegree d) ≤ expo d := by
  have hp : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
  have hV : (0 : ℝ) ≤ vertexDegree d := Nat.cast_nonneg _
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have h2e : (0 : ℝ) < 2 ^ (d - 2) := by positivity
  unfold expo
  constructor
  · rw [hp]
    nlinarith
  · rw [hp, two_pow_eq hd]
    nlinarith

/-- **The hypotheses for given couplings.** -/
theorem costs_of (hd : 2 ≤ d) (hr : 0 < r) (hq : 0 < q) (hμ : 0 < μ) (ha : μ ≤ a) (hb : μ ≤ b)
    (hJ : μ ≤ J) (hh : 0 ≤ h) (hτ : 0 < τ) (hra : τ * a ≤ r) (hrJ : τ * J ≤ r) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hflat : 1 / q ≤ ((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1)) ^ 4)
    (haligned : 1 / q ≤ (z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) *
      ((z * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ^ 2) :
    ∃ A B Λ : ℝ, Costs q d r (τ * a / (r * q)) (τ * J / (r * q)) (Real.exp (τ * b / r))
      (Real.exp (τ * h / (r * linkDegree d))) A B Λ (Real.exp (τ * μ / (expo d * r))) ε z
      (Real.exp (-(τ * μ / expo d))) ((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1))
      ((z * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ∧
      (Λ = Real.exp (τ * b / r) * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨
        Λ = Real.exp (τ * b / r) * Real.exp (τ * h / (r * linkDegree d)) ^ 4) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have ha0 : 0 < a := hμ.trans_le ha
  have hJ0 : 0 < J := hμ.trans_le hJ
  have hb0 : 0 < b := hμ.trans_le hb
  have hD1 : linkDegree d ≠ 0 := by unfold linkDegree; omega
  have hD2 : vertexDegree d ≠ 0 := by
    unfold vertexDegree
    exact mul_ne_zero two_ne_zero (mul_ne_zero (by omega) (by omega))
  have hxa : τ * a / (r * q) * q = τ * a / r := by field_simp
  have hxJ : τ * J / (r * q) * q = τ * J / r := by field_simp
  have hA : 1 ≤ 1 + τ * a / r := le_add_of_nonneg_right (by positivity)
  have hB : 1 ≤ 1 + τ * J / r := le_add_of_nonneg_right (by positivity)
  set A := (1 + τ * a / r) ^ ((linkDegree d : ℝ)⁻¹) with hAd
  set B := (1 + τ * J / r) ^ ((vertexDegree d : ℝ)⁻¹) with hBd
  have hAp : A ^ linkDegree d = 1 + τ * a / r :=
    Real.rpow_inv_natCast_pow (by linarith) hD1
  have hBp : B ^ vertexDegree d = 1 + τ * J / r :=
    Real.rpow_inv_natCast_pow (by linarith) hD2
  have hA1 : 1 ≤ A := Real.one_le_rpow hA (by positivity)
  have hB1 : 1 ≤ B := Real.one_le_rpow hB (by positivity)
  have hE := expo_pos d
  have hsmall : ∀ {c s : ℝ}, 0 ≤ c → c ≤ expo d → μ ≤ s → c * (τ * μ / expo d) ≤ τ * s :=
    fun {c s} _ hc hs ↦ mul_expo_le hc hs hμ.le hτ.le
  have hp1 := two_pow_eq hd
  have hp2 : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hV : (0 : ℝ) ≤ vertexDegree d := Nat.cast_nonneg _
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have h2e : (0 : ℝ) < 2 ^ (d - 2) := by positivity
  obtain ⟨hEd, hEv⟩ := le_expo hd
  set ξl := (z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) with hξl
  set ξv := (z * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1) with hξv
  have hξ := share_mem d hε0 hε1 hz0 hz1
  have hθ : ∀ {s : ℝ} {k : ℕ}, 0 < s → μ ≤ s → τ * s ≤ r → 2 * 2 ^ k ≤ expo d →
      ((1 + τ * s / r) ^ r)⁻¹ ≤ Real.exp (-(τ * μ / expo d)) ^ 2 ^ k := fun {s k} hs0 hs hrs hk ↦ by
    have h1 := exp_half_pow_le hr (by positivity : 0 ≤ τ * s) hrs
    refine (inv_anti₀ (Real.exp_pos _) h1).trans ?_
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 := hsmall (c := 2 * 2 ^ k) (by positivity) hk hs
    push_cast
    linarith
  set Λ := max (Real.exp (τ * b / r) * B ^ 4) (max (A ^ 4 * B ^ 4)
    (Real.exp (τ * b / r) * Real.exp (τ * h / (r * linkDegree d)) ^ 4)) with hΛ
  refine ⟨A, B, Λ, ⟨by positivity, by positivity, Real.one_le_exp (by positivity),
    Real.one_le_exp (by positivity), hA1, hB1, by rw [hAp, hxa], by rw [hBp, hxJ],
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), Real.one_le_exp (by positivity), ?_, ?_, hε0, hε1,
    hz0, hz1, (hξ _).1, (hξ _).2, (hξ _).1, (hξ _).2, hflat, haligned, ?_, ?_, ?_,
    (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity),
    ?_, ?_⟩, ?_⟩
  · rw [← pow_mul, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := hsmall (c := 2 ^ d) (by positivity) (by linarith) hb
    have h2 : ((2 ^ (d - 2) * 4 : ℕ) : ℝ) * (τ * μ / (expo d * r)) =
        2 ^ d * (τ * μ / expo d) / r := by
      rw [hp1]
      push_cast
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hr0.le
  · refine le_of_pow_le_pow_left₀ hD2 (zero_le_one.trans hB1) ?_
    rw [hBp, ← pow_mul, ← Real.exp_natCast_mul]
    have h3 := exp_half_le (s := τ * J / r) (by positivity) ((div_le_one hr0).2 hrJ)
    refine (Real.exp_le_exp.2 ?_).trans h3
    have h1 := hsmall (c := 2 * (2 ^ (d - 2) * vertexDegree d)) (by positivity)
      (by nlinarith [mul_nonneg h2e.le hV]) hJ
    have h2 : ((2 ^ (d - 2) * vertexDegree d : ℕ) : ℝ) * (τ * μ / (expo d * r)) =
        2 * (2 ^ (d - 2) * vertexDegree d) * (τ * μ / expo d) / r / 2 := by
      push_cast
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hr0.le) two_pos.le
  · exact haligned.trans (mul_le_of_le_one_left (sq_nonneg _) (hξ _).2)
  · rw [hξl]; exact (mul_div_cancel₀ _ (by positivity)).le
  · rw [hξv]; exact (mul_div_cancel₀ _ (by positivity)).le
  · rw [hxa]
    exact hθ ha0 ha hra (by linarith)
  · rw [hxJ]
    exact hθ hJ0 hJ hrJ (by linarith)
  · rcases max_choice (Real.exp (τ * b / r) * B ^ 4) (max (A ^ 4 * B ^ 4)
      (Real.exp (τ * b / r) * Real.exp (τ * h / (r * linkDegree d)) ^ 4)) with h1 | h1
    · exact .inl h1
    · rcases max_choice (A ^ 4 * B ^ 4)
        (Real.exp (τ * b / r) * Real.exp (τ * h / (r * linkDegree d)) ^ 4) with h2 | h2
      · exact .inr (.inl (h1.trans h2))
      · exact .inr (.inr (h1.trans h2))

/-- **The cost of a bad cube is small** for groups of large order. See the module docstring. -/
theorem exists_costs (hd : 2 ≤ d) (K : ℝ) {v : ℝ} (hv : 0 < v) (T₀ : ℝ) :
    ∃ T : ℝ, 0 < T ∧ T₀ ≤ T ∧ ∃ q₀ : ℕ,
    ∀ q : ℕ, q₀ ≤ q → ∀ {μ a b J h : ℝ}, 0 < μ → μ ≤ a → μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ →
      0 ≤ h → ∀ᶠ ℓ : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∃ A B Λ w ε z θ ξl ξv : ℝ,
        Costs q d r (T / μ * a / (r * q)) (T / μ * J / (r * q)) (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h / (r * linkDegree d))) A B Λ w ε z θ ξl ξv ∧
        (Λ = Real.exp (T / μ * b / r) * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨
          Λ = Real.exp (T / μ * b / r) * Real.exp (T / μ * h / (r * linkDegree d)) ^ 4) ∧
        badCost q d ℓ r (T / μ * a / (r * q)) (T / μ * J / (r * q)) w ε z θ ≤ v := by
  have hE := expo_pos d
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  set s₀ : ℝ := v / (4 * e) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  -- the length of the slab
  obtain ⟨T, hT1, hT₀, hT⟩ : ∃ T : ℝ, 0 < T ∧ T₀ ≤ T ∧
      (1 + cubeSize d : ℝ) * Real.exp (-(T / expo d)) ≤ s₀ := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 + cubeSize d : ℝ) * Real.exp (-(T / expo d))) atTop
        (𝓝 0) := by
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const hE)).const_mul (1 + cubeSize d : ℝ)
      simpa using h2
    obtain ⟨T, h3, h4, h5⟩ := ((eventually_gt_atTop 0).and
      ((eventually_ge_atTop T₀).and (h1.eventually (gt_mem_nhds hs₀0)))).exists
    exact ⟨T, h3, h4, h5.le⟩
  set S := T * ((d + 1) * max K 1) with hS
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hS0 : 0 < S := by positivity
  set z := min 1 (1 / (2 * S)) with hz
  have hz0 : 0 < z := lt_min one_pos (by positivity)
  set ε := min 1 s₀ with hε
  have hε0 : 0 < ε := lt_min one_pos hs₀0
  set c := min (((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1)) ^ 4)
    ((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) *
      ((z * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ^ 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨T, hT1, hT₀, ⌈1 / c⌉₊ + 1, fun q hq μ a b J h hμ ha hb hJ haK hJK hh ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hqc : 1 / (q : ℝ) ≤ c := by
    rw [one_div_le hq0 hc0]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have ha0 := hμ.trans_le ha
  have hJ0 := hμ.trans_le hJ
  -- the values at the beginning
  have hlim : Tendsto (fun ℓ : ℕ ↦ (2 * (q : ℝ)) ^ ((d + 1 : ℝ) / (2 * ℓ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun ℓ : ℕ ↦ (d + 1 : ℝ) / (2 * ℓ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h2 := (Real.continuousAt_const_rpow (a := 2 * (q : ℝ)) (b := 0)
      (by positivity)).tendsto.comp h1
    rwa [Real.rpow_zero] at h2
  filter_upwards [hlim.eventually (gt_mem_nhds one_lt_two)] with ℓ hℓ
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T / μ * a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T / μ * J))] with r hr hra hrJ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  obtain ⟨A, B, Λ, H, hΛ⟩ := costs_of (d := d) hd hr hq0 hμ ha hb hJ hh (div_pos hT1 hμ) hra hrJ
    hε0.le (min_le_left _ _) hz0.le (min_le_left _ _) (hqc.trans (min_le_left _ _))
      (hqc.trans (min_le_right _ _))
  refine ⟨A, B, Λ, _, ε, z, _, _, _, H, hΛ, ?_⟩
  have hTμ : T / μ * μ / expo d = T / expo d := by rw [div_mul_cancel₀ _ hμ.ne']
  have h1 : (Real.exp (T / μ * μ / (expo d * r)) ^ r)⁻¹ = Real.exp (-(T / expo d)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    field_simp
  have h2 : Real.exp (2 * z * (r * (q * (d * (T / μ * a / (r * q)) + T / μ * J / (r * q))))) ≤
      e := by
    refine Real.exp_le_exp.2 ?_
    have h3 : (r : ℝ) * (q * (d * (T / μ * a / (r * q)) + T / μ * J / (r * q))) =
        T * ((d * a + J) / μ) := by field_simp
    have h4 : (d * a + J) / μ ≤ (d + 1) * max K 1 := by
      rw [div_le_iff₀ hμ]
      have h5 : a ≤ max K 1 * μ :=
        haK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
      have h6 : J ≤ max K 1 * μ :=
        hJK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
      have h7 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) d)
      linarith
    rw [h3]
    calc _ ≤ 2 * (1 / (2 * S)) * S := mul_le_mul
          (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le)
            (mul_le_mul_of_nonneg_left h4 hT1.le) (by positivity) (by positivity)
      _ = 1 := by field_simp
  rw [badCost, h1, hTμ]
  calc _ ≤ 2 * e * (s₀ + s₀) := by
        refine mul_le_mul (mul_le_mul hℓ.le h2 (Real.exp_pos _).le two_pos.le) ?_ (by positivity)
          (by positivity)
        have h3 : ε ≤ s₀ := min_le_right _ _
        linarith
    _ = v := by rw [hs₀]; field_simp; ring

end Costs

end LGT.Hypercubic

end
