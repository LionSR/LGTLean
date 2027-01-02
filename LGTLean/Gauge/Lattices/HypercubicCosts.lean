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

`LGT.Hypercubic.exists_costs`: **for every `d ≥ 2` and `v > 0` there are `T ≥ T₀` and `c₀ > 0` such
that for `K ^ 8 ≤ c₀ q`, `0 < μ ≤ a, b, J` and `a, J ≤ K μ`, `h ≥ 0` and the length `τ = T / μ` the
hypotheses of the estimate hold and the cost of a bad cube is at most `v`**, for large tori and
short steps. The length of the slab does not depend on `q` or `K`.

`LGT.Hypercubic.exists_costsFor`: the same for values that are not in a group, if the part `κ/q` of
the values that a constraint allows is small.

`LGT.Hypercubic.exists_costs_rate`: **with slabs of the length `T / μ`, `T` a multiple of `log q`,
the cost is at most `C q ^ (-1 / (6 · 2 ^ d))`**, `C` a number that depends on `d` only.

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
theorem costs_of {κ : ℕ} (hd : 2 ≤ d) (hr : 0 < r) (hq : 0 < q) (hμ : 0 < μ) (ha : μ ≤ a)
    (hb : μ ≤ b) (hJ : μ ≤ J) (hh : 0 ≤ h) (hτ : 0 < τ) (hra : τ * a ≤ r) (hrJ : τ * J ≤ r) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hflat : κ / q ≤ ((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1)) ^ 4)
    (haligned : κ / q ≤ (z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) *
      ((z * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ^ 2) :
    ∃ A B Λ : ℝ, CostsFor κ q d r (τ * a / (r * q)) (τ * J / (r * q)) (Real.exp (τ * b / r))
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

/-- The factor that pays for the places of the bound runs, for slabs of the length `T`. -/
def placeCost (d : ℕ) (K T : ℝ) : ℝ := min 1 (1 / (2 * (T * ((d + 1) * max K 1))))

theorem placeCost_pos (d : ℕ) (K : ℝ) {T : ℝ} (hT : 0 < T) : 0 < placeCost d K T := by
  have : 0 < max K 1 := one_pos.trans_le (le_max_right _ _)
  exact lt_min one_pos (by positivity)

/-- The least of the two numbers by which a satisfied constraint is paid. -/
def payment (d : ℕ) (z ε : ℝ) : ℝ :=
  min (((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1)) ^ 4)
    ((z * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) * ((z * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ^ 2)

/-- **The cost of a bad cube** for slabs of the length `T / μ`, if `1/q` is small enough for the
cost `ε` of a cube next to a bound run. -/
theorem costs_le (hd : 2 ≤ d) {K T ε : ℝ} (hT : 0 < T) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {κ q : ℕ}
    (hq : 0 < q) (hqc : κ / (q : ℝ) ≤ payment d (placeCost d K T) ε) {μ a b J h : ℝ} (hμ : 0 < μ)
    (ha : μ ≤ a) (hb : μ ≤ b) (hJ : μ ≤ J) (haK : a ≤ K * μ) (hJK : J ≤ K * μ) (hh : 0 ≤ h) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∃ A B Λ w ε' z θ ξl ξv : ℝ,
      CostsFor κ q d r (T / μ * a / (r * q)) (T / μ * J / (r * q)) (Real.exp (T / μ * b / r))
        (Real.exp (T / μ * h / (r * linkDegree d))) A B Λ w ε' z θ ξl ξv ∧
      (Λ = Real.exp (T / μ * b / r) * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨
        Λ = Real.exp (T / μ * b / r) * Real.exp (T / μ * h / (r * linkDegree d)) ^ 4) ∧
      badCost q d ℓ r (T / μ * a / (r * q)) (T / μ * J / (r * q)) w ε' z θ ≤
        2 * Real.exp 1 * (ε + (1 + cubeSize d) * Real.exp (-(T / expo d))) := by
  set e := Real.exp 1 with he
  set S := T * ((d + 1) * max K 1) with hS
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hS0 : 0 < S := by positivity
  set z := placeCost d K T with hz
  have hz0 : 0 < z := placeCost_pos d K hT
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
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
  obtain ⟨A, B, Λ, H, hΛ⟩ := costs_of (d := d) hd hr hq0 hμ ha hb hJ hh (div_pos hT hμ) hra hrJ
    hε0.le hε1 hz0.le (min_le_left _ _) (hqc.trans (min_le_left _ _))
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
            (mul_le_mul_of_nonneg_left h4 hT.le) (by positivity) (by positivity)
      _ = 1 := by field_simp
  rw [badCost, h1, hTμ]
  refine mul_le_mul (mul_le_mul hℓ.le h2 (Real.exp_pos _).le two_pos.le) (le_of_eq ?_)
    (by positivity) (by positivity)
  ring

/-- The payment decreases at most with the eighth power of the quotient `K` of the couplings. -/
theorem payment_div_le (d : ℕ) {K T ε : ℝ} (hK : 1 ≤ K) (hT : 0 < T) (hε : 0 ≤ ε) :
    payment d (placeCost d 1 T) ε / K ^ 8 ≤ payment d (placeCost d K T) ε := by
  have hK0 : 0 < K := by linarith
  set z₁ := placeCost d 1 T with hz₁
  set z := placeCost d K T with hz
  have hz1 : 0 < z₁ := placeCost_pos d 1 hT
  have h1 : z₁ / K ≤ z := by
    rw [hz₁, hz, placeCost, placeCost, max_self, max_eq_left hK]
    refine le_min ?_ ?_
    · rw [div_le_one hK0]
      exact (min_le_left _ _).trans hK
    · rw [div_le_iff₀ hK0]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      field_simp
  have hmono : ∀ n : ℕ, 0 ≤ (z₁ / K * ε ^ n) ^ 2 / 2 ^ (2 * d + 1) ∧
      (z₁ / K * ε ^ n) ^ 2 / 2 ^ (2 * d + 1) ≤ (z * ε ^ n) ^ 2 / 2 ^ (2 * d + 1) := fun n ↦ by
    have h2 : 0 ≤ z₁ / K * ε ^ n := by positivity
    have h3 : z₁ / K * ε ^ n ≤ z * ε ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact ⟨by positivity, by gcongr⟩
  obtain ⟨a0, a1⟩ := hmono (2 ^ (d - 1))
  obtain ⟨b0, b1⟩ := hmono (2 ^ d)
  refine le_trans ?_ (min_le_min (pow_le_pow_left₀ a0 a1 4)
    (mul_le_mul a1 (pow_le_pow_left₀ b0 b1 2) (by positivity) (a0.trans a1)))
  refine le_min ?_ ?_
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    have h2 : ((z₁ * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) *
        ((z₁ * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ^ 2) / K ^ 6 =
          (z₁ / K * ε ^ 2 ^ (d - 1)) ^ 2 / 2 ^ (2 * d + 1) *
            ((z₁ / K * ε ^ 2 ^ d) ^ 2 / 2 ^ (2 * d + 1)) ^ 2 := by field_simp
    rw [← h2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hK (by norm_num))

/-- **The cost of a bad cube is small** if the part `κ/q` of the values that a constraint allows is
small, for any number `q` of values. -/
theorem exists_costsFor (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (T₀ : ℝ) :
    ∃ T : ℝ, 0 < T ∧ T₀ ≤ T ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (κ q : ℕ) (K : ℝ), 0 < q → 1 ≤ K → κ * K ^ 8 ≤ c₀ * q → ∀ {μ a b J h : ℝ},
      0 < μ → μ ≤ a → μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ →
      0 ≤ h → ∀ᶠ ℓ : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∃ A B Λ w ε z θ ξl ξv : ℝ,
        CostsFor κ q d r (T / μ * a / (r * q)) (T / μ * J / (r * q)) (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h / (r * linkDegree d))) A B Λ w ε z θ ξl ξv ∧
        (Λ = Real.exp (T / μ * b / r) * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨
          Λ = Real.exp (T / μ * b / r) * Real.exp (T / μ * h / (r * linkDegree d)) ^ 4) ∧
        badCost q d ℓ r (T / μ * a / (r * q)) (T / μ * J / (r * q)) w ε z θ ≤ v := by
  have hE := expo_pos d
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  set s₀ : ℝ := v / (4 * Real.exp 1) with hs₀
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
  set ε := min 1 s₀ with hε
  have hε0 : 0 < ε := lt_min one_pos hs₀0
  have hz0 := placeCost_pos d 1 hT1
  set c := payment d (placeCost d 1 T) ε with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨T, hT1, hT₀, c, hc0, fun κ q K hq0 hK hKq μ a b J h hμ ha hb hJ haK hJK hh ↦ ?_⟩
  have hq1 : (0 : ℝ) < q := Nat.cast_pos.2 hq0
  have hqc : κ / (q : ℝ) ≤ payment d (placeCost d K T) ε := by
    refine le_trans ?_ (payment_div_le d hK hT1 hε0.le)
    rw [div_le_div_iff₀ hq1 (by positivity)]
    exact hKq
  filter_upwards [costs_le hd hT1 hε0 (min_le_left _ _) hq0 hqc hμ ha hb hJ haK hJK hh] with ℓ h1
  filter_upwards [h1] with r ⟨A, B, Λ, w, ε', z, θ, ξl, ξv, H, hΛ, h2⟩
  refine ⟨A, B, Λ, w, ε', z, θ, ξl, ξv, H, hΛ, h2.trans ?_⟩
  calc _ ≤ 2 * Real.exp 1 * (s₀ + s₀) := mul_le_mul_of_nonneg_left
        (add_le_add (min_le_right _ _) hT) (by positivity)
    _ = v := by rw [hs₀]; field_simp; ring

/-- **The cost of a bad cube is small** for groups of large order. See the module docstring. -/
theorem exists_costs (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (T₀ : ℝ) :
    ∃ T : ℝ, 0 < T ∧ T₀ ≤ T ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (q : ℕ) (K : ℝ), 0 < q → 1 ≤ K → K ^ 8 ≤ c₀ * q → ∀ {μ a b J h : ℝ},
      0 < μ → μ ≤ a → μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ →
      0 ≤ h → ∀ᶠ ℓ : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∃ A B Λ w ε z θ ξl ξv : ℝ,
        Costs q d r (T / μ * a / (r * q)) (T / μ * J / (r * q)) (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h / (r * linkDegree d))) A B Λ w ε z θ ξl ξv ∧
        (Λ = Real.exp (T / μ * b / r) * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨
          Λ = Real.exp (T / μ * b / r) * Real.exp (T / μ * h / (r * linkDegree d)) ^ 4) ∧
        badCost q d ℓ r (T / μ * a / (r * q)) (T / μ * J / (r * q)) w ε z θ ≤ v := by
  obtain ⟨T, hT, hT₀, c₀, hc₀, H⟩ := exists_costsFor hd hv T₀
  exact ⟨T, hT, hT₀, c₀, hc₀, fun q K hq hK hKq ↦ H 1 q K hq hK (by rwa [Nat.cast_one, one_mul])⟩

/-- The condition on `q = X ^ 12`, with `z = 1 / y` and `ε ^ (2 ^ (d - 1)) = 1 / X`. -/
theorem le_payment (hd : 2 ≤ d) {X y ε : ℝ} (hX : 1 ≤ X) (hy : 1 ≤ y)
    (hε : ε ^ 2 ^ (d - 1) = 1 / X) (h : y ^ 8 * (2 ^ (2 * d + 1)) ^ 4 ≤ X ^ 2) :
    1 / X ^ 12 ≤ payment d (1 / y) ε := by
  have h1 : ε ^ 2 ^ d = 1 / X ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [pow_succ, pow_mul]
    rw [Nat.add_sub_cancel] at hε
    rw [hε, div_pow, one_pow]
  have hP : (1 : ℝ) ≤ 2 ^ (2 * d + 1) := one_le_pow₀ one_le_two
  have hX0 : 0 < X := by linarith
  have hy0 : 0 < y := by linarith
  unfold payment
  rw [hε, h1]
  set P : ℝ := 2 ^ (2 * d + 1) with hPd
  have hP0 : 0 < P := by linarith
  refine le_min ?_ ?_
  · have h2 : ((1 / y * (1 / X)) ^ 2 / P) ^ 4 = 1 / (y ^ 8 * P ^ 4 * X ^ 8) := by field_simp
    rw [h2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc _ ≤ X ^ 2 * X ^ 8 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = X ^ 10 := by ring
      _ ≤ _ := pow_le_pow_right₀ hX (by norm_num)
  · have h2 : (1 / y * (1 / X)) ^ 2 / P * ((1 / y * (1 / X ^ 2)) ^ 2 / P) ^ 2 =
        1 / (y ^ 6 * P ^ 3 * X ^ 10) := by field_simp
    rw [h2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc _ ≤ X ^ 2 * X ^ 10 := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (by positivity)
          exact mul_le_mul (pow_le_pow_right₀ hy (by norm_num)) (pow_le_pow_right₀ hP (by norm_num))
            (by positivity) (by positivity)
      _ = _ := by ring

/-- The exponent of the cost of a bad cube. -/
def costExponent (d : ℕ) : ℝ := 1 / (6 * 2 ^ d)

/-- **The cost of a bad cube is at most a power of `1/q`**, for slabs of a length proportional to
`log q`. -/
theorem exists_costs_rate (hd : 2 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    ∃ T : ℝ, 0 < T ∧ ∀ {μ a b J h : ℝ}, 0 < μ → μ ≤ a → μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ →
      0 ≤ h → ∀ᶠ ℓ : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∃ A B Λ w ε z θ ξl ξv : ℝ,
        Costs q d r (T / μ * a / (r * q)) (T / μ * J / (r * q)) (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h / (r * linkDegree d))) A B Λ w ε z θ ξl ξv ∧
        (Λ = Real.exp (T / μ * b / r) * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨
          Λ = Real.exp (T / μ * b / r) * Real.exp (T / μ * h / (r * linkDegree d)) ^ 4) ∧
        badCost q d ℓ r (T / μ * a / (r * q)) (T / μ * J / (r * q)) w ε z θ ≤
          C * (q : ℝ) ^ (-costExponent d) := by
  have hE := expo_pos d
  have hK1 : 0 < max K 1 := one_pos.trans_le (le_max_right _ _)
  set κ := costExponent d with hκ
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hκ0 : 0 < κ := by rw [hκ]; unfold costExponent; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, costExponent, div_le_one (by positivity)]
    linarith
  refine ⟨2 * Real.exp 1 * (2 + cubeSize d), by positivity, ?_⟩
  set c₁ := 2 * (expo d * ((d + 1) * max K 1)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  -- the numbers
  have hlog : ∀ᶠ q : ℕ in atTop, (1 : ℝ) < q ∧ 1 ≤ c₁ * Real.log q ∧
      (c₁ * Real.log q) ^ 8 * (2 ^ (2 * d + 1)) ^ 4 ≤ (q : ℝ) ^ (1 / 6 : ℝ) := by
    have hq := tendsto_natCast_atTop_atTop (R := ℝ)
    have h1 : Tendsto (fun q : ℕ ↦ c₁ * Real.log q) atTop atTop :=
      (Real.tendsto_log_atTop.comp hq).const_mul_atTop hc₁0
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 8 / x ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
      have := isLittleO_log_rpow_rpow_atTop (8 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)
      refine this.tendsto_div_nhds_zero.congr fun x ↦ ?_
      norm_cast
    have h3 := ((h2.comp hq).const_mul (c₁ ^ 8 * (2 ^ (2 * d + 1)) ^ 4))
    rw [mul_zero] at h3
    filter_upwards [hq.eventually (eventually_gt_atTop 1), h1.eventually (eventually_ge_atTop 1),
      h3.eventually (gt_mem_nhds one_pos)] with q h4 h5 h6
    refine ⟨h4, h5, ?_⟩
    have h7 : (0 : ℝ) < (q : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    simp only [comp_apply] at h6
    rw [← mul_div_assoc, div_lt_one h7] at h6
    rw [mul_pow]
    linarith
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hlog
  refine ⟨q₀, fun q hq ↦ ?_⟩
  obtain ⟨hq1, hl1, hl2⟩ := hq₀ q hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq1
  set T := expo d * Real.log q with hT
  have hT0 : 0 < T := by positivity
  set ε := (q : ℝ) ^ (-κ) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hq0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by linarith)
  have hqn : 0 < q := Nat.cast_pos.1 hq0
  have hz : placeCost d K T = 1 / (c₁ * Real.log q) := by
    have h1 : 2 * (T * ((d + 1) * max K 1)) = c₁ * Real.log q := by rw [hT, hc₁]; ring
    rw [placeCost, h1]
    exact min_eq_right ((div_le_one (by positivity)).2 hl1)
  have hpow : ∀ n : ℕ, ε ^ n = (q : ℝ) ^ (-(κ * n)) := fun n ↦ by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, neg_mul]
  have hn : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hκn : κ * 2 ^ (d - 1) = 1 / 12 := by
    rw [hκ, costExponent, hn]
    field_simp
    norm_num
  have hqc : ((1 : ℕ) : ℝ) / (q : ℝ) ≤ payment d (placeCost d K T) ε := by
    rw [hz, Nat.cast_one]
    have h1 : (q : ℝ) = ((q : ℝ) ^ (1 / 12 : ℝ)) ^ 12 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      norm_num
    have h2 : ((q : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (q : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      norm_num
    refine (le_of_eq (congrArg (1 / ·) h1)).trans
      (le_payment hd (Real.one_le_rpow hq1.le (by norm_num)) hl1 ?_ (hl2.trans_eq h2.symm))
    have h3 : ((2 ^ (d - 1) : ℕ) : ℝ) = 2 ^ (d - 1) := by push_cast; rfl
    rw [hpow, h3, hκn, Real.rpow_neg hq0.le]
    exact (one_div _).symm
  refine ⟨T, hT0, fun hμ ha hb hJ haK hJK hh ↦ ?_⟩
  filter_upwards [costs_le hd hT0 hε0 hε1 hqn hqc hμ ha hb hJ haK hJK hh] with ℓ h1
  filter_upwards [h1] with r ⟨A, B, Λ, w, ε', z, θ, ξl, ξv, H, hΛ, h2⟩
  refine ⟨A, B, Λ, w, ε', z, θ, ξl, ξv, H, hΛ, h2.trans ?_⟩
  have h3 : Real.exp (-(T / expo d)) ≤ ε := by
    rw [hT, mul_div_cancel_left₀ _ hE.ne', ← Real.log_inv, Real.exp_log (inv_pos.2 hq0), hε,
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  calc _ ≤ 2 * Real.exp 1 * (ε + (1 + cubeSize d) * ε) := by gcongr
    _ = _ := by ring

end Costs

end LGT.Hypercubic

end
