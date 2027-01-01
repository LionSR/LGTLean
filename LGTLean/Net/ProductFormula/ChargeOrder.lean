/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeSteps
import LGTLean.Net.ProductFormula.UnboundedOrder

/-!
# Product formulas of any order for unbounded energies of charges

Let `H = ∑_i E_i + ∑_a T_a`, where the `E_i` are energies of charges, bounded or not, with the
derivatives `h_i` and the curvatures `σ_i` along the terms in `r_i` (`ManyBody.ChargeSteps`), such
as quadratic functions of real charges or functions of integer charges with bounded second
differences, and the `T_a` are bounded symmetric terms, `‖T_a‖ ≤ c_a`. Let the terms be grouped into
any number of parts and let `𝒮` be a product formula of order `p ≥ 1` over the unitary groups of the
parts. For states with moments of order `p` of the derivatives, `‖|h_i|^p x‖ ≤ m_i^p ‖x‖`, the error
of `N` steps is (`ManyBody.ChargeSteps.norm_sub_formula_pow_le`)

`‖e^{-itH} x - 𝒮(t/N)^N x‖ ≤
γ^{p+1}/(p+1) |t|^{p+1}/N^p e p! ∑_a 2 c_a (2 (2 g + 3 δ_a))^p ‖x‖`,

where `γ` bounds the sum of the lengths of the steps of the formula for each part,
`∑_{b ~ a} c_b ≤ g`, `∑_{a ∈ r_i} c_a ≤ χ`, and `δ_a` is a bound of the sums
`∑_{i : b ∈ r_i} (m_i + 4 p (1 + γ χ |t|) σ_i)` for the terms `b` within `p` steps of `a`. The
number of steps for a precision `ε` grows as `t^{1 + 1/p} ε^{-1/p}` for short times and as
`t^{2 + 1/p} ε^{-1/p}` for long times, for which the bound of the moments grows as
`4 p γ χ |t| σ_i`.

`ManyBody.ChargeSteps.norm_sub_formula_pow_le_of_le` has uniform constants,
`ManyBody.ChargeSteps.norm_sub_suzuki_pow_le` is the case of Suzuki's formulas of order `2 j + 2`,
and `ManyBody.ChargeTerms.chargeSteps` the case of integer charges.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, and `prelim.tex`, `eq:pf2k` (Suzuki's formulas), for bounded
operators; the bounds for unbounded energies are not in the source.
-/

open Filter ManyBody ProductFormula
open scoped lp Nat Topology

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {I τ : Type*}

theorem IsEnergyStep.mono {E h : κ → ℝ} {σ σ' : ℝ} {T : Module.End ℂ M}
    (hT : IsEnergyStep b E h σ T) (hσ : σ ≤ σ') : IsEnergyStep b E h σ' T := by
  obtain ⟨θ, s, hs, h1, h2, h3⟩ := hT
  exact ⟨θ, s, fun k ↦ (hs k).trans hσ, h1, fun k j hj ↦ (h2 k j hj).trans (by linarith), h3⟩

/-- An energy changes by at most its derivative plus its curvature. -/
theorem IsEnergyStep.abs_sub_le {E h : κ → ℝ} {σ : ℝ} {T : Module.End ℂ M}
    (hT : IsEnergyStep b E h σ T) {k j : κ} (hj : b.repr (T (b k)) j ≠ 0) :
    |E j - E k| ≤ |h k| + σ := by
  obtain ⟨θ, s, hs, h1, -, h3⟩ := hT
  have h4 := h1 k j hj
  have h5 := hs k
  rw [h3 k j hj]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h4
  · rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) h4)).trans h5

/-- The numerical estimate for the weights: `(1 + 1 / (2 p (1 + X)))^p ≤ 1 + 1 / (1 + X)`. -/
theorem one_add_inv_two_mul_pow_le {p : ℕ} (hp : 1 ≤ p) {X : ℝ} (hX : 0 ≤ X) :
    (1 + (2 * (p : ℝ) * (1 + X))⁻¹) ^ p ≤ 1 + (1 + X)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set y : ℝ := (2 * (1 + X))⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, inv_le_comm₀ (by positivity) (by positivity)]
    linarith
  have h1 : (1 + (2 * (p : ℝ) * (1 + X))⁻¹) ^ p ≤ Real.exp y := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).trans_le (Real.add_one_le_exp _)) p).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hy]; field_simp
  have h2 : Real.exp y ≤ 1 / (1 - y) := Real.exp_bound_div_one_sub_of_interval hy0 (by linarith)
  have h3 : 1 / (1 - y) ≤ 1 + 2 * y := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h4 : 2 * y = (1 + X)⁻¹ := by rw [hy]; field_simp
  rw [← h4]
  exact h1.trans (h2.trans h3)

/-- **The rate of growth of the weights** `|h_i| + s σ_i`, `s = 4 p (1 + γ χ t)`, along a term: with
`ε = 2 / s` the factor `(1 + ε)^p - 1` is small enough for the time `t`. -/
theorem exists_growth_rate {p : ℕ} (hp : 1 ≤ p) {γ χ t : ℝ} (hγ : 0 ≤ γ) (hχ : 0 ≤ χ)
    (ht : 0 ≤ t) : 4 ≤ 4 * p * (1 + γ * χ * t) ∧ ∃ ε : ℝ, 0 ≤ ε ∧
      ε * (4 * p * (1 + γ * χ * t)) = 2 ∧ (1 + ε) ^ p ≤ 2 ∧
        γ * t * (((1 + ε) ^ p - 1) * χ) ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set X : ℝ := γ * χ * t with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 := one_add_inv_two_mul_pow_le hp hX0
  have h2 : (1 + X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, (2 * (p : ℝ) * (1 + X))⁻¹, by positivity, by field_simp; norm_num, by linarith, ?_⟩
  · have : 1 * 1 ≤ (p : ℝ) * (1 + X) := by gcongr; linarith
    linarith
  · calc γ * t * (((1 + (2 * (p : ℝ) * (1 + X))⁻¹) ^ p - 1) * χ)
        ≤ γ * t * ((1 + X)⁻¹ * χ) := by gcongr; linarith
      _ = X * (1 + X)⁻¹ := by rw [hX]; ring
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith

namespace ChargeSteps

variable {T : τ → Module.End ℂ M} {E h : I → κ → ℝ} {σ : I → ℝ} {r : I → Finset τ}
  (hs : ChargeSteps b T E h σ r)
include hs

/-- Larger bounds of the curvatures. -/
theorem mono {σ' : I → ℝ} (hσ : ∀ i, σ i ≤ σ' i) : ChargeSteps b T E h σ' r where
  nonneg i := (hs.nonneg i).trans (hσ i)
  step i a ha := (hs.step i a ha).mono (hσ i)
  eq_of_notMem := hs.eq_of_notMem

variable {c : τ → ℝ} (hc : ∀ a, 0 ≤ c a) (hT : ∀ a, IsL2Bounded b (T a) (c a))
  (hTs : ∀ a x y, basisInner b (T a x) y = basisInner b x (T a y)) {rel : τ → τ → Prop}
  (hcomm : ∀ a a', ¬rel a a' → Commute (T a) (T a'))
  (hdisj : ∀ a a', ¬rel a a' → ∀ i, a ∈ r i → a' ∉ r i)
include hc hT hTs hcomm hdisj

/-- **The weights of energies of charges**: `w_i = |h_i| + s σ_i` with `s ≥ 4`, for positive
curvatures. A term changes them by at most `2 σ_i`. -/
theorem weightedSteps (hσ : ∀ i, 0 < σ i) {s : ℝ} (hs4 : 4 ≤ s) :
    WeightedSteps b T c E (fun i k ↦ |h i k| + s * σ i) (fun i ↦ 2 * σ i) r rel where
  nonneg := hc
  bounded := hT
  symm := hTs
  pos i := mul_pos two_pos (hσ i)
  two_mul_le i k := by
    have := mul_le_mul_of_nonneg_right hs4 (hσ i).le
    linarith [abs_nonneg (h i k)]
  step i a k j hj := by
    have h0 := mul_le_mul_of_nonneg_right hs4 (hσ i).le
    by_cases ha : a ∈ r i
    · linarith [(hs.step i a ha).abs_sub_le hj, hσ i]
    · rw [(hs.eq_of_notMem i a ha k j hj).1, sub_self, abs_zero]
      linarith [abs_nonneg (h i k), hσ i]
  weight_step i a k j hj := by
    change |(|h i j| + s * σ i) - (|h i k| + s * σ i)| ≤ _
    rw [add_sub_add_right_eq_sub]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    by_cases ha : a ∈ r i
    · exact (hs.step i a ha).isStep k j hj
    · rw [(hs.eq_of_notMem i a ha k j hj).2, sub_self, abs_zero]
      linarith [hσ i]
  eq_of_notMem i a ha k j hj := by
    obtain ⟨h1, h2⟩ := hs.eq_of_notMem i a ha k j hj
    exact ⟨h1, by rw [h2]⟩
  commute := hcomm
  notMem := hdisj

variable [Fintype I] [Fintype τ] [∀ a i, Decidable (a ∈ r i)] [DecidableRel rel]
  {K : Type*} [DecidableEq K] [Fintype K] (grpD : I → K) (grp : τ → K) {D : I → Module.End ℂ M}
  (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
    (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
  (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) {g χ : ℝ}
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ)
include hD hW hU hg hχ0 hχ

/-- The bound of `ManyBody.ChargeSteps.norm_sub_formula_pow_le` for positive curvatures. -/
private theorem norm_sub_formula_pow_le_of_pos (hσ : ∀ i, 0 < σ i) {l : List (ℝ × K)} {γ : ℝ}
    (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ |h i k| ^ p) (m i ^ p * ‖x‖) x) {δ : τ → ℝ}
    (hδ : ∀ a a', Near rel p a a' →
      ∑ i with a' ∈ r i, (m i + 4 * p * (1 + γ * χ * |t|) * σ i) ≤ δ a) :
    ‖U t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (Real.exp 1 * (p ! * ∑ a, 2 * c a * (2 * (2 * g + 3 * δ a)) ^ p)) * ‖x‖ := by
  obtain ⟨hs4, ε, hε0, hε, hε2, hεt⟩ := exists_growth_rate hp hγ hχ0 (abs_nonneg t)
  set s : ℝ := 4 * p * (1 + γ * χ * |t|) with hsdef
  have hs0 : 0 < s := by linarith
  refine (hs.weightedSteps hc hT hTs hcomm hdisj hσ hs4).norm_sub_formula_pow_le grpD grp hD hW hU
    hg hχ (μ := fun i ↦ m i + s * σ i) hε0 (fun i k ↦ ?_) hp hε2
    (fun i ↦ add_pos_of_nonneg_of_pos (hm i) (mul_pos hs0 (hσ i))) (fun a a' ha ↦ ?_) hγ hl hS hεt
    hN fun i hi ↦ (hx i hi).add_const_pow (fun k ↦ abs_nonneg _) (hm i) (mul_pos hs0 (hσ i))
  · rw [mul_add, ← mul_assoc, hε]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hδ a a' ha) (by norm_num)

/-- **The error of a product formula of any order with unbounded energies of charges.** Let
`H = ∑_i E_i + ∑_a T_a` with energies `E_i`, bounded or not, that have the derivatives `h_i` and the
curvatures `σ_i` along the bounded symmetric terms `T_a` in `r_i`, let the terms be grouped into
parts with the unitary groups `W_k`, and let `𝒮` be a product formula of order `p ≥ 1` with
`∑_{j : k_j = k} |a_j| ≤ γ` for every part. For a state `x` with `‖|h_i|^p x‖ ≤ m_i^p ‖x‖` for the
energies that are changed by some term,
`‖e^{-itH} x - 𝒮(t/N)^N x‖ ≤
γ^{p+1}/(p+1) |t|^{p+1}/N^p e p! ∑_a 2 c_a (2 (2 g + 3 δ_a))^p ‖x‖`,
where `δ_a` bounds the sums `∑_{i : b ∈ r_i} (m_i + 4 p (1 + γ χ |t|) σ_i)` for the terms `b` within
`p` steps of `a`. -/
theorem norm_sub_formula_pow_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ |h i k| ^ p) (m i ^ p * ‖x‖) x) {δ : τ → ℝ}
    (hδ : ∀ a a', Near rel p a a' →
      ∑ i with a' ∈ r i, (m i + 4 * p * (1 + γ * χ * |t|) * σ i) ≤ δ a) :
    ‖U t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (Real.exp 1 * (p ! * ∑ a, 2 * c a * (2 * (2 * g + 3 * δ a)) ^ p)) * ‖x‖ := by
  -- positive curvatures `σ + η` with `η → 0`
  set s : ℝ := 4 * p * (1 + γ * χ * |t|) with hsdef
  have hs0 : 0 ≤ s := by positivity
  let F : ℝ → ℝ := fun η ↦ γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
    (Real.exp 1 * (p ! * ∑ a, 2 * c a *
      (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η)))) ^ p)) * ‖x‖
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    have : Continuous F := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : F 0 = γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
      (Real.exp 1 * (p ! * ∑ a, 2 * c a * (2 * (2 * g + 3 * δ a)) ^ p)) * ‖x‖ := by
    simp only [F, mul_zero, add_zero]
  rw [← h0]
  refine ge_of_tendsto hF (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  have hη0 : 0 < η := hη
  refine (hs.mono (σ' := fun i ↦ σ i + η) fun i ↦ by linarith).norm_sub_formula_pow_le_of_pos hc hT
    hTs hcomm hdisj grpD grp hD hW hU hg hχ0 hχ (fun i ↦ by linarith [hs.nonneg i]) hγ hl hp hS t hN
    hm hx fun a a' ha ↦ ?_
  calc ∑ i with a' ∈ r i, (m i + s * (σ i + η))
      = ∑ i with a' ∈ r i, (m i + s * σ i) + ∑ i with a' ∈ r i, s * η := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ δ a + ∑ _i : I, s * η := add_le_add (hδ a a' ha)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity)
    _ = δ a + Fintype.card I * (s * η) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The error with uniform constants**: if every term belongs to at most `L` of the sets `r_i`,
`σ_i ≤ σ₀` and `‖|h_i|^p x‖ ≤ m^p ‖x‖`, then
`‖e^{-itH} x - 𝒮(t/N)^N x‖ ≤
γ^{p+1}/(p+1) |t|^{p+1}/N^p 2 e p! (2 (2 g + 3 L (m + 4 p (1 + γ χ |t|) σ₀)))^p ∑_a c_a ‖x‖`. -/
theorem norm_sub_formula_pow_le_of_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m σ₀ : ℝ} (hm : 0 ≤ m) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀) (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ |h i k| ^ p) (m ^ p * ‖x‖) x)
    {L : ℕ} (hL : ∀ a, ({i | a ∈ r i} : Finset I).card ≤ L) :
    ‖U t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * (2 * g + 3 * (L * (m + 4 * p * (1 + γ * χ * |t|) * σ₀)))) ^ p *
          ∑ a, c a) * ‖x‖ := by
  refine (hs.norm_sub_formula_pow_le hc hT hTs hcomm hdisj grpD grp hD hW hU hg hχ0 hχ hγ hl hp hS t
    hN (m := fun _ ↦ m) (fun _ ↦ hm) hx
    (δ := fun _ ↦ L * (m + 4 * p * (1 + γ * χ * |t|) * σ₀)) fun a a' _ ↦ ?_).trans_eq ?_
  · refine (Finset.sum_le_card_nsmul _ _ (m + 4 * p * (1 + γ * χ * |t|) * σ₀) fun i _ ↦ ?_).trans ?_
    · have := hσ₀ i
      gcongr
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL a')) (by positivity)
  · rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- **The error of Suzuki's formulas with unbounded energies of charges**, for the formula of order
`2 j + 2` over any number of parts, in any order: the bound of
`ManyBody.ChargeSteps.norm_sub_formula_pow_le_of_le` with `γ = (7/3)^j`. -/
theorem norm_sub_suzuki_pow_le {order : List K} (horder : order.Perm Finset.univ.toList) (j : ℕ)
    (t : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m σ₀ : ℝ} (hm : 0 ≤ m) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀)
    (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ |h i k| ^ (2 * j + 2)) (m ^ (2 * j + 2) * ‖x‖) x)
    {L : ℕ} (hL : ∀ a, ({i | a ∈ r i} : Finset I).card ≤ L) :
    ‖U t x - (UnitaryFlow.formula W (suzukiList order j) (t / N) ^ N) x‖ ≤
      ((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) * (|t| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * (2 * g + 3 * (L * (m +
          8 * (j + 1) * (1 + (7 / 3) ^ j * χ * |t|) * σ₀)))) ^ (2 * j + 2) * ∑ a, c a) * ‖x‖ := by
  have hcount : ∀ k, order.count k = 1 := fun k ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ k))]
  refine (hs.norm_sub_formula_pow_le_of_le hc hT hTs hcomm hdisj grpD grp hD hW hU hg hχ0 hχ
    (γ := (7 / 3) ^ j) (by positivity)
    (fun i ↦ by simpa [hcount i] using weight_suzukiList_le order j i) (p := 2 * j + 2) (by omega)
    (fun A ↦ by simpa only [gen_eq_sum A horder] using isOrder_suzukiList A order j) t hN hm hσ₀ hσ0
    hx hL).trans_eq ?_
  push_cast
  ring_nf

end ChargeSteps

end ManyBody

end
