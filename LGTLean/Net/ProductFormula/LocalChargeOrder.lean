/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeOrder
import LGTLean.Net.ProductFormula.LocalUnboundedOrder

/-!
# Product formulas of any order in local observables, for unbounded energies of charges

Let `H = ∑_i E_i + ∑_a T_a` be as in `LGTLean/Net/ProductFormula/ChargeOrder.lean`: the `E_i` are
energies of charges, bounded or not, with the derivatives `h_i` and the curvatures `σ_i` along the
terms in `r_i`, and the `T_a` are bounded symmetric terms. Let `𝒮` be a product formula of order
`p ≥ 1` over any grouping of the energies and terms into `n` parts, with
`∑_{j : k_j = k} |a_j| ≤ γ` for every part, `γ ≥ 1`, and let `O` be a bounded observable. This file
bounds the difference of the expectation values of `O` after `N` steps and after the exact
evolution.

* `ManyBody.ChargeSteps.norm_inner_formula_pow_sub_le`: the bound for arbitrary weights of the terms
  and an arbitrary set `R` of terms, with the moments of the `h_i` for the charges on `R` alone.
* `ManyBody.ChargeSteps.norm_inner_formula_pow_sub_le_volume`: let the related terms be neighbours
  in a graph in which the balls of radius `r` around the terms `S₀` on `O` have at most
  `C (1 + r)^d` elements. If `‖|h_i|^p x‖ ≤ m^p ‖x‖` for the charges on the terms at distance at
  most `ℓ` from `S₀`, the difference is at most `|S₀| ‖O‖ ‖x‖²` times
  `K |t|^{p+1} / N^p + K' |t| e^{v (1 + n γ) |t| - μ ℓ / 2}`, `v = 2 e^μ g`, where `K` is a
  polynomial in `|t|` of degree `p + d` and `K'` does not depend on `t`. No constant depends on the
  number of terms or charges, and nothing is assumed about the charges at a larger distance than
  `ℓ`.
* `ManyBody.ChargeSteps.norm_inner_suzuki_pow_sub_le_volume`: the case of Suzuki's formulas of order
  `2 j + 2`, for which `γ = (7/3)^j`.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, `prelim.tex`, `eq:pf2k` (Suzuki's formulas), and `app.tex`,
`prop:pf-local-obs`, for bounded operators; the bounds for unbounded energies are not in the source.
-/

open Filter ManyBody ProductFormula
open scoped lp InnerProductSpace Nat Topology

noncomputable section

namespace ManyBody

/-! ### Sums of the weights in a light cone -/

section Weights

variable {τ : Type*} [Fintype τ]

open scoped Classical in
/-- If every term is related to at most `q` terms, at most `(q + 1)^p` terms are within `p` steps of
it. -/
theorem card_near_le {rel : τ → τ → Prop} {q : ℕ}
    (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) (p : ℕ) (a' : τ) :
    ({a | Near rel p a a'} : Finset τ).card ≤ (q + 1) ^ p := by
  induction p generalizing a' with
  | zero =>
    refine (Finset.card_le_card (t := {a'}) fun a ha ↦ ?_).trans (by simp)
    have h1 : a' = a := (Finset.mem_filter.1 ha).2
    exact Finset.mem_singleton.2 h1.symm
  | succ p ih =>
    have h1 : ({a | Near rel (p + 1) a a'} : Finset τ) ⊆ ({a | Near rel p a a'} : Finset τ) ∪
        ({a₁ | rel a₁ a'} : Finset τ).biUnion fun a₁ ↦ ({a | Near rel p a a₁} : Finset τ) := by
      intro a ha
      rcases (Finset.mem_filter.1 ha).2 with h2 | ⟨a₁, h2, h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a₁, by simpa using h3, by
          simpa using h2⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    have h2 := Finset.card_biUnion_le_card_mul ({a₁ | rel a₁ a'} : Finset τ)
      (fun a₁ ↦ ({a | Near rel p a a₁} : Finset τ)) _ fun a₁ _ ↦ ih a₁
    calc _ ≤ (q + 1) ^ p + q * (q + 1) ^ p :=
          add_le_add (ih a') (h2.trans (Nat.mul_le_mul_right _ (hq a')))
      _ = _ := by ring

/-- **The weights of the terms within some steps** have at most `(q + 1)^p` times the total weight
of the terms in the light cone, if every term is related to at most `q` terms. -/
theorem sum_min_nearWeight_le {rel : τ → τ → Prop} [DecidableRel rel] {q : ℕ}
    (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) (ρ : ℝ)
    (p : ℕ) : ∑ a, min 1 (Real.exp ρ * nearWeight rel ω p a) ≤
      (q + 1) ^ p * coneSum Finset.univ ω ρ := by
  classical
  have h0 : ∀ a, 0 ≤ min 1 (Real.exp ρ * ω a) := fun a ↦
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hω a))
  have h1 : ∀ a, min 1 (Real.exp ρ * nearWeight rel ω p a) ≤
      ∑ a' with Near rel p a a', min 1 (Real.exp ρ * ω a') := fun a ↦ by
    by_cases h2 : ∃ a', Near rel p a a' ∧ 1 ≤ Real.exp ρ * ω a'
    · obtain ⟨a', h3, h4⟩ := h2
      refine (min_le_left _ _).trans ((le_min le_rfl h4).trans ?_)
      exact Finset.single_le_sum (f := fun a' ↦ min 1 (Real.exp ρ * ω a')) (fun a _ ↦ h0 a)
        (Finset.mem_filter.2 ⟨Finset.mem_univ a', h3⟩)
    · push Not at h2
      refine (min_le_right _ _).trans ?_
      rw [nearWeight, Finset.mul_sum]
      refine Finset.sum_le_sum fun a' ha' ↦ le_min (h2 a' ?_).le le_rfl
      simpa using ha'
  refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a' ↦ {a | Near rel p a a'}) (by simp),
    coneSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a' _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 a')
  exact_mod_cast card_near_le (rel := rel) (fun a' ↦ by convert hq a') p a'

omit [Fintype τ] in
/-- **The weights of the distance outside a ball** are exponentially small: if every ball of radius
`r` around a term of `S₀` has at most `C (1 + r)^d` terms, the sum of `min (1, e^ρ ω_a)`,
`ω_a = ∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)}`, over terms at distance more than `ℓ` from `S₀` is at most
`|S₀| e^{ρ - μ ℓ / 2} C d! (1 - e^{-μ/2})^{-(d + 1)} 2^d`. -/
theorem sum_min_distWeight_far_le {Γ : SimpleGraph τ} {μ : ℝ} (hμ : 0 < μ) {S₀ : Finset τ} {C : ℝ}
    {d : ℕ} (hball : HasBallGrowth Γ S₀ C d) (ρ : ℝ) (ℓ : ℕ) {F : Finset τ}
    (hF : ∀ a ∈ F, ∀ a₀ ∈ S₀, ¬Γ.edist a₀ a ≤ ℓ) :
    ∑ a ∈ F, min 1 (Real.exp ρ * distWeight Γ μ S₀ a) ≤
      S₀.card * (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0) := by
  have h1 : ∀ a ∈ F, ∀ a₀ ∈ S₀, distDecay Γ μ a₀ a ≤
      Real.exp (-(μ * ℓ / 2)) * distDecay Γ (μ / 2) a₀ a := fun a ha a₀ ha₀ ↦ by
    unfold distDecay
    split_ifs with h2
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : (ℓ : ℝ) ≤ Γ.dist a₀ a := by
        have h4 := hF a ha a₀ ha₀
        rw [← h2.coe_dist_eq_edist, not_le] at h4
        exact_mod_cast h4.le
      nlinarith
    · rw [mul_zero]
  have h2 : ∀ a₀ ∈ S₀, ∑ a ∈ F, distDecay Γ (μ / 2) a₀ a ≤ coneVolume C (μ / 2) d 0 := by
    intro a₀ ha₀
    have h3 := coneSum_distWeight_le (half_pos hμ) (S₀ := {a₀})
      (fun y hy ↦ hball y (by rwa [Finset.mem_singleton.1 hy])) le_rfl F
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at h3
    refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_) h3
    rw [mul_zero, Real.exp_zero, one_mul, distWeight, Finset.sum_singleton]
    refine le_min ?_ le_rfl
    unfold distDecay
    split_ifs
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    · exact zero_le_one
  calc ∑ a ∈ F, min 1 (Real.exp ρ * distWeight Γ μ S₀ a)
      ≤ ∑ a ∈ F, ∑ a₀ ∈ S₀, Real.exp (ρ - μ * ℓ / 2) * distDecay Γ (μ / 2) a₀ a := by
        refine Finset.sum_le_sum fun a ha ↦ (min_le_right _ _).trans ?_
        rw [distWeight, Finset.mul_sum]
        refine Finset.sum_le_sum fun a₀ ha₀ ↦ ?_
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1 a ha a₀ ha₀) (Real.exp_pos _).le
    _ = ∑ a₀ ∈ S₀, Real.exp (ρ - μ * ℓ / 2) * ∑ a ∈ F, distDecay Γ (μ / 2) a₀ a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₀ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _a₀ ∈ S₀, Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0 :=
        Finset.sum_le_sum fun a₀ ha₀ ↦
          mul_le_mul_of_nonneg_left (h2 a₀ ha₀) (Real.exp_pos _).le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Weights

/-! ### The errors in a local observable -/

namespace ChargeSteps

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}
  {T : τ → Module.End ℂ M} {E h : I → κ → ℝ} {σ : I → ℝ} {r : I → Finset τ}
  (hs : ChargeSteps b T E h σ r) {c : τ → ℝ} (hc : ∀ a, 0 ≤ c a)
  (hT : ∀ a, IsL2Bounded b (T a) (c a))
  (hTs : ∀ a x y, basisInner b (T a x) y = basisInner b x (T a y)) {rel : τ → τ → Prop}
  (hcomm : ∀ a a', ¬rel a a' → Commute (T a) (T a'))
  (hdisj : ∀ a a', ¬rel a a' → ∀ i, a ∈ r i → a' ∉ r i)
  [Fintype I] [Fintype τ] [∀ a i, Decidable (a ∈ r i)] [DecidableRel rel]
  {K : Type*} [DecidableEq K] [Fintype K] (grpD : I → K) (grp : τ → K) {D : I → Module.End ℂ M}
  (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
    (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
  (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) {g χ : ℝ}
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ)
include hs hc hT hTs hcomm hdisj hD hW hU hg hχ0 hχ

section Weights

variable {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) {J : ℝ} (hJ : 0 ≤ J)
  (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a) {S₀ : Set τ} (hω1 : ∀ a ∈ S₀, 1 ≤ ω a)
  {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a))
include hω hJ hJω hω1 hO

open scoped Classical in
/-- The bound of `ManyBody.ChargeSteps.norm_inner_formula_pow_sub_le` for positive curvatures. -/
private theorem norm_inner_formula_pow_sub_le_of_pos (hσ : ∀ i, 0 < σ i) {l : List (ℝ × K)} {γ : ℝ}
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) {T' : ℝ} (hT' : |t| + Fintype.card K * γ * |t| / N ≤ T') (R : Finset τ)
    {x : ℓ²(κ, ℂ)} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ |h i k| ^ p) (m i ^ p * ‖x‖) x) {δ : τ → ℝ}
    (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' →
      ∑ i with a' ∈ r i, (m i + 4 * p * (1 + γ * χ * |t|) * σ i) ≤ δ a) :
    ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
            (2 * c a * (2 * (2 * g + 3 * δ a)) ^ p))) +
        2 * (1 + γ) * |t| * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
          ‖x‖ ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  set X : ℝ := γ * χ * |t| with hX
  have hX0 : 0 ≤ X := by positivity
  set s : ℝ := 4 * p * (1 + X) with hsdef
  have hs4 : 4 ≤ s := by
    have : 1 * 1 ≤ (p : ℝ) * (1 + X) := by gcongr; linarith
    rw [hsdef]; linarith
  have h1 := one_add_inv_two_mul_pow_le hp hX0
  have hε : (2 * (p : ℝ) * (1 + X))⁻¹ = 2 / s := by rw [hsdef]; field_simp; norm_num
  have h2 : (1 + X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs0 : 0 < s := by linarith
  refine (hs.weightedSteps hc hT hTs hcomm hdisj hσ hs4).norm_inner_formula_pow_sub_le grpD grp hD
    hW hU hg hχ (ε := (2 * (p : ℝ) * (1 + X))⁻¹) (μ := fun i ↦ m i + s * σ i)
    (δ := fun a ↦ 3 * δ a) (by positivity)
    (fun i k ↦ ?_) hp (h1.trans (by linarith))
    (fun i ↦ add_pos_of_nonneg_of_pos (hm i) (mul_pos hs0 (hσ i))) R (fun a ha a' ha' haa ↦ ?_) hγ
    hl hS ?_ hN (fun i hi ↦ (hx i hi).add_const_pow (fun k ↦ abs_nonneg _) (hm i)
      (mul_pos hs0 (hσ i))) hω hJ hJω hω1 hO hT'
  · rw [hε, mul_add]
    have h3 : 2 / s * (s * σ i) = 2 * σ i := by field_simp
    rw [h3]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hδ a ha a' ha' haa) (by norm_num)
  · calc γ * |t| * (((1 + (2 * (p : ℝ) * (1 + X))⁻¹) ^ p - 1) * χ)
        ≤ γ * |t| * ((1 + X)⁻¹ * χ) := by gcongr; linarith
      _ = X * (1 + X)⁻¹ := by rw [hX]; ring
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith

open scoped Classical in
/-- **The error of a product formula of any order in a local observable, with unbounded energies of
charges.** Let `H = ∑_i E_i + ∑_a T_a` with energies `E_i`, bounded or not, that have the
derivatives `h_i` and the curvatures `σ_i` along the bounded symmetric terms `T_a` in `r_i`, let the
energies and terms be grouped into `n` parts with the unitary groups `W_k`, and let `𝒮` be a product
formula of order `p ≥ 1` with `∑_{j : k_j = k} |a_j| ≤ γ` for every part, `γ ≥ 1`.

Let `O` be a bounded observable that commutes with the influence sets of the terms outside `S₀`, let
`ω` be nonnegative weights with `ω_a ≥ 1` on `S₀` and `∑_{b ~ a} c_b ω_b ≤ J ω_a`, and let
`|t| + n γ |t| / N ≤ T'`. Let `R` be any set of terms, `‖|h_i|^p x‖ ≤ m_i^p ‖x‖` for the charges
that are changed by a term of `R`, and let `δ_a` bound the sums
`∑_{i : b ∈ r_i} (m_i + 4 p (1 + γ χ |t|) σ_i)` for the terms `b ∈ R` within `p` steps of `a ∈ R`.
With the sum `Ω_a` of the `ω_b` over the terms within `p` steps of `a`,
`|⟨𝒮(t/N)^N x, O 𝒮(t/N)^N x⟩ - ⟨e^{-itH} x, O e^{-itH} x⟩| ≤ γ^{p+1}/(p+1) |t|^{p+1}/N^p
2 e ‖O‖ p! ∑_{a ∈ R} min (1, e^{2 J T'} Ω_a) 2 c_a (2 (2 g + 3 δ_a))^p ‖x‖²
+ 2 (1 + γ) |t| ‖O‖ ∑_{a ∉ R} c_a min (1, e^{2 J T'} ω_a) ‖x‖²`.
There is no assumption on the moments of the other charges. For the set `R` of all terms the last
sum is zero. -/
theorem norm_inner_formula_pow_sub_le {l : List (ℝ × K)} {γ : ℝ}
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) {T' : ℝ} (hT' : |t| + Fintype.card K * γ * |t| / N ≤ T') (R : Finset τ)
    {x : ℓ²(κ, ℂ)} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ |h i k| ^ p) (m i ^ p * ‖x‖) x) {δ : τ → ℝ}
    (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' →
      ∑ i with a' ∈ r i, (m i + 4 * p * (1 + γ * χ * |t|) * σ i) ≤ δ a) :
    ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
            (2 * c a * (2 * (2 * g + 3 * δ a)) ^ p))) +
        2 * (1 + γ) * |t| * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
          ‖x‖ ^ 2 := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  -- positive curvatures `σ + η` with `η → 0`
  set s : ℝ := 4 * p * (1 + γ * χ * |t|) with hsdef
  have hs0 : 0 ≤ s := by positivity
  let F : ℝ → ℝ := fun η ↦ (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
    (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R, min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
      (2 * c a * (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η)))) ^ p))) +
    2 * (1 + γ) * |t| * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
      ‖x‖ ^ 2
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    have : Continuous F := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : F 0 = (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
      (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R,
        min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
          (2 * c a * (2 * (2 * g + 3 * δ a)) ^ p))) +
      2 * (1 + γ) * |t| * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
        ‖x‖ ^ 2 := by
    simp only [F, mul_zero, add_zero]
  rw [← h0]
  refine ge_of_tendsto hF (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  have hη0 : 0 < η := hη
  refine (hs.mono (σ' := fun i ↦ σ i + η) fun i ↦ by linarith).norm_inner_formula_pow_sub_le_of_pos
    hc hT hTs hcomm hdisj grpD grp hD hW hU hg hχ0 hχ hω hJ hJω hω1 hO
    (fun i ↦ by linarith [hs.nonneg i]) hγ hl hp hS t hN hT' R hm hx fun a ha a' ha' haa ↦ ?_
  calc ∑ i with a' ∈ r i, (m i + s * (σ i + η))
      = ∑ i with a' ∈ r i, (m i + s * σ i) + ∑ i with a' ∈ r i, s * η := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ δ a + ∑ _i : I, s * η := add_le_add (hδ a ha a' ha' haa)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity)
    _ = δ a + Fintype.card I * (s * η) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Weights

/-! ### The bound by the volume of the light cone -/

variable {Γ : SimpleGraph τ} (hrel : ∀ a a', rel a a' → a' = a ∨ Γ.Adj a a') {q : ℕ}
  (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) (hg0 : 0 ≤ g) {c₀ : ℝ} (hc₀ : ∀ a, c a ≤ c₀)
  (hc0 : 0 ≤ c₀) {L : ℕ} (hL : ∀ a, ({i | a ∈ r i} : Finset I).card ≤ L) {S₀ : Finset τ}
  {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {μ : ℝ} (hμ : 0 < μ)
  {C : ℝ} {d : ℕ} (hball : HasBallGrowth Γ S₀ C d)
include hrel hq hg0 hc₀ hc0 hL hO hμ hball

/-- **The error in a local observable does not depend on the number of terms and charges, for a
product formula of any order and unbounded energies.** In the setting of
`ManyBody.ChargeSteps.norm_inner_formula_pow_sub_le` let the related terms be equal or neighbours in
a graph `Γ` in which every ball of radius `r` around a term of `S₀` has at most `C (1 + r)^d`
elements. Let every term be related to at most `q` terms and change at most `L` charges, let
`c_a ≤ c₀` and `σ_i ≤ σ₀`, and let `‖|h_i|^p x‖ ≤ m^p ‖x‖` for the charges on the terms at distance
at most `ℓ` from `S₀`. With `ρ = 2 e^μ g (1 + n γ) |t|` and
`V_μ(s) = C d! (2 + s)^d / (1 - e^{-μ})^{d+1}` the difference of the expectation values is at most
`2 ‖O‖ c₀ |S₀| ‖x‖²` times
`γ^{p+1}/(p+1) |t|^{p+1}/N^p 2 e p! (2 (2 g + 3 L (m + 4 p (1 + γ χ |t|) σ₀)))^p (q + 1)^p V_μ(ρ/μ)
+ (1 + γ) |t| e^{ρ - μ ℓ / 2} V_{μ/2}(0)`. -/
theorem norm_inner_formula_pow_sub_le_volume {l : List (ℝ × K)} {γ : ℝ}
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m σ₀ : ℝ} (hm : 0 ≤ m) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀) (ℓ : ℕ) (hx : ∀ i, (∃ a ∈ r i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |h i k| ^ p) (m ^ p * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * (2 * g + 3 * (L * (m + 4 * p * (1 + γ * χ * |t|) * σ₀)))) ^ p *
          ((q + 1) ^ p * coneVolume C μ d
            (2 * (Real.exp μ * g) * ((1 + Fintype.card K * γ) * |t|) / μ))) +
        (1 + γ) * |t| * (Real.exp (2 * (Real.exp μ * g) * ((1 + Fintype.card K * γ) * |t|) -
          μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) * ‖x‖ ^ 2 := by
  classical
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hw := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  set T' : ℝ := (1 + Fintype.card K * γ) * |t| with hT'
  set ρ : ℝ := 2 * (Real.exp μ * g) * T' with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set A : ℝ := m + 4 * p * (1 + γ * χ * |t|) * σ₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set R : Finset τ := {a | ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ} with hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (hs.norm_inner_formula_pow_sub_le hc hT hTs hcomm hdisj grpD grp hD hW hU hg hχ0 hχ
    hw.nonneg (J := Real.exp μ * g) (by positivity) (sum_mul_distWeight_le hμ.le
      (rel := fun a ↦ {a' | rel a a'}) (fun a a' ha ↦ hrel a a' (by simpa using ha)) hc hg)
    (S₀ := S₀) hw.one_le hO hγ hl hp hS t hN (T' := T') ?_ R (m := fun _ ↦ m) (fun _ ↦ hm)
    (fun i hi ↦ hx i ?_) (δ := fun _ ↦ L * A) fun a _ a' _ _ ↦ ?_).trans ?_
  · rw [hT', one_add_mul]
    exact add_le_add_right (div_le_self (by positivity) hN1) _
  · obtain ⟨a, ha, hi⟩ := hi
    exact ⟨a, hi, by simpa [hR] using ha⟩
  · refine (Finset.sum_le_card_nsmul _ _ A fun i _ ↦ ?_).trans ?_
    · have := hσ₀ i
      rw [hA]
      gcongr
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL a')) hA0
  · rw [← hρ]
    set B : ℝ := (2 * (2 * g + 3 * (L * A))) ^ p with hB
    have hB0 : 0 ≤ B := by positivity
    have hW0 : ∀ a, 0 ≤ min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) := fun a ↦
      le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (nearWeight_nonneg hw.nonneg p a))
    have hW1 : ∀ a, 0 ≤ min 1 (Real.exp ρ * distWeight Γ μ S₀ a) := fun a ↦
      le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hw.nonneg a))
    have h1 : ∑ a ∈ R, min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) *
        (2 * c a * B) ≤ 2 * c₀ * B * ((q + 1) ^ p * (S₀.card * coneVolume C μ d (ρ / μ))) := by
      have h2 := coneSum_distWeight_le hμ hball (div_nonneg hρ0 hμ.le) Finset.univ
      rw [mul_div_cancel₀ _ hμ.ne'] at h2
      calc _ ≤ ∑ a ∈ R, 2 * c₀ * B *
            min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [mul_comm]
            have := hc₀ a
            have := hW0 a
            gcongr
        _ ≤ ∑ a, 2 * c₀ * B *
            min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun a _ _ ↦
            mul_nonneg (by positivity) (hW0 a)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_min_nearWeight_le hq hw.nonneg ρ p).trans ?_)
            (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : ∑ a with a ∉ R, c a * min 1 (Real.exp ρ * distWeight Γ μ S₀ a) ≤
        c₀ * (S₀.card * (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) := by
      refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hc₀ a) (hW1 a)).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_min_distWeight_far_le hμ hball ρ ℓ
        fun a ha a₀ ha₀ h4 ↦ ?_) hc0
      exact (Finset.mem_filter.1 ha).2 (by simpa [hR] using ⟨a₀, ha₀, h4⟩)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) * (2 * Real.exp 1 * ‖O‖ * (p ! *
          (2 * c₀ * B * ((q + 1) ^ p * (S₀.card * coneVolume C μ d (ρ / μ)))))) +
        2 * (1 + γ) * |t| * ‖O‖ * (c₀ * (S₀.card * (Real.exp (ρ - μ * ℓ / 2) *
          coneVolume C (μ / 2) d 0))) := by gcongr
      _ = _ := by ring

/-- **The error of Suzuki's formulas in a local observable, with unbounded energies of charges**,
for the formula of order `2 j + 2` over any number of parts, in any order: the bound of
`ManyBody.ChargeSteps.norm_inner_formula_pow_sub_le_volume` with `γ = (7/3)^j`. -/
theorem norm_inner_suzuki_pow_sub_le_volume {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (t : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    {m σ₀ : ℝ} (hm : 0 ≤ m) (hσ₀ : ∀ i, σ i ≤ σ₀) (hσ0 : 0 ≤ σ₀) (ℓ : ℕ)
    (hx : ∀ i, (∃ a ∈ r i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |h i k| ^ (2 * j + 2)) (m ^ (2 * j + 2) * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W (suzukiList order j) (t / N) ^ N) x,
        O ((UnitaryFlow.formula W (suzukiList order j) (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
        (|t| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * (2 * g + 3 * (L * (m +
          8 * (j + 1) * (1 + (7 / 3) ^ j * χ * |t|) * σ₀)))) ^ (2 * j + 2) *
          ((q + 1) ^ (2 * j + 2) * coneVolume C μ d
            (2 * (Real.exp μ * g) * ((1 + Fintype.card K * (7 / 3) ^ j) * |t|) / μ))) +
        (1 + (7 / 3) ^ j) * |t| * (Real.exp (2 * (Real.exp μ * g) *
          ((1 + Fintype.card K * (7 / 3) ^ j) * |t|) - μ * ℓ / 2) *
            coneVolume C (μ / 2) d 0)) * ‖x‖ ^ 2 := by
  have hcount : ∀ k, order.count k = 1 := fun k ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ k))]
  have key := hs.norm_inner_formula_pow_sub_le_volume hc hT hTs hcomm hdisj grpD grp hD hW hU hg
    hχ0 hχ hrel hq hg0 hc₀ hc0 hL hO hμ hball (γ := (7 / 3) ^ j) (one_le_pow₀ (by norm_num))
    (fun i ↦ by simpa [hcount i] using weight_suzukiList_le order j i) (p := 2 * j + 2) (by omega)
    (fun A ↦ by simpa only [gen_eq_sum A horder] using isOrder_suzukiList A order j) t hN hm hσ₀ hσ0
    ℓ hx
  have e1 : ((2 * j + 2 : ℕ) : ℝ) + 1 = 2 * j + 3 := by push_cast; ring
  have e2 : 4 * ((2 * j + 2 : ℕ) : ℝ) = 8 * (j + 1) := by push_cast; ring
  rw [e1, e2] at key
  exact key

end ChargeSteps

end ManyBody

end
