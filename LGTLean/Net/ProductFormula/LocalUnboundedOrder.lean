/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.DrivenLocalOrder

/-!
# Trotter errors of any order in a local observable, for unbounded energies

Let `H = ∑_i E_i + ∑_a T_a` be as in `ManyBody.WeightedSteps`: the energies `E_i` are real functions
of the configurations, bounded or not, that the bounded symmetric terms `T_a`, `a ∈ r_i`, change by
at most the weight `w_i`. The parts of the Hamiltonian are arbitrary sums of energies and terms. For
a product formula of order `p ≥ 1` over the unitary groups of the parts and a bounded observable `O`
this file bounds the difference of the expectation values of `O` after `N` steps and after the exact
evolution (`ManyBody.WeightedSteps.norm_inner_formula_pow_sub_le`):

`γ^{p+1}/(p+1) |t|^{p+1}/N^p 2 e ‖O‖ p! ∑_{a ∈ R} W_a 2 c_a (2 (2 g + δ_a))^p ‖x‖²
+ 2 (1 + γ) |t| ‖O‖ ∑_{a ∉ R} c_a min (1, e^{2 J T'} ω_a) ‖x‖²`,

`W_a = min (1, e^{2 J T'} ∑_b ω_b)`, where `b` runs over the terms within `p` steps of `a`.

The first sum is the bound `ManyBody.WeightedSteps.norm_sub_formula_pow_le` in the norm of the
states, times `2 ‖O‖ ‖x‖`, with the weight `W_a` of the term `a` in the light cone of the
observable. The numbers `ω_a ≥ 0` satisfy `∑_{b ~ a} c_b ω_b ≤ J ω_a` and are at least `1` for the
terms that do not commute with `O`, for example `ω_a = ∑_{a₀} e^{-μ d(a, a₀)}`; the rate `J` does
not contain the energies.

The set `R` of terms is arbitrary. The moments of the state enter through `δ_a`, only for the
energies that are changed by the terms of `R`. If `R` contains the light cone of the observable, the
second sum is exponentially small, and nothing is assumed about the energies far from the
observable.

*Proof.* This is the case of constant coefficients of the bound for time-dependent coefficients
(`ManyBody.WeightedSteps.norm_inner_drivenFormula_sub_le`). For negative times `-H` takes the place
of `H`.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, for the expansion in nested commutators, and `app.tex`,
`prop:pf-local-obs`, for local observables, both for bounded operators. The bound for unbounded
energies is not in the source.
-/

open LGT ProductFormula
open scoped lp InnerProductSpace Nat

noncomputable section

namespace ManyBody

namespace WeightedSteps

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}
  {T : τ → Module.End ℂ M} {c : τ → ℝ} {E w : I → κ → ℝ} {η : I → ℝ} {r : I → Finset τ}
  {rel : τ → τ → Prop} (h : WeightedSteps b T c E w η r rel) [Fintype I] [Fintype τ]
  [DecidableRel rel] [∀ a i, Decidable (a ∈ r i)] {ω : τ → ℝ} {J : ℝ} {K : Type*} [Fintype K]
  [DecidableEq K] (grpD : I → K) (grp : τ → K) {g χ ε γ : ℝ} {μ : I → ℝ} {δ : τ → ℝ}
  {l : List (ℝ × K)} {p : ℕ}
include h

open scoped Classical in
private theorem norm_inner_formula_pow_sub_le_of_pos {D : I → Module.End ℂ M}
    (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
      (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) (hμ : ∀ i, 0 < μ i)
    (R : Finset τ) (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ} (ht0 : 0 < t)
    (ht : γ * t * (((1 + ε) ^ p - 1) * χ) ≤ 1) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * ‖x‖) x)
    (hω : ∀ a, 0 ≤ ω a) (hJ : 0 ≤ J) (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a)
    {S₀ : Set τ} (hω1 : ∀ a ∈ S₀, 1 ≤ ω a) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {T' : ℝ}
    (hT' : t + Fintype.card K * γ * t / N ≤ T') :
    ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      (γ ^ (p + 1) / (p + 1) * (t ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
            (2 * c a * (2 * (2 * g + δ a)) ^ p))) +
        2 * (1 + γ) * t * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
          ‖x‖ ^ 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hσ : t / N ≠ 0 := (div_pos ht0 hN').ne'
  have hA := IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a
  have hψ := hU.isDrivenSolution (ω := fun k ↦ ∑ i, E i k) (A := ∑ a, T a) (fun k ↦ by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, hD, ← Finset.sum_smul, Complex.ofReal_sum])
    hA (fun x y ↦ by simp only [LinearMap.sum_apply, map_sum, h.symm]) x
  have hT : extendL2 b (∑ a, T a) = ∑ a, (1 : ℝ) • extendL2 b (T a) := by
    simp only [one_smul, extendL2_sum _ fun a _ ↦ h.bounded a]
  have key := h.norm_inner_drivenFormula_sub_le
    (slowCoefficients_const (fun _ ↦ by simp) (t / N) N)
    (slowCoefficients_const (fun _ ↦ by simp) (t / N) N) hε hwε hχ hg hp1 hp hμ hω hJ hJω grpD grp R
    hδ hγ hl hS hD ht0.le hN rfl (W := fun _ ↦ W) (f := fun _ _ ↦ 1) (β := fun _ _ ↦ 1)
    (fun n k ↦ by simpa only [stepMean_const _ hσ, Complex.ofReal_one, one_smul] using hW k)
    (ψ := fun t ↦ U t x) (by simpa only [one_mul, ← hT] using hψ) ht hx hω1 hO hT'
  rw [UnitaryFlow.drivenFormula_const] at key
  refine key.trans_eq ?_
  ring

open scoped Classical in
/-- **The error of a product formula of any order in a local observable, with unbounded energies.**
Let `H = ∑_i E_i + ∑_a T_a` with real functions `E_i` of the configurations, bounded or not, and
bounded symmetric terms, as in `ManyBody.WeightedSteps`, let the energies and terms be grouped into
`n` parts with the unitary groups `W_k`, and let `𝒮` be a product formula of order `p ≥ 1` with
`∑_{j : k_j = k} |a_j| ≤ γ` for every part, `γ ≥ 1`, and let `γ |t| ((1 + ε)^p - 1) χ ≤ 1`.

Let `O` be a bounded observable that commutes with the influence sets of the terms outside `S₀`, and
let `ω` be nonnegative weights with `ω_a ≥ 1` on `S₀` and `∑_{b ~ a} c_b ω_b ≤ J ω_a`. Let
`|t| + n γ |t| / N ≤ T'`.

Let `R` be any set of terms, for example the terms in the light cone of `O`. Assume
`‖w_i^p x‖ ≤ μ_i^p ‖x‖` for the energies that are changed by a term of `R`, and
`∑_{i : b ∈ r_i} 3 μ_i ≤ δ_a` for the terms `b ∈ R` within `p` steps of the term `a ∈ R`. With
`Ω_a = ∑_b ω_b`, the sum over the terms within `p` steps of `a`,
`|⟨𝒮(t/N)^N x, O 𝒮(t/N)^N x⟩ - ⟨e^{-itH} x, O e^{-itH} x⟩| ≤ γ^{p+1}/(p+1) |t|^{p+1}/N^p
2 e ‖O‖ p! ∑_{a ∈ R} min (1, e^{2 J T'} Ω_a) 2 c_a (2 (2 g + δ_a))^p ‖x‖²
+ 2 (1 + γ) |t| ‖O‖ ∑_{a ∉ R} c_a min (1, e^{2 J T'} ω_a) ‖x‖²`.
There is no assumption on the moments of the other energies. For the set `R` of all terms the last
sum is zero. -/
theorem norm_inner_formula_pow_sub_le {D : I → Module.End ℂ M}
    (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
      (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) (hμ : ∀ i, 0 < μ i)
    (R : Finset τ) (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ}
    (ht : γ * |t| * (((1 + ε) ^ p - 1) * χ) ≤ 1) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * ‖x‖) x)
    (hω : ∀ a, 0 ≤ ω a) (hJ : 0 ≤ J) (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a)
    {S₀ : Set τ} (hω1 : ∀ a ∈ S₀, 1 ≤ ω a) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {T' : ℝ}
    (hT' : |t| + Fintype.card K * γ * |t| / N ≤ T') :
    ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
            (2 * c a * (2 * (2 * g + δ a)) ^ p))) +
        2 * (1 + γ) * |t| * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
          ‖x‖ ^ 2 := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have h1 : |t| = -t := abs_of_neg ht0
    have hsum : ∀ (s : Finset I) (s' : Finset τ), ∑ i ∈ s, -D i + ∑ a ∈ s', ((-1 : ℝ) : ℂ) • T a =
        -(∑ i ∈ s, D i + ∑ a ∈ s', T a) := fun s s' ↦ by
      push_cast
      simp only [neg_smul, one_smul, Finset.sum_neg_distrib, neg_add]
    have key := (h.scale (f := fun _ ↦ -1) (β := fun _ ↦ -1) (by simp)
      (by simp)).norm_inner_formula_pow_sub_le_of_pos grpD grp (D := fun i ↦ -D i)
      (W := fun k ↦ (W k).reverse) (U := U.reverse) (fun i k ↦ by
        rw [LinearMap.neg_apply, hD, ← neg_smul]; push_cast; ring_nf)
      (fun k ↦ by rw [hsum]; exact (hW k).reverse) (by rw [hsum]; exact hU.reverse) hg hχ hε hwε hp1
      hp hμ R hδ hγ hl hS (t := -t) (neg_pos.2 ht0) (h1 ▸ ht) hN hx hω hJ hJω hω1
      (fun a ha ↦ h.centralizer_influenceSet_le_scale _ _ a (hO a ha)) (h1 ▸ hT')
    rw [UnitaryFlow.formula_reverse, neg_div, neg_neg] at key
    rw [h1]
    refine Eq.trans_le ?_ key
    change _ = ‖_ - ⟪U (- -t) x, O (U (- -t) x)⟫_ℂ‖
    rw [neg_neg]
  · have h1 : ∀ n : ℕ, (UnitaryFlow.formula W l (0 / N) ^ n) x = x := fun n ↦ by
      rw [zero_div, ← UnitaryFlow.drivenFormula_const, UnitaryFlow.drivenFormula_zero_apply]
    rw [h1, U.map_zero, sub_self, norm_zero, abs_zero, zero_pow (by simp)]
    simp
  · rw [abs_of_pos ht0] at ht hT' ⊢
    exact h.norm_inner_formula_pow_sub_le_of_pos grpD grp hD hW hU hg hχ hε hwε hp1 hp hμ R hδ hγ hl
      hS ht0 ht hN hx hω hJ hJω hω1 hO hT'

end WeightedSteps

end ManyBody

end
