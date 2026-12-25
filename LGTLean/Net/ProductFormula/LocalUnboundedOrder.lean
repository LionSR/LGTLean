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

omit [DecidableRel rel] [∀ a i, Decidable (a ∈ r i)] [Fintype K] in
/-- **Constant coefficients.** The product formula over the unitary groups `W_k` for the time `t`
and the unitary group `U` are a formula and a solution for the time `|t|` and the constant
coefficients `±1`. -/
theorem exists_isDrivenSolution_const {D : I → Module.End ℂ M}
    (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
      (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (l : List (ℝ × K)) (t : ℝ) {N : ℕ} (hN : 0 < N)
    (x : ℓ²(κ, ℂ)) : ∃ (ς : ℝ) (W' : K → UnitaryFlow ℓ²(κ, ℂ)) (ψ : ℝ → ℓ²(κ, ℂ)), |ς| ≤ 1 ∧
      (∀ n k, IsGeneratedBy b (W' k)
        (∑ i with grpD i = k, ((stepMean (fun _ ↦ ς) (|t| / N) n : ℝ) : ℂ) • D i +
          ∑ a with grp a = k, ((stepMean (fun _ ↦ ς) (|t| / N) n : ℝ) : ℂ) • T a)) ∧
      IsDrivenSolution (fun _ k ↦ ∑ i, ς * E i k) (fun _ ↦ ∑ a, ς • extendL2 b (T a)) x ψ ∧
      ψ |t| = U t x ∧ UnitaryFlow.drivenFormula (fun _ ↦ W') l (|t| / N) N =
        UnitaryFlow.formula W l (t / N) ^ N := by
  -- a unitary group `V` with the generator `ς H`, `ς = ±1`
  suffices key : ∃ (ς : ℝ) (R : UnitaryFlow ℓ²(κ, ℂ) → UnitaryFlow ℓ²(κ, ℂ)),
      (∀ n, stepMean (fun _ ↦ ς) (|t| / N) n = ς) ∧ |ς| ≤ 1 ∧
      (∀ V H, IsGeneratedBy b V H → IsGeneratedBy b (R V) ((ς : ℂ) • H)) ∧ R U |t| x = U t x ∧
      UnitaryFlow.formula (fun k ↦ R (W k)) l (|t| / N) = UnitaryFlow.formula W l (t / N) by
    obtain ⟨ς, R, hm, hς, hR, h1, h2⟩ := key
    have hA := (IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a).smul (ς : ℂ)
    refine ⟨ς, fun k ↦ R (W k), fun s ↦ R U s x, hς, fun n k ↦ ?_, ?_, h1, ?_⟩
    · rw [hm, ← Finset.smul_sum, ← Finset.smul_sum, ← smul_add]
      exact hR _ _ (hW k)
    · have h3 := (hR _ _ hU).isDrivenSolution (ω := fun k ↦ ∑ i, ς * E i k)
        (A := (ς : ℂ) • ∑ a, T a) (fun k ↦ by
          simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, hD,
            ← Finset.sum_smul, smul_add, smul_smul, ← Finset.mul_sum, Complex.ofReal_mul,
            Complex.ofReal_sum]) hA (fun x y ↦ by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, map_smulₛₗ,
            h.symm, Complex.conj_ofReal]) x
      convert h3 using 2
      rw [extendL2_smul (IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a),
        extendL2_sum _ fun a _ ↦ h.bounded a, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (Complex.coe_smul _ _).symm
    · rw [UnitaryFlow.drivenFormula_const, h2]
  have hσ : t ≠ 0 → |t| / N ≠ 0 := fun ht ↦
    div_ne_zero (abs_ne_zero.2 ht) (Nat.cast_ne_zero.2 hN.ne')
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ⟨-1, UnitaryFlow.reverse, stepMean_const _ (hσ ht.ne), by simp, fun V H hV ↦ ?_, ?_, ?_⟩
    · simpa using hV.reverse
    · change U (-|t|) x = _
      rw [abs_of_neg ht, neg_neg]
    · rw [UnitaryFlow.formula_reverse, abs_of_neg ht, neg_div, neg_neg]
  · refine ⟨0, fun _ ↦ .ofBounded 0 (IsSelfAdjoint.zero _), fun n ↦ by simp [stepMean], by simp,
      fun V H _ y ↦ ?_, by simp [UnitaryFlow.ofBounded_apply], ?_⟩
    · exact (UnitaryFlow.hasDerivAt_ofBounded _ (IsSelfAdjoint.zero _) (toL2 b y)).congr_deriv
        (by simp)
    · ext1 y
      rw [abs_zero, zero_div, UnitaryFlow.formula_zero_apply, UnitaryFlow.formula_zero_apply]
  · exact ⟨1, id, stepMean_const _ (hσ ht.ne'), by simp, fun V H hV ↦ by simpa using hV,
      by simp [abs_of_pos ht], by simp [abs_of_pos ht]⟩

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
  obtain ⟨ς, W', ψ, hς, hW', hψ, h1, h2⟩ :=
    h.exists_isDrivenSolution_const grpD grp hD hW hU l t hN x
  have key := h.norm_inner_drivenFormula_sub_le
    (slowCoefficients_const (fun _ ↦ hς) (|t| / N) N)
    (slowCoefficients_const (fun _ ↦ hς) (|t| / N) N) hε hwε hχ hg hp1 hp hμ hω hJ hJω grpD grp R
    hδ hγ hl hS hD (abs_nonneg t) hN rfl hW' hψ ht hx hω1 hO hT'
  rw [h1, h2] at key
  refine key.trans_eq ?_
  ring

end WeightedSteps

end ManyBody

end
