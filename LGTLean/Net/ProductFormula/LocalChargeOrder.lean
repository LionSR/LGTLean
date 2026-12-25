/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.DrivenChargeOrder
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

They are the cases of constant coefficients of the bounds in
`LGTLean/Net/ProductFormula/DrivenChargeOrder.lean`, where there is also a bound for arbitrary
weights of the terms and an arbitrary set of terms.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, `prelim.tex`, `eq:pf2k` (Suzuki's formulas), and `app.tex`,
`prop:pf-local-obs`, for bounded operators; the bounds for unbounded energies are not in the source.
-/

open ManyBody ProductFormula
open scoped lp InnerProductSpace Nat

noncomputable section

namespace ManyBody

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

variable {Γ : SimpleGraph τ} (hrel : ∀ a a', rel a a' → a' = a ∨ Γ.Adj a a') {q : ℕ}
  (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) (hg0 : 0 ≤ g) {c₀ : ℝ} (hc₀ : ∀ a, c a ≤ c₀)
  (hc0 : 0 ≤ c₀) {L : ℕ} (hL : ∀ a, ({i | a ∈ r i} : Finset I).card ≤ L) {S₀ : Finset τ}
  {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {μ : ℝ} (hμ : 0 < μ)
  {C : ℝ} {d : ℕ} (hball : HasBallGrowth Γ S₀ C d)
include hrel hq hg0 hc₀ hc0 hL hO hμ hball

/-- **The error in a local observable does not depend on the number of terms and charges, for a
product formula of any order and unbounded energies.** Let the bounded observable `O` commute with
the influence sets of the terms outside `S₀`, and let the related terms be equal or neighbours in a
graph `Γ` in which every ball of radius `r` around a term of `S₀` has at most `C (1 + r)^d`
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
  obtain ⟨ς, W', ψ, hς, hW', hψ, h1, h2⟩ := ((hs.mono (σ' := fun i ↦ σ i + 1)
    fun i ↦ by linarith).weightedSteps hc hT hTs hcomm hdisj (fun i ↦ by linarith [hs.nonneg i])
      le_rfl).exists_isDrivenSolution_const grpD grp hD hW hU l t hN x
  have key := hs.norm_inner_drivenFormula_sub_le_volume hc hT hTs hcomm hdisj hg hχ0 hχ grpD grp hD
    (slowCoefficients_const (fun _ ↦ hς) (|t| / N) N)
    (slowCoefficients_const (fun _ ↦ hς) (|t| / N) N) (abs_nonneg t) hN hW' hψ hγ hl hp hS hrel hq
    hg0 hc₀ hc0 hL hO hμ hball le_rfl le_rfl hm hσ₀ hσ0 ℓ hx
  rw [h1, h2] at key
  refine key.trans_eq ?_
  simp only [drivenTrotterError, zero_mul, zero_div, add_zero]
  ring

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
