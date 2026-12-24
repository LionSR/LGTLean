/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LightConeSimulation
import LGTLean.Net.Leakage.UnboundedObservable

/-!
# Unbounded local observables and the state in the light cone

In the setting of `LGTLean.Net.Leakage.LightConeSimulation`, let the observable be an unbounded
function `w` of the configuration that reads a finite set `X` of heights, such as an occupation
number, the electric energy of a link or a product of fluxes, with `|w| ≤ G(max_{i ∈ X} f_i)` for an
increasing `G`. The truncation of the heights at `Λ = k + m` and `N` steps of a product formula
change the expectation value of `w` by at most

`(ε G(Λ) + 2 |X| e^{-2(m+1)} G(Λ + 1)) ‖x‖²`

for the radius of the light cone, the cutoff and the number of steps that give the error
`ε ‖O‖ ‖x‖²` for bounded observables
(`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_formula_pow_le_light_cone`). In particular

* the heights of the state are bounded only in the light cone of the observable;
* the number of steps does not contain the cutoff and is polynomial in the time;
* the number of the other terms, heights and energies does not enter.

*Proof.* The bound for bounded observables applies to `w` cut off at `Λ`, which has the norm `G(Λ)`.
In the evolution without a cutoff the remaining part of `w` is bounded by the amplitudes of the
heights in `X` beyond `Λ` (`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_le_of_bounded`). In the
simulation it vanishes: the truncated terms preserve every single condition `f_i ≤ Λ`
(`ManyBody.ChargeTerms.preserves_truncated_height`), so that the heights in `X` do not exceed the
cutoff, although other heights of the state may.

These statements mention no gauge theory and belong in QICLean.

*Sources.* As for `LGTLean.Net.Leakage.LightConeSimulation`. Tong, Albert, McClean, Preskill and Su,
arXiv:2110.06942, `main_quantum.tex`, line 486, raise the question of the error of unbounded and of
local observables. The bound of this file is not in the source.
-/

open LGT ProductFormula
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ} {rel : τ → τ → Prop}

/-- **The cutoff and the number of steps for an unbounded local observable, from the state in the
light cone.** In the situation of
`ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_light_cone`, with the same conditions on
the radius `ℓ` of the light cone, the cutoff `Λ = k + m` and the number `N` of steps, let `w` be a
real function of the configuration such that

* `|w| ≤ G(max_{i ∈ X} f_i)` for a finite set `X` of heights and an increasing `G ≥ 0` that grows by
  at most the factor `K'` in one step beyond `Λ`, with `(m + 2)² ≥ 2 K' (χ|t|)²`;
* the terms outside `S₀` change neither `w` nor the heights in `X`.

Let the state `x` have the heights in `X` at most `k`, in addition to those changed by the terms at
distance at most `ℓ` from `S₀`. The expectation values of `w` in the states `U(t) x` and
`𝒮(t/N)^N x` differ by at most `(ε G(Λ) + 2 |X| e^{-2(m+1)} G(Λ + 1)) ‖x‖²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_formula_pow_le_light_cone {h' : I → κ → ℝ} {σ : I → ℝ}
    [Fintype τ] [Fintype I] [Finite ι] [DecidableRel rel]
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
    (h : ChargeTerms b D T c ω r f s rel) (hs : ChargeSteps b T ω h' σ r) {k m : ℕ}
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
    {K : Type*} [DecidableEq K] [Fintype K] (grpD : I → K) (grp : τ → K)
    {W : K → UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D i +
      ∑ a with grp a = κ, ChargeTerms.truncatedTerm b T f s (k + m) a))
    {g χ : ℝ} (hg0 : 0 ≤ g) (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ0 : 0 ≤ χ)
    (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hχ' : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    {Γ : SimpleGraph τ} (hrel : ∀ a a', rel a a' → a' = a ∨ Γ.Adj a a') {q : ℕ}
    (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
    (hc₀ : ∀ a, c a ≤ c₀) {L n : ℕ} (hL : ∀ a, {i | a ∈ r i}.ncard ≤ L)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) {S₀ : Finset τ} {w : κ → ℝ} {X : Finset ι} {G : ℕ → ℝ}
    (hG0 : 0 ≤ G 0) (hG : Monotone G) (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j))
    (hX : ∀ i ∈ X, s i ⊆ S₀) (hwT : ∀ a ∉ S₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l)
    {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ} (hball : HasBallGrowth Γ S₀ C d)
    {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ}
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m₀ σ₀ : ℝ} (hm₀ : 0 ≤ m₀) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀) {ℓ : ℕ}
    (hx : ∀ i, (∃ a ∈ s i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) → x ∈ cutoffSpace fun j ↦ f i j ≤ k)
    (hxX : ∀ i ∈ X, x ∈ cutoffSpace fun j ↦ f i j ≤ k)
    (hx' : ∀ i, (∃ a ∈ r i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) →
      MulNormLE (fun j ↦ |h' i j| ^ p) (m₀ ^ p * ‖x‖) x)
    {ρ A ε : ℝ} (hρ : ρ = 2 * (Real.exp μ * g) * ((1 + Fintype.card K * γ) * |t|))
    (hA : A = γ ^ (p + 1) / (p + 1) * (2 * Real.exp 1 * p ! *
      (2 * (2 * g + 3 * (L * (m₀ + 4 * p * (1 + γ * χ * |t|) * σ₀)))) ^ p *
        ((q + 1) ^ p * coneVolume C μ d (ρ / μ)))) (hε : 0 < ε)
    (hℓ : 2 / μ * (ρ + Real.log
      (8 * (3 + γ) * c₀ * S₀.card * |t| * coneVolume C (μ / 2) d 0 / ε)) ≤ ℓ)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * c₀ * S₀.card * (C * (1 + ℓ) ^ d) * |t| / ε) ≤ m)
    (hNε : (4 * c₀ * S₀.card * A * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) {K' : ℝ}
    (hK : ∀ l, k + m < l → G (l + 1) ≤ K' * G l)
    (hKm : 2 * K' * (χ * |t|) ^ 2 ≤ (m + 2) ^ 2) :
    |∑' j, w j * ‖U t x j‖ ^ 2 -
        ∑' j, w j * ‖(UnitaryFlow.formula W l (t / N) ^ N) x j‖ ^ 2| ≤
      (ε * G (k + m) + 2 * X.card * Real.exp (-(2 * (m + 1))) * G (k + (m + 1))) * ‖x‖ ^ 2 :=
  hU.abs_tsum_sub_tsum_le_of_bounded_of_le (S₀ := ↑S₀) h hε.le (fun _ hO ↦
    hU.norm_inner_sub_inner_formula_pow_le_light_cone h hs grpD grp hW hg0 hg hχ0 hχ hχ' hrel hq hc0
      hc₀ hL hn (fun a ha ↦ hO a (by simpa using ha)) hμ hball hγ hl hp hS hN hm₀ hσ₀ hσ0 hx hx' hρ
      hA hε hℓ hm hm' hNε) hχ0 (fun i _ ↦ hχ' i) hG0 hG hw
    (fun i hi ↦ Finset.coe_subset.2 (hX i hi)) (fun a ha ↦ hwT a (by simpa using ha)) hxX
    (fun i hi ↦ UnitaryFlow.formula_pow_mem (fun k ↦ h.preserves_truncated_height _ _ (hW k) i) l
      (t / N) N (monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hxX i hi))) hm hK hKm

end ManyBody

end
