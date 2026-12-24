/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LightConeSimulation
import LGTLean.Reduction.Digital.DigitalLocalObservable
import LGTLean.Reduction.Digital.UntruncatedLocalOrder

/-!
# The cutoff and the number of steps for a local observable in lattice gauge theory

A digital simulation of a lattice gauge theory cuts off the flux of every link and replaces the
evolution by `N` steps of a product formula of order `p`. For a bounded observable `O`, a time `T`
and a precision `ε`, explicit values of the cutoff `k + m` and of `N` are sufficient
(`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le_light_cone`). They do not depend on
the size of the lattice, and only the state in the light cone of `O` enters: on the links of the
terms at distance at most `ℓ` from `O`, with `ℓ` a constant times `|T| + log(1/ε)`, the flux is at
most `k` and the electric energies have derivatives with moments of order `p`. Elsewhere the state
may have electric fields of any size.

The cutoff exceeds `k` by a constant times `|T| + log(1/ε)`, and `N` is `ε^{-1/p}` times a
polynomial in `|T|` that does not contain the cutoff. In
`LGTLean/Reduction/Digital/DigitalLocalObservable.lean` the flux of the state is at most `k` on
every link of the lattice, and the bound for `N` contains the steps of the electric energy at the
cutoff and an exponential of `|T|`. A state that is known by its moments only needs a cutoff that is
a power of `1/ε`, see `LGTLean/Net/Leakage/LightConeSimulation.lean`.

*Hypothesis (paths).* Closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as in `LGTLean/Reduction/Digital/TruncatedSimulation.lean`.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`,
`thm:truncate_ham`, for the truncation error of the whole state, and line 486 for the question of
bounds for local observables that respect locality. Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `app.tex`, `prop:pf-local-obs`, for product formulas and local observables with
bounded terms. The total bound is in neither.
-/

open Matrix ManyBody ProductFormula
open scoped lp InnerProductSpace Nat

noncomputable section

namespace LGT

namespace GaugeSystem

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL AL' : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ e, Ring (AL' e)] [∀ e, Algebra ℂ (AL' e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  {S' : GaugeSystem Λ D AL' AM (Module.End ℂ M)} {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {τ : ∀ v, AM v} {b : Module.Basis κ ℂ M}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]

/-- **The cutoff and the number of steps for a local observable in lattice gauge theory.** Let `U`
be the unitary group of the Hamiltonian with all values of the flux, with electric and mass energies
`F_i(q_i)` of which half the second differences are at most `σ`. Cut the link variables off at flux
`k + m`, group the terms into `K` parts in any way, and let `𝒮` be a product formula of order
`p ≥ 1` with `∑_{j : κ_j = κ} |a_j| ≤ γ` for every part, `γ ≥ 1`.

Let the terms at every link and vertex be at most `q` and have total norm at most `χ`, and let every
term have norm at most `c₀` and act on at most `s` links and vertices. Let the bounded observable
`O` be away from the terms outside `S₀`, and let the balls of radius `r` around the terms of `S₀`
have at most `C (1 + r)^d` elements.

On the terms at distance at most `ℓ` from `S₀`, let the state `x` have flux at most `k` on every
link and moments `‖|F_i'(q_i)|^p x‖ ≤ m₀^p ‖x‖` on every link and vertex; nothing is assumed on the
other links. With `V_μ(u) = C d! (2 + u)^d / (1 - e^{-μ})^{d+1}`, `ρ = 2 e^μ s χ (1 + K γ) |T|` and
`A = γ^{p+1}/(p+1) 2 e p! (2 s (2 χ + 3 (m₀ + 4 p (1 + γ χ |T|) σ)))^p (s q + 1)^p V_μ(ρ/μ)`,
the expectation values of `O` in `U(T) x` and `𝒮(T/N)^N x` differ by at most `ε ‖O‖ ‖x‖²` if

* `ℓ ≥ (2/μ) (ρ + log(8 (3 + γ) c₀ |S₀| |T| V_{μ/2}(0) / ε))`;
* `m ≥ e² χ|T|` and `m ≥ log(16 √s c₀ |S₀| C (1 + ℓ)^d |T| / ε)`;
* `N ≥ (4 c₀ |S₀| A |T|^{p+1} / ε)^{1/p}`. -/
theorem norm_inner_sub_inner_formula_pow_le_light_cone (h : S.IsUnitary τ b) {f : E → κ → ℕ}
    (hf : S.IsFluxHeight b f) {qE : E → κ → ℤ}
    (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
    (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
    (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {k m : ℕ} (hc : S'.IsCutoffOf S b f (k + m))
    {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
    (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
    {σ : ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ) (hσ0 : 0 ≤ σ) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ)
    {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s)
    {q : ℕ} (hq : ∀ i, ({a | i ∈ termSites plaq hop a} : Finset (P ⊕ H)).card ≤ q)
    {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : ∀ a, fluxTermBound n β t a ≤ c₀)
    {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
    {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D₀ i +
      ∑ a with grp a = κ, fluxTerms S' τ plaq β hop t a))
    {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
    {S₀ : Finset (P ⊕ H)} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hO : ∀ a ∉ S₀, IsAwayFrom b (fluxTerms S τ plaq β hop t) (Sum.elim qE qV)
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) f (fluxTermsAt plaq hop) O a)
    {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ}
    (hball : ∀ a ∈ S₀, ∀ R : ℕ,
      ((graphBall (termGraph plaq hop) a R).card : ℝ) ≤ C * (1 + R) ^ d)
    {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) {T : ℝ}
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m₀ : ℝ} (hm₀ : 0 ≤ m₀) {ℓ : ℕ}
    (hx : ∀ e, (∃ a, .inl e ∈ termSites plaq hop a ∧ ∃ a₀ ∈ S₀,
      (termGraph plaq hop).edist a₀ a ≤ ℓ) → x ∈ cutoffSpace fun j ↦ f e j ≤ k)
    (hx' : ∀ i, (∃ a, i ∈ termSites plaq hop a ∧ ∃ a₀ ∈ S₀,
        (termGraph plaq hop).edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ p) (m₀ ^ p * ‖x‖) x)
    {ρ A ε : ℝ} (hρ : ρ = 2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K * γ) * |T|))
    (hA : A = γ ^ (p + 1) / (p + 1) * (2 * Real.exp 1 * p ! *
      (2 * s * (2 * χ + 3 * (m₀ + 4 * p * (1 + γ * χ * |T|) * σ))) ^ p *
        ((s * q + 1) ^ p * coneVolume C μ d (ρ / μ)))) (hε : 0 < ε)
    (hℓ : 2 / μ * (ρ + Real.log
      (8 * (3 + γ) * c₀ * S₀.card * |T| * coneVolume C (μ / 2) d 0 / ε)) ≤ ℓ)
    (hm : Real.exp 2 * (χ * |T|) ≤ m)
    (hm' : Real.log (16 * √s * c₀ * S₀.card * (C * (1 + ℓ) ^ d) * |T| / ε) ≤ m)
    (hNε : (4 * c₀ * S₀.card * A * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  have hq' := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hW
  refine hU.norm_inner_sub_inner_formula_pow_le_light_cone (g := s * χ) (n := s) (L := s)
    (q := s * q) (Γ := termGraph plaq hop) hT (hq'.chargeSteps hσ) grpD grp hW (by positivity)
    (fun a ↦ sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs a) hχ0 hχ
    (fun e ↦ le_of_eq_of_le (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff])
      fun _ _ ↦ rfl) (hχ (.inl e))) (fun a a' ha ↦ ?_)
    (card_not_disjoint_termSites_le plaq hop hs hq) hc0 hc₀ (fun a ↦ ?_)
    (ncard_fluxTermsAt_le plaq hop hs) (S₀ := S₀)
    (fun a ha ↦ (hO a ha).of_eq fun i j k hij ↦ by rw [hij]) hμ (hasBallGrowth_of_graphBall hball)
    hγ hl hp hS hN hm₀ (fun _ ↦ le_rfl) hσ0 (fun e he ↦ hx e ?_) (fun i hi ↦ hx' i ?_) hρ
    (hA.trans ?_) hε hℓ hm hm' hNε
  · by_cases haa : a' = a
    · exact .inl haa
    · exact .inr ⟨fun h1 ↦ haa h1.symm, .inl ha⟩
  · refine (le_of_eq ?_).trans (hs a)
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  · obtain ⟨a, ha, he⟩ := he
    exact ⟨a, (mem_fluxTermsAt_iff plaq hop).1 ha, he⟩
  · obtain ⟨a, ha, hi⟩ := hi
    exact ⟨a, by simpa using ha, hi⟩
  · push_cast
    ring_nf

end IsUnitary

end GaugeSystem

end LGT

end
