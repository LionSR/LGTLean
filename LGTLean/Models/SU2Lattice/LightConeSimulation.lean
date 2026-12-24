/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.DigitalLocalObservable
import LGTLean.Models.SU2Lattice.UntruncatedOrder
import LGTLean.Reduction.Digital.LightConeSimulation

/-!
# The cutoff and the number of steps for a local observable of `SU(2)` lattice gauge theory

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice, with all
spins, is simulated with the links cut off at the spin `2 j ≤ k + r` and `N` steps of a product
formula of any order `p`.
`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_formula_pow_le_light_cone` gives explicit `r` and
`N` for which the expectation value of a bounded local observable at time `T` has an error of at
most `ε ‖O‖ ‖x‖²`: `r` is a constant times `|T| + log(1/ε)`, and `N` is `ε^{-1/p}` times a
polynomial in `|T|` that does not contain `r`. Neither depends on the size of the lattice. The state
has spins `2 j_e ≤ k` on the links in the light cone of the observable, and any spin on the others.

It is the case of the gauge group `SU(2)` of
`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le_light_cone`, with the same
restriction on the paths.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

*Sources.* As for `LGTLean/Reduction/Digital/LightConeSimulation.lean`; the cutoff for the
whole state of the `SU(2)` theory is in arXiv:2110.06942, `main_quantum.tex`,
`rem:ham_truncation_models`.
-/

open Matrix ManyBody ProductFormula
open scoped lp InnerProductSpace Nat

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The cutoff and the number of steps for a local observable of `SU(2)` lattice gauge theory with
fermions.** Let the terms at every link and vertex be at most `q` and have total norm at most `χ`.
Let `4 |β_p| ≤ c₀`, `2 |t_e| ≤ c₀`, let every loop have at most `n ≥ 3` links, and let the balls of
radius `R` around the terms of `S₀` have at most `C (1 + R)^w` elements. Let the bounded observable
`O` be away from the terms outside `S₀`.

Let the state `x` have spins `2 j_e ≤ k` on the links of the terms at distance at most `ℓ` from
`S₀`, with no assumption on the other links, and let `|g²| (k + 1)/4 ≤ d` and `|m_v| ≤ d`. Let
`W_κ` be the evolutions of `K` parts of the Hamiltonian with links cut off at `2 j ≤ k + r`, and `𝒮`
a product formula of order `p ≥ 1` with `∑_{j : κ_j = κ} |a_j| ≤ γ` for every part, `γ ≥ 1`. With
`V_ν(u) = C w! (2 + u)^w / (1 - e^{-ν})^{w+1}`, `ρ = 2 e^ν n χ (1 + K γ) |T|` and
`A = γ^{p+1}/(p+1) 2 e p! (2 n (2 χ + 3 (d + (p/2) (1 + γ χ |T|) |g²|)))^p (n q + 1)^p V_ν(ρ/ν)`,
the expectation values of `O` in `U(T) x` and `𝒮(T/N)^N x` differ by at most `ε ‖O‖ ‖x‖²` if

* `ℓ ≥ (2/ν) (ρ + log(8 (3 + γ) c₀ |S₀| |T| V_{ν/2}(0) / ε))`;
* `r ≥ e² χ|T|` and `r ≥ log(16 √n c₀ |S₀| C (1 + ℓ)^w |T| / ε)`;
* `N ≥ (4 c₀ |S₀| A |T|^{p+1} / ε)^{1/p}`. -/
theorem norm_inner_sub_inner_formula_pow_le_light_cone
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
    (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
    (hlen : ∀ p, (plaq p).2.links.card ≤ n) {q : ℕ}
    (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
    (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
    (hβ : ∀ p, 4 * ‖β p‖ ≤ c₀) (ht : ∀ e, 2 * ‖t e‖ ≤ c₀) {k r : ℕ} {d : ℝ}
    (hdE : |g2| / 4 * (k + 1) ≤ d) (hdV : ∀ v, |m v| ≤ d)
    {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
    {W : K → UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hW : ∀ κ, IsGeneratedBy (configBasis V E) (W κ)
      (truncatedPart D hD Λ plaq β g2 m t (k + r) grpD grp κ))
    {U : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
    {S₀ : Finset (P ⊕ E)}
    {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ] ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hO : ∀ a ∉ S₀, IsAwayFrom (configBasis V E) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
      (charge V E)
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
      (fun e q ↦ (q.2 e).1) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a)
    {ν : ℝ} (hν : 0 < ν) {C : ℝ} {w : ℕ}
    (hball : ∀ a ∈ S₀, ∀ R : ℕ,
      ((graphBall (GaugeSystem.termGraph plaq Λ.linkPath) a R).card : ℝ) ≤ C * (1 + R) ^ w)
    {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
      ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ), IsOrder (productFormula A l) (∑ κ, A κ) p)
    {T : ℝ} {N : ℕ} (hN : 0 < N) {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} {ℓ : ℕ}
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k)
    {ρ A ε : ℝ} (hρ : ρ = 2 * (Real.exp ν * (n * χ)) * ((1 + Fintype.card K * γ) * |T|))
    (hA : A = γ ^ (p + 1) / (p + 1) * (2 * Real.exp 1 * p ! *
      (2 * n * (2 * χ + 3 * (d + p / 2 * (1 + γ * χ * |T|) * |g2|))) ^ p *
        ((n * q + 1) ^ p * coneVolume C ν w (ρ / ν)))) (hε : 0 < ε)
    (hℓ : 2 / ν * (ρ + Real.log
      (8 * (3 + γ) * c₀ * S₀.card * |T| * coneVolume C (ν / 2) w 0 / ε)) ≤ ℓ)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √n * c₀ * S₀.card * (C * (1 + ℓ) ^ w) * |T| / ε) ≤ r)
    (hNε : (4 * c₀ * S₀.card * A * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  refine (isUnitary D hD Λ).norm_inner_sub_inner_formula_pow_le_light_cone (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) (by positivity)
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [le_trans (le_of_eq (by
          change 2 * (Fintype.card (Fin 2) : ℝ) * ‖β p‖ = _
          rw [Fintype.card_fin]; push_cast; ring)) (hβ p),
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hO hν hball hγ hl hp hS
    hN ((by positivity : 0 ≤ |g2| / 4 * ((k : ℝ) + 1)).trans hdE) hx
    (fun i hi ↦ mulNormLE_centralDiff_chargeEnergy g2 m (by positivity) hdE hdV i fun e he ↦
      .of_mem_cutoffSpace (hx e (he ▸ hi)) (fun q hq ↦ ?_) (by positivity)) hρ (hA.trans ?_) hε hℓ
    hr hr' hNε
  · rw [abs_pow, abs_of_nonneg (by positivity)]
    have : ((q.2 e).1 : ℝ) ≤ k := by exact_mod_cast hq
    gcongr
  · rw [show 4 * (p : ℝ) * (1 + γ * χ * |T|) * (|g2| / 8) =
      p / 2 * (1 + γ * χ * |T|) * |g2| by ring]

end Untruncated

end SU2Lattice

end LGT

end
