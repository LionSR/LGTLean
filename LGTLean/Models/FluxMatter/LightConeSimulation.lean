/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.DigitalLocalObservable
import LGTLean.Models.FluxMatter.UntruncatedOrder
import LGTLean.Reduction.Digital.LightConeSimulation

/-!
# The cutoff and the number of steps for a local observable of `U(1)` lattice gauge theory

Compact lattice QED with staggered fermions on a finite lattice, with all integer fluxes, is
simulated with the links cut off at `|l| ≤ k + r` and `N` steps of a product formula of any order
`p`. `LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_light_cone` gives explicit `r` and `N` for
which the expectation value of a bounded local observable at time `T` has an error of at most
`ε ‖O‖ ‖x‖²`: `r` is a constant times `|T| + log(1/ε)`, and `N` is `ε^{-1/p}` times a polynomial in
`|T|` that does not contain `r`. Neither depends on the size of the lattice. The state has flux at
most `k` on the links in the light cone of the observable, and any flux on the others.

*Unbounded observables.* The same `r` and `N` suffice for the electric energy of a link
(`LGT.FluxMatter.abs_tsum_electricEnergy_sub_formula_pow_le_light_cone`), for a product of the
fluxes of several links (`LGT.FluxMatter.abs_tsum_prod_flux_sub_formula_pow_le_light_cone`) and for
any function of the fluxes of finitely many links that does not grow too fast
(`LGT.FluxMatter.abs_tsum_flux_sub_formula_pow_le_light_cone`). The norm of `O` is replaced by the
size of the function at the cutoff, and a remainder `e^{-2(r+1)}` is added.

These are the cases of the gauge group `U(1)` of
`LGT.GaugeSystem.IsUnitary.norm_inner_sub_inner_formula_pow_le_light_cone` and
`LGT.GaugeSystem.IsUnitary.abs_tsum_sub_tsum_formula_pow_le_light_cone`, with the same
restriction on the paths. The electric energies are arbitrary functions of the flux with bounded
second differences.

*Sources.* As for `LGTLean/Reduction/Digital/LightConeSimulation.lean`; the cutoff for the
whole state of the `U(1)` theory is in arXiv:2110.06942, `main_quantum.tex`,
`rem:ham_truncation_models`, and the question of bounds for unbounded observables in line 486.
-/

open Matrix ManyBody ProductFormula
open scoped lp InnerProductSpace Nat

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (f : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {σ : ℝ}
  (hσ0 : 0 ≤ σ) (hσ : ∀ e l, |halfSecondDiff (f e) l| ≤ σ) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {q : ℕ}
  (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
  (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
  (hβ : ∀ p, 2 * ‖β p‖ ≤ c₀) (ht : ∀ e, ‖t e‖ ≤ c₀) {k r : ℕ} {d : ℝ} (hd0 : 0 ≤ d)
  (hdE : ∀ e (l : ℤ), l.natAbs ≤ k → |centralDiff (f e) l| ≤ d) (hdV : ∀ v, |m v| ≤ d)
  {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
  {W : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis ℤ V E) (W κ)
    (truncatedPart c Λ s f m plaq β t (k + r) grpD grp κ))
  {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))
  {S₀ : Finset (P ⊕ E)}
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {w : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (GaugeSystem.termGraph plaq Λ.linkPath) a R).card : ℝ) ≤ C * (1 + R) ^ w)
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
    IsOrder (productFormula A l) (∑ κ, A κ) p) {T : ℝ} {N : ℕ} (hN : 0 < N)
  {x : ℓ²(Config ℤ V E, ℂ)} {ℓ : ℕ}
  (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
      (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
    x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k)
  {ρ A ε : ℝ} (hρ : ρ = 2 * (Real.exp μ * (n * χ)) * ((1 + Fintype.card K * γ) * |T|))
  (hA : A = γ ^ (p + 1) / (p + 1) * (2 * Real.exp 1 * p ! *
    (2 * n * (2 * χ + 3 * (d + 4 * p * (1 + γ * χ * |T|) * σ))) ^ p *
      ((n * q + 1) ^ p * coneVolume C μ w (ρ / μ)))) (hε : 0 < ε)
  (hℓ : 2 / μ * (ρ + Real.log
    (8 * (3 + γ) * c₀ * S₀.card * |T| * coneVolume C (μ / 2) w 0 / ε)) ≤ ℓ)
  (hr : Real.exp 2 * (χ * |T|) ≤ r)
  (hr' : Real.log (16 * √n * c₀ * S₀.card * (C * (1 + ℓ) ^ w) * |T| / ε) ≤ r)
  (hNε : (4 * c₀ * S₀.card * A * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N)
include hplaq hloop hσ0 hσ hχ0 hχE hχV hn hlen hqE hqV hc0 hβ ht hd0 hdE hdV hW hU hμ hball hγ hl
  hp hS hN hx hρ hA hε hℓ hr hr' hNε

/-- **The cutoff and the number of steps for a local observable of `U(1)` lattice gauge theory with
staggered fermions.** Let half the second differences of the electric energies `f_e` be at most `σ`,
and let the terms at every link and vertex be at most `q` and have total norm at most `χ`. Let
`2 |β_p| ≤ c₀`, `|t_e| ≤ c₀`, let every loop have at most `n ≥ 3` links, and let the balls of radius
`R` around the terms of `S₀` have at most `C (1 + R)^w` elements. Let the bounded observable `O` be
away from the terms outside `S₀`.

Let the state `x` have flux at most `k` on the links of the terms at distance at most `ℓ` from `S₀`,
with no assumption on the other links, and let `|f_e'(l)| ≤ d` for `|l| ≤ k` and `|m_v| ≤ d`. Let
`W_κ` be the evolutions of `K` parts of the Hamiltonian with links cut off at `k + r`, and `𝒮` a
product formula of order `p ≥ 1` with `∑_{j : κ_j = κ} |a_j| ≤ γ` for every part, `γ ≥ 1`. With
`V_μ(u) = C w! (2 + u)^w / (1 - e^{-μ})^{w+1}`, `ρ = 2 e^μ n χ (1 + K γ) |T|` and
`A = γ^{p+1}/(p+1) 2 e p! (2 n (2 χ + 3 (d + 4 p (1 + γ χ |T|) σ)))^p (n q + 1)^p V_μ(ρ/μ)`,
the expectation values of `O` in `U(T) x` and `𝒮(T/N)^N x` differ by at most `ε ‖O‖ ‖x‖²` if

* `ℓ ≥ (2/μ) (ρ + log(8 (3 + γ) c₀ |S₀| |T| V_{μ/2}(0) / ε))`;
* `r ≥ e² χ|T|` and `r ≥ log(16 √n c₀ |S₀| C (1 + ℓ)^w |T| / ε)`;
* `N ≥ (4 c₀ |S₀| A |T|^{p+1} / ε)^{1/p}`. -/
theorem norm_inner_sub_inner_formula_pow_le_light_cone
    {O : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)}
    (hO : ∀ a ∉ S₀, IsAwayFrom (configBasis ℤ V E)
      (GaugeSystem.fluxTerms (system (integerPairing c) 1 (integerPairing_one c) Λ s)
        (τ (𝕜 := ℂ)) plaq β Λ.linkPath t) (charge V E)
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
      (fun e q ↦ (q.2 e).natAbs) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  exact (isUnitary _ 1 _ Λ s).norm_inner_sub_inner_formula_pow_le_light_cone (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m)
    (abs_halfSecondDiff_chargeEnergy_le' f m hσ0 hσ) hσ0 hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [by simpa [GaugeSystem.fluxTermBound] using hβ p,
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hμ hball hγ hl hp hS
    hN hd0 hx (fun i hi ↦ mulNormLE_centralDiff_chargeEnergy f m hd0 hdV i fun e he ↦
      .of_mem_cutoffSpace (hx e (he ▸ hi)) (fun q hq ↦ by
        rw [abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdE e _ hq) p)
        (pow_nonneg hd0 p)) hρ hA hε hℓ hr hr' hNε hO

/-- **The cutoff and the number of steps for an unbounded function of the fluxes of `U(1)`
lattice gauge theory.** Let `u` be a real function of the fluxes `l_e` of the links of a finite set
`Y`, with `|u| ≤ Γ(max_{e ∈ Y} |l_e|)` for an increasing `Γ ≥ 0` that grows by at most the
factor `K'` in one step beyond the cutoff `k + r`, and let every term that acts on a link of `Y`
belong to `S₀`.
Under the conditions on `ℓ`, `r` and `N` of
`LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_light_cone` and `(r + 2)² ≥ 2 K' (χ|T|)²`,
the expectation values of `u` in `U(T) x` and `𝒮(T/N)^N x` differ by at most
`(ε Γ(k + r) + 2 |Y| e^{-2(r+1)} Γ(k + r + 1)) ‖x‖²`. -/
theorem abs_tsum_flux_sub_formula_pow_le_light_cone {Y : Finset E}
    (hYS : ∀ a, ∀ e ∈ Y, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a → a ∈ S₀)
    {u : (E → ℤ) → ℝ} (hwY : ∀ l l', (∀ e ∈ Y, l e = l' e) → u l = u l') {Γ : ℕ → ℝ}
    (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ) (hw : ∀ l, |u l| ≤ Γ (Y.sup fun e ↦ (l e).natAbs)) {K' : ℝ}
    (hK : ∀ l, k + r < l → Γ (l + 1) ≤ K' * Γ l) (hKm : 2 * K' * (χ * |T|) ^ 2 ≤ (r + 2) ^ 2) :
    |∑' q, u q.2 * ‖U T x q‖ ^ 2 -
        ∑' q, u q.2 * ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * Γ (k + r) + 2 * Y.card * Real.exp (-(2 * (r + 1))) * Γ (k + (r + 1))) * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  refine (isUnitary _ 1 _ Λ s).abs_tsum_sub_tsum_formula_pow_le_light_cone (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m)
    (abs_halfSecondDiff_chargeEnergy_le' f m hσ0 hσ) hσ0 hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [by simpa [GaugeSystem.fluxTermBound] using hβ p,
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hμ hball hγ hl hp hS
    hN hd0 hx (fun i hi ↦ mulNormLE_centralDiff_chargeEnergy f m hd0 hdV i fun e he ↦
      .of_mem_cutoffSpace (hx e (he ▸ hi)) (fun q hq ↦ by
        rw [abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdE e _ hq) p)
        (pow_nonneg hd0 p)) hρ hA hε hℓ hr hr' hNε
    (X := Y.map .inl) (fun a ha ↦ ?_) (w := fun q ↦ u q.2)
    (fun q q' h ↦ hwY _ _ fun e he ↦ h (.inl e) (Finset.mem_map_of_mem _ he))
    (fun e he ↦ Finset.mem_map_of_mem _ he) hΓ0 hΓ (fun q ↦ hw _) (fun e he ↦ ?_) hK hKm
  · obtain ⟨i, hi, hiY⟩ := Finset.not_disjoint_iff.1 ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hiY
    exact hYS a e he hi
  · have h1 : .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath (.inr e) := by
      simp [GaugeSystem.termSites, Lattice.linkPath, Lattice.Path.links]
    exact hx e ⟨_, h1, _, hYS _ e he h1, by simp⟩

/-- **The electric energy of one link in a digital simulation of `U(1)` lattice gauge theory, from
the state in the light cone.** For the energy `a l²`, `a ≥ 0`, of a link `e₀`, if every term that
acts on the link belongs to `S₀`, under the conditions on `ℓ`, `r` and `N` of
`LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_light_cone`, the expectation values in the
theory with all fluxes and in the simulation differ by at most
`(ε a (k + r)² + 2 e^{-2(r+1)} a (k + r + 1)²) ‖x‖²`. -/
theorem abs_tsum_electricEnergy_sub_formula_pow_le_light_cone {e₀ : E}
    (he₀ : ∀ a, .inl e₀ ∈ GaugeSystem.termSites plaq Λ.linkPath a → a ∈ S₀) {a : ℝ} (ha : 0 ≤ a) :
    |∑' q, a * (q.2 e₀ : ℝ) ^ 2 * ‖U T x q‖ ^ 2 -
        ∑' q, a * (q.2 e₀ : ℝ) ^ 2 * ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * (a * (k + r : ℕ) ^ 2) + 2 * Real.exp (-(2 * (r + 1))) * (a * (k + (r + 1) : ℕ) ^ 2)) *
        ‖x‖ ^ 2 := by
  have h1 := abs_tsum_flux_sub_formula_pow_le_light_cone c Λ s f m plaq β t hplaq hloop hσ0 hσ hχ0
    hχE hχV hn hlen hqE hqV hc0 hβ ht hd0 hdE hdV grpD grp hW hU hμ hball hγ hl hp hS hN hx hρ hA hε
    hℓ hr hr' hNε (Y := {e₀})
    (fun a e he ↦ Finset.mem_singleton.1 he ▸ he₀ a) (u := fun l ↦ a * (l e₀ : ℝ) ^ 2)
    (fun l l' h ↦ by simp only [h e₀ (Finset.mem_singleton_self e₀)])
    (Γ := fun l ↦ a * (l : ℝ) ^ 2) (by simp) (fun l l' h ↦ by dsimp only; gcongr)
    (fun l ↦ by
      rw [Finset.sup_singleton, abs_of_nonneg (by positivity), Nat.cast_natAbs, Int.cast_abs,
        sq_abs])
    (K' := 4) (fun l hl ↦ by
      have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.zero_le _).trans_lt hl
      have h2 : ((l + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by push_cast; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 ha])
    (two_mul_mul_sq_le_of_exp_le le_rfl (by positivity) hr)
  simpa using h1

/-- **A product of fluxes in a digital simulation of `U(1)` lattice gauge theory, from the state in
the light cone.** Let every term that acts on a link of the finite set `Y` belong to `S₀`. Under the
conditions on `ℓ`, `r` and `N` of
`LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_light_cone` and
`(r + 2)² ≥ 2 · 2^{|Y|} (χ|T|)²`, the expectation values of the correlation function
`∏_{e ∈ Y} l_e` in the theory with all fluxes and in the simulation differ by at most
`(ε (k + r)^{|Y|} + 2 |Y| e^{-2(r+1)} (k + r + 1)^{|Y|}) ‖x‖²`. -/
theorem abs_tsum_prod_flux_sub_formula_pow_le_light_cone {Y : Finset E}
    (hYS : ∀ a, ∀ e ∈ Y, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a → a ∈ S₀)
    (hY : 2 * 2 ^ Y.card * (χ * |T|) ^ 2 ≤ ((r : ℝ) + 2) ^ 2) :
    |∑' q, (∏ e ∈ Y, (q.2 e : ℝ)) * ‖U T x q‖ ^ 2 -
        ∑' q, (∏ e ∈ Y, (q.2 e : ℝ)) * ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * ((k + r : ℕ) : ℝ) ^ Y.card + 2 * Y.card * Real.exp (-(2 * (r + 1))) *
        ((k + (r + 1) : ℕ) : ℝ) ^ Y.card) * ‖x‖ ^ 2 :=
  abs_tsum_flux_sub_formula_pow_le_light_cone c Λ s f m plaq β t hplaq hloop hσ0 hσ hχ0 hχE hχV hn
    hlen hqE hqV hc0 hβ ht hd0 hdE hdV grpD grp hW hU hμ hball hγ hl hp hS hN hx hρ hA hε hℓ hr hr'
    hNε hYS (u := fun l ↦ ∏ e ∈ Y, (l e : ℝ))
    (fun l l' h ↦ Finset.prod_congr rfl fun e he ↦ by rw [h e he])
    (Γ := fun l ↦ (l : ℝ) ^ Y.card) (by positivity) (fun l l' h ↦ by dsimp only; gcongr)
    (fun l ↦ by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e he ↦ ?_).trans_eq
        (Finset.prod_const _)
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.2 (Finset.le_sup (f := fun e ↦ (l e).natAbs) he))
    (K' := 2 ^ Y.card) (fun l hl ↦ by
      have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.zero_le _).trans_lt hl
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _) hY

end FluxMatter

end LGT

end
