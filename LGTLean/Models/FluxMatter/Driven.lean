/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaugeAction
import LGTLean.Models.FluxMatter.UntruncatedOrder
import LGTLean.Reduction.Digital.CouplingRamp

/-!
# `U(1)` theory with fermions and time-dependent couplings, without a cutoff

Compact lattice QED with staggered fermions on a finite lattice of any kind, with all integer
fluxes, as in `LGTLean/Models/FluxMatter/UntruncatedOrder.lean`. Every electric energy, mass, loop
and hopping term has a coefficient that depends on the time, with values in `[-1, 1]`:

`H(s) = ∑_e f_e(s) F_e(l_e) + ∑_v f_v(s) m_v n_v + ∑_p f_p(s) (β_p tr W(p) + h.c.)
+ ∑_e f'_e(s) (t_e ψ†_x U_e ψ_y + h.c.)`.

* `LGT.FluxMatter.norm_sub_drivenFormula_untruncated_le` and
  `LGT.FluxMatter.norm_inner_drivenFormula_sub_untruncated_le`: the error of `N` steps for the
  state, and for a local observable without the volume. A Wilson loop or a meson is a local
  observable by `LGT.GaugeSystem.IsUnitary.fluxTerms_mem_centralizer`, a function of the flux of a
  link by `LGT.GaugeSystem.IsUnitary.charge_mem_centralizer`.
* `LGT.FluxMatter.driven_mem_sectorL2`: the Gauss law is exact in every step.
* `LGT.FluxMatter.norm_sub_drivenFormula_ramp_le` and
  `LGT.FluxMatter.norm_inner_drivenFormula_sub_ramp_le`: the number of steps for a linear ramp of
  the coupling from `g₀` to `g₁ ≤ g₀`, from states of bounded flux.

They are the case of the gauge group `U(1)` of the theorems in
`LGTLean/Reduction/Digital/DrivenGauge.lean` and `LGTLean/Reduction/Digital/CouplingRamp.lean`, with
the same restriction on the paths.
-/

open Matrix MeasureTheory ManyBody ProductFormula
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (F : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {σ : ℝ} (hσ0 : 0 ≤ σ)
  (hσ : ∀ e l, |halfSecondDiff (F e) l| ≤ σ)
  {K : Type*} [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
  {f : E ⊕ V → ℝ → ℝ} {βc : P ⊕ E → ℝ → ℝ}

include hplaq hloop hσ0 hσ

/-- **The Gauss law of `U(1)` lattice gauge theory with staggered fermions is exact for
time-dependent couplings**: an initial state in the sector of the static charges `ρ`, for `ρ = 1` a
physical state, stays there under the exact evolution and under every number of steps of every
product formula, for measurable coefficients of any form. -/
theorem driven_mem_sectorL2 {τ₀ : ℝ} (hfm : ∀ i, AEStronglyMeasurable (f i) volume)
    (hf1 : ∀ i s, |f i s| ≤ 1) (hβm : ∀ a, AEStronglyMeasurable (βc a) volume)
    (hβ1 : ∀ a s, |βc a s| ≤ 1) {W : ℕ → K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
    (hW : IsMeanFlow (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E)
      (diagTerms (integerPairing c) 1 (integerPairing_one c) Λ s F m)
      (GaugeSystem.fluxTerms
        (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
      grpD grp f βc τ₀ W)
    {x : ℓ²(Config ℤ V E, ℂ)} {ψ : ℝ → ℓ²(Config ℤ V E, ℂ)} (hψ : IsCoefficientSolution
      (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E)
      (fun i q ↦ chargeEnergy F m i (charge V E i q))
      (GaugeSystem.fluxTerms
        (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
      f βc x ψ)
    {ρ : (V → G) →* ℂˣ} (hx : x ∈ GaugeSystem.sectorL2 (M := StateSpace ℂ ℤ V E)
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (configBasis ℤ V E) ρ)
    (l : List (ℝ × K)) (T : ℝ) (N : ℕ) : ψ T ∈ GaugeSystem.sectorL2 (M := StateSpace ℂ ℤ V E)
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (configBasis ℤ V E) ρ ∧
      UnitaryFlow.drivenFormula W l τ₀ N x ∈ GaugeSystem.sectorL2 (M := StateSpace ℂ ℤ V E)
        (system (integerPairing c) 1 (integerPairing_one c) Λ s) (configBasis ℤ V E) ρ :=
  have hτ : ∀ v, τ (𝕜 := ℂ) v ∈
      ((system (integerPairing c) 1 (integerPairing_one c) Λ s).matter v).invariants :=
    fun v ↦ parity_mem_invariants c (s v)
  (isUnitary _ 1 _ Λ s).driven_mem_sectorL2 (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s F m) (abs_halfSecondDiff_chargeEnergy_le' F m hσ0 hσ) grpD grp
    hfm hf1 hβm hβ1 hW hψ
    (fun g q ↦ by rw [configBasis_apply]; exact gauge_tensorBasis _ _ _ Λ s g q.1 q.2)
    (fun a g ↦ (GaugeSystem.commute_fluxTerms_gauge (M := StateSpace ℂ ℤ V E)
      (S := system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ := τ (𝕜 := ℂ)) hτ plaq β t a
        g).symm) hx l T N

variable [Fintype K] {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {d : ℝ} (hd0 : 0 ≤ d) (hdV : ∀ v, |m v| ≤ d)
  {osc lip T : ℝ} {N : ℕ} (hf : SlowCoefficients f (T / N) osc lip N)
  (hβc : SlowCoefficients βc (T / N) osc lip N) (hT : 0 ≤ T) (hN : 0 < N)
  {W : ℕ → K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hW : IsMeanFlow (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E)
    (diagTerms (integerPairing c) 1 (integerPairing_one c) Λ s F m)
    (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
    grpD grp f βc (T / N) W)
  {x : ℓ²(Config ℤ V E, ℂ)} {ψ : ℝ → ℓ²(Config ℤ V E, ℂ)} (hψ : IsCoefficientSolution
    (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E)
    (fun i q ↦ chargeEnergy F m i (charge V E i q))
    (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
    f βc x ψ)
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
    IsOrder (productFormula A l) (∑ k, A k) p)
include hχ0 hχE hχV hn hlen hd0 hdV

section General

include hf hβc hT hN hW hψ hγ hl hp hS

/-- **The error of a product formula of any order for `U(1)` lattice gauge theory with staggered
fermions and time-dependent couplings, without a cutoff.** The hypotheses on the lattice, the
couplings and the initial state are those of `LGT.FluxMatter.norm_sub_formula_pow_untruncated_le`,
for the largest values of the couplings, and the coefficients change by at most `osc + lip |s - s'|`
within a step. With `𝓔 = ManyBody.drivenTrotterError` and
`A = 2 n (2 χ + 3 (d + 4 p (1 + γ χ T) σ))` the error of `N` steps is at most
`2 e 𝓔(A) (2 ∑_p |β_p| + ∑_e |t_e|) ‖x‖`. -/
theorem norm_sub_drivenFormula_untruncated_le
    (hx : ∀ e, MulNormLE (fun q ↦ |centralDiff (F e) (q.2 e)| ^ p) (d ^ p * ‖x‖) x) :
    ‖ψ T - UnitaryFlow.drivenFormula W l (T / N) N x‖ ≤
      2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
        (2 * n * (2 * χ + 3 * (d + 4 * p * (1 + γ * χ * T) * σ))) *
          (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖) * ‖x‖ := by
  rw [show 2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound Unit β t a by
    rw [GaugeSystem.sum_fluxTermBound]; simp]
  exact (isUnitary _ 1 _ Λ s).norm_sub_drivenFormula_untruncated_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s F m) (abs_halfSecondDiff_chargeEnergy_le' F m hσ0 hσ) grpD grp hσ0
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hf hβc hT hN hW hψ hγ hl hp hS hd0
    fun i ↦ mulNormLE_centralDiff_chargeEnergy F m hd0 hdV i fun e _ ↦ hx e

end General

variable {q : ℕ} (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
  (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
  (hβ : ∀ p, 2 * ‖β p‖ ≤ c₀) (ht : ∀ e, ‖t e‖ ≤ c₀) {S₀ : Finset (P ⊕ E)}
  {O : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet
    (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E) (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
    (fun i q ↦ chargeEnergy F m i (charge V E i q))
    (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a))
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {D : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (GaugeSystem.termGraph plaq Λ.linkPath) a R).card : ℝ) ≤ C * (1 + R) ^ D)

section General

include hf hβc hT hN hW hψ hγ hl hp hS hqE hqV hc0 hβ ht hO hμ hball

/-- **The error in a local observable of `U(1)` lattice gauge theory with staggered fermions and
time-dependent couplings, without a cutoff**, for the lattices, observables and states of
`LGT.FluxMatter.norm_inner_formula_pow_sub_untruncated_le`: the bound of
`LGT.GaugeSystem.IsUnitary.norm_inner_drivenFormula_sub_untruncated_le` holds with `s = n`. It does
not depend on the size of the lattice. -/
theorem norm_inner_drivenFormula_sub_untruncated_le (hosc : 0 ≤ osc) (hlip : 0 ≤ lip) (ℓ : ℕ)
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      MulNormLE (fun q ↦ |centralDiff (F e) (q.2 e)| ^ p) (d ^ p * ‖x‖) x) :
    ‖⟪UnitaryFlow.drivenFormula W l (T / N) N x,
        O (UnitaryFlow.drivenFormula W l (T / N) N x)⟫_ℂ - ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
          (2 * n * (2 * χ + 3 * (d + 4 * p * (1 + γ * χ * T) * σ))) *
          ((n * q + 1) ^ p * coneVolume C μ D
            (2 * (Real.exp μ * (n * χ)) * ((1 + Fintype.card K * γ) * T) / μ)) +
        (1 + γ) * T * (Real.exp (2 * (Real.exp μ * (n * χ)) * ((1 + Fintype.card K * γ) * T) -
          μ * ℓ / 2) * coneVolume C (μ / 2) D 0)) * ‖x‖ ^ 2 :=
  (isUnitary _ 1 _ Λ s).norm_inner_drivenFormula_sub_untruncated_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s F m) (abs_halfSecondDiff_chargeEnergy_le' F m hσ0 hσ) grpD grp hσ0
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hf hβc hT hN hW hψ hγ hl hp hS hd0
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [by simpa [GaugeSystem.fluxTermBound] using hβ p,
          by simpa [GaugeSystem.fluxTermBound] using ht e]) hO hμ hball hosc hlip ℓ
    fun i hi ↦ mulNormLE_centralDiff_chargeEnergy F m hd0 hdV i fun e he ↦ hx e (he ▸ hi)

end General

/-! ### A ramp of the coupling -/

section Ramp

variable {g₀ g₁ : ℝ} (hg1 : 0 < g₁) (hg : g₁ ≤ g₀) (hT0 : 0 < T) {θ : E → ℝ}
  {W : ℕ → K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hWr : IsMeanFlow (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E)
    (diagTerms (integerPairing c) 1 (integerPairing_one c) Λ s
      (fun e l ↦ g₀ ^ 2 / 2 * ((l : ℝ) - θ e) ^ 2) m)
    (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
    grpD grp (electricRamp V E g₀ g₁ T) (magneticRamp P E g₀ g₁ T) (T / N) W)
  {x : ℓ²(Config ℤ V E, ℂ)} {ψ : ℝ → ℓ²(Config ℤ V E, ℂ)} (hψr : IsCoefficientSolution
    (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E)
    (fun i q ↦ chargeEnergy (fun e l ↦ g₀ ^ 2 / 2 * ((l : ℝ) - θ e) ^ 2) m i (charge V E i q))
    (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
    (electricRamp V E g₀ g₁ T) (magneticRamp P E g₀ g₁ T) x ψ)
  {order : List K} (horder : order.Perm Finset.univ.toList)
  (hx : x ∈ cutoffSpace fun q : Config ℤ V E ↦ ∀ e, g₀ ^ 2 * |(q.2 e : ℝ) - θ e| ≤ d) {A : ℝ}
  (hA : 2 * n * (2 * χ + 3 * (d + 4 * (1 + χ * T) * g₀ ^ 2)) = A)

omit [LinearOrder V] [Fintype P] hplaq hloop hσ0 hσ hχ0 hχE hχV hn hlen [DecidableEq E] [Fintype V]
  [Fintype E] in
include hd0 hdV hx in
private theorem mulNormLE_ramp (i : E ⊕ V) :
    MulNormLE (fun q ↦ |centralDiff (chargeEnergy (fun e l ↦ g₀ ^ 2 / 2 * ((l : ℝ) - θ e) ^ 2) m i)
      (charge V E i q)| ^ 2) (d ^ 2 * ‖x‖) x :=
  mulNormLE_centralDiff_chargeEnergy _ m hd0 hdV i fun e _ ↦
    .of_mem_cutoffSpace hx (fun q hq ↦ by
      rw [(centralDiff_electric (g₀ ^ 2) (θ e) (q.2 e)).1, abs_mul,
        abs_of_nonneg (sq_nonneg g₀), abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (hq e) 2) (by positivity)

include hN hg1 hg hT0 hWr hψr horder hx hA

omit hσ0 hσ in
/-- **The number of steps for a ramp of the coupling of `U(1)` lattice gauge theory with staggered
fermions.** Let the coupling move linearly from `g₀` to `g₁ ≤ g₀` in the time `T`, with the electric
energies `(g(s)²/2) (l_e - θ_e)²`, constant masses `|m_v| ≤ d` and hopping amplitudes `t_e`, and
magnetic amplitudes proportional to `1/g(s)²`, equal to `β_p` at the coupling `g₁`
(`LGT.electricRamp_mul`, `LGT.magneticRamp_mul`). Let the terms at every link and vertex have total
norm at most `χ` at the coupling `g₁`, and every loop at most `n ≥ 3` links. The initial state has
`g₀² |l_e - θ_e| ≤ d` on every link, as the strong-coupling state `l = 0` for `θ = 0`. With
`A = 2 n (2 χ + 3 (d + 4 (1 + χ T) g₀²))` let
`N² ε ≥ 2 e (2 ∑_p |β_p| + ∑_e |t_e|) T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁))`. Then `N` steps of the
symmetric formula of order two, over any number of parts in any order, change the final state by at
most `ε ‖x‖`. -/
theorem norm_sub_drivenFormula_ramp_le {ε : ℝ}
    (hε : 2 * Real.exp 1 * (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖) *
      (T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁))) ≤ N ^ 2 * ε) :
    ‖ψ T - UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x‖ ≤ ε * ‖x‖ :=
  (isUnitary _ 1 _ Λ s).norm_sub_drivenFormula_ramp_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s _ m) (σ := g₀ ^ 2 / 2)
    (abs_halfSecondDiff_chargeEnergy_le' _ m (by positivity) fun e l ↦ by
      rw [(centralDiff_electric (g₀ ^ 2) (θ e) l).2, abs_of_nonneg (by positivity)]) (by positivity)
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hg1 hg hT0 hN hWr hψr horder hd0
    (mulNormLE_ramp m hd0 hdV hx) (A := A) (by rw [← hA]; ring) (by
      rw [show ∑ a, GaugeSystem.fluxTermBound Unit β t a = 2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖ by
        rw [GaugeSystem.sum_fluxTermBound]; simp]
      exact hε)

include hqE hqV hc0 hβ ht hμ hball in
omit hσ0 hσ in
/-- **The number of steps for a ramp of the coupling, for a local observable of `U(1)` lattice gauge
theory with staggered fermions**, does not depend on the size of the lattice: for `k` parts,
`ρ = 2 e^μ n χ (1 + k) T` and `V_μ(u) = C D! (2 + u)^D / (1 - e^{-μ})^{D+1}` the condition
`N² ε ≥ 4 e c₀ |S₀| (n q + 1)² V_μ(ρ/μ) T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁))` implies that the
final expectation value of `O` changes by at most `ε ‖O‖ ‖x‖²`. -/
theorem norm_inner_drivenFormula_sub_ramp_le
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet
    (M := StateSpace ℂ ℤ V E) (configBasis ℤ V E) (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
      (fun i q ↦ chargeEnergy (fun e l ↦ g₀ ^ 2 / 2 * ((l : ℝ) - θ e) ^ 2) m i (charge V E i q))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a)) {ε : ℝ}
    (hε : 4 * Real.exp 1 * c₀ * S₀.card * ((n * q + 1) ^ 2 * coneVolume C μ D
        (2 * (Real.exp μ * (n * χ)) * ((1 + Fintype.card K) * T) / μ)) *
      (T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁))) ≤ N ^ 2 * ε) :
    ‖⟪UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x,
        O (UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x)⟫_ℂ -
      ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 :=
  (isUnitary _ 1 _ Λ s).norm_inner_drivenFormula_sub_ramp_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s _ m) (σ := g₀ ^ 2 / 2)
    (abs_halfSecondDiff_chargeEnergy_le' _ m (by positivity) fun e l ↦ by
      rw [(centralDiff_electric (g₀ ^ 2) (θ e) l).2, abs_of_nonneg (by positivity)]) (by positivity)
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hg1 hg hT0 hN hWr hψr horder hd0
    (mulNormLE_ramp m hd0 hdV hx) (A := A) (by rw [← hA]; ring)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [by simpa [GaugeSystem.fluxTermBound] using hβ p,
          by simpa [GaugeSystem.fluxTermBound] using ht e]) hO hμ hball hε

end Ramp

end FluxMatter

end LGT

end
