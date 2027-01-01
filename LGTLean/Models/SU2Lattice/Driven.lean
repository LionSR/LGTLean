/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.ChirpedGaussLaw
import LGTLean.Models.SU2Lattice.UntruncatedOrder
import LGTLean.Reduction.Digital.CouplingRamp

/-!
# `SU(2)` theory with fermions and time-dependent couplings, without a cutoff

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice of any kind,
with all spins, as in `LGTLean/Models/SU2Lattice/UntruncatedOrder.lean`. Every electric energy
`(g²/2) j_e (j_e + 1)`, mass, loop and hopping term has a coefficient that depends on the time, with
values in `[-1, 1]`.

* `LGT.SU2Lattice.Untruncated.norm_sub_drivenFormula_untruncated_le` and
  `LGT.SU2Lattice.Untruncated.norm_inner_drivenFormula_sub_untruncated_le`: the error of `N` steps
  for the state, and for a local observable without the volume. A Wilson loop or a meson is a local
  observable by `LGT.GaugeSystem.IsUnitary.fluxTerms_mem_centralizer`.
* `LGT.SU2Lattice.Untruncated.driven_gauge_eq_smul`: the Gauss law is exact in every step.
* `LGT.SU2Lattice.Untruncated.norm_sub_drivenFormula_ramp_le` and
  `LGT.SU2Lattice.Untruncated.norm_inner_drivenFormula_sub_ramp_le`: the number of steps for a
  linear ramp of the coupling from `g₀` to `g₁ ≤ g₀`, from states of bounded spin.

They are the case of the gauge group `SU(2)` of the theorems in
`LGTLean/Reduction/Digital/DrivenGauge.lean` and `LGTLean/Reduction/Digital/CouplingRamp.lean`, with
the same restriction on the paths.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.
-/

open Matrix MeasureTheory ManyBody ProductFormula
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  {K : Type*} [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
  {f : E ⊕ V → ℝ → ℝ} {βc : P ⊕ E → ℝ → ℝ}
omit [Fintype E] [Fintype P] [DecidableEq E] in
/-- The norms of the terms. -/
private theorem fluxTermBound_le {c₀ : ℝ} (hβ : ∀ p, 4 * ‖β p‖ ≤ c₀)
    (ht : ∀ e, 2 * ‖t e‖ ≤ c₀) (a : P ⊕ E) :
    GaugeSystem.fluxTermBound (Fin 2) β t a ≤ c₀ := by
  rcases a with p | e
  · refine le_trans (le_of_eq ?_) (hβ p)
    change 2 * (Fintype.card (Fin 2) : ℝ) * ‖β p‖ = _
    rw [Fintype.card_fin]
    push_cast
    ring
  · simpa [GaugeSystem.fluxTermBound] using ht e

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- The moments of a state of bounded spin. -/
private theorem mulNormLE_ramp {d g₀ : ℝ} (hdV : ∀ v, |m v| ≤ d) {k : ℕ}
    (hk : g₀ ^ 2 / 4 * (k + 1) ≤ d) {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : x ∈ cutoffSpace fun q : (V → SiteLabel) × (E → LinkLabel) ↦ ∀ e, (q.2 e).1 ≤ k)
    (i : E ⊕ V) :
    MulNormLE (fun q ↦ |centralDiff (chargeEnergy (g₀ ^ 2) m i) (charge V E i q)| ^ 2)
      (d ^ 2 * ‖x‖) x :=
  mulNormLE_centralDiff_chargeEnergy (μ := k + 1) (g₀ ^ 2) m (by positivity)
    (by rwa [abs_of_nonneg (sq_nonneg g₀)]) hdV i fun e _ ↦
    .of_mem_cutoffSpace hx (fun q hq ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (hq e)) 2)
      (by positivity)

include hplaq hloop

/-- **The Gauss law of `SU(2)` lattice gauge theory with fermions is exact for time-dependent
couplings**: if the initial state is invariant under all gauge transformations, or multiplied by the
numbers `ρ(g)`, the same holds for the exact state at every time and for the state after every
number of steps of every product formula, for measurable coefficients of any form. -/
theorem driven_gauge_eq_smul (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ) {τ₀ : ℝ}
    (hfm : ∀ i, AEStronglyMeasurable (f i) volume) (hf1 : ∀ i s, |f i s| ≤ 1)
    (hβm : ∀ a, AEStronglyMeasurable (βc a) volume) (hβ1 : ∀ a s, |βc a s| ≤ 1)
    {W : ℕ → K → UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hW : IsMeanFlow (configBasis V E) (diagTerms D hD Λ g2 m) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
      grpD grp f βc τ₀ W) {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    {ψ : ℝ → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} (hψ : IsCoefficientSolution (configBasis V E)
      (fun i q ↦ chargeEnergy g2 m i (charge V E i q)) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
      f βc x ψ) {ρ : (V → G) → ℂ}
    (hx : ∀ g, extendL2 (configBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) x = ρ g • x)
    (l : List (ℝ × K)) (T : ℝ) (N : ℕ) (g : V → G) :
    extendL2 (configBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) (ψ T) = ρ g • ψ T ∧
      extendL2 (configBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
          (UnitaryFlow.drivenFormula W l τ₀ N x) = ρ g • UnitaryFlow.drivenFormula W l τ₀ N x := by
  have hτ : ∀ v, FermionFock.parity ∈
      ((RepBasis.system D (normCoupling D hD) Λ).matter v).invariants :=
    fun _ ↦ FermionFock.parity_mem_invariants D
  refine (isUnitary D hD Λ).driven_gauge_eq_smul (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) grpD grp hfm hf1
    hβm hβ1 hW hψ (isUnitaryGauge D hD Λ hU) (fun i g ↦ ?_)
    (fun a g ↦ (GaugeSystem.commute_fluxTerms_gauge hτ plaq β t a g).symm) hx l T N g
  rcases i with e | v
  · exact commute_of_conjAlgEquiv_apply_eq (GaugeSystem.conj_gauge_linkEmb_of_mem_invariants _ g e
      (RepBasis.electric_mem_invariants (normCoupling D hD) _))
  · exact commute_of_conjAlgEquiv_apply_eq (GaugeSystem.conj_gauge_matterEmb_of_mem_invariants _ g v
      (Subalgebra.smul_mem _ (FermionFock.totalNumber_mem_invariants D) _))

variable [Fintype K] {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {μ d : ℝ} (hμ0 : 0 ≤ μ) (hμ : |g2| / 4 * μ ≤ d)
  (hdV : ∀ v, |m v| ≤ d) {osc lip T : ℝ} {N : ℕ} (hf : SlowCoefficients f (T / N) osc lip N)
  (hβc : SlowCoefficients βc (T / N) osc lip N) (hT : 0 ≤ T) (hN : 0 < N)
  {W : ℕ → K → UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hW : IsMeanFlow (configBasis V E) (diagTerms D hD Λ g2 m) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
    grpD grp f βc (T / N) W)
  {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} {ψ : ℝ → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hψ : IsCoefficientSolution (configBasis V E)
    (fun i q ↦ chargeEnergy g2 m i (charge V E i q)) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
    f βc x ψ)
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
    ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
include hχ0 hχE hχV hn hlen

section General

include hμ0 hμ hdV hf hβc hT hN hW hψ hγ hl hp hS

/-- **The error of a product formula of any order for `SU(2)` lattice gauge theory with fermions and
time-dependent couplings, without a cutoff.** The hypotheses on the lattice, the couplings and the
initial state are those of `LGT.SU2Lattice.Untruncated.norm_sub_formula_pow_untruncated_le`, for the
largest values of the couplings, and the coefficients change by at most `osc + lip |s - s'|` within
a step. With `𝓔 = ManyBody.drivenTrotterError` and
`A = 2 n (2 χ + 3 (d + (p/2) (1 + γ χ T) |g²|))` the error of `N` steps is at most
`2 e 𝓔(A) (4 ∑_p |β_p| + 2 ∑_e |t_e|) ‖x‖`. -/
theorem norm_sub_drivenFormula_untruncated_le
    (hx : ∀ e, MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ p) (μ ^ p * ‖x‖) x) :
    ‖ψ T - UnitaryFlow.drivenFormula W l (T / N) N x‖ ≤
      2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
        (2 * n * (2 * χ + 3 * (d + p / 2 * (1 + γ * χ * T) * |g2|))) *
          (4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖) * ‖x‖ := by
  rw [show 4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound (Fin 2) β t a by
    rw [GaugeSystem.sum_fluxTermBound, Fintype.card_fin]; push_cast; ring]
  refine ((isUnitary D hD Λ).norm_sub_drivenFormula_untruncated_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) grpD grp
    (by positivity) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hf hβc hT hN hW hψ hγ hl hp hS
    ((by positivity : 0 ≤ |g2| / 4 * μ).trans hμ)
    fun i ↦ mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV i fun e _ ↦ hx e).trans_eq ?_
  rw [show 4 * (p : ℝ) * (1 + γ * χ * T) * (|g2| / 8) = p / 2 * (1 + γ * χ * T) * |g2| by ring]

end General

variable {q : ℕ} (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
  (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
  (hβ : ∀ p, 4 * ‖β p‖ ≤ c₀) (ht : ∀ e, 2 * ‖t e‖ ≤ c₀) {S₀ : Finset (P ⊕ E)}
  {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ] ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  {ν : ℝ} (hν : 0 < ν) {C : ℝ} {w : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (GaugeSystem.termGraph plaq Λ.linkPath) a R).card : ℝ) ≤ C * (1 + R) ^ w)
include hμ0 hμ hdV hf hβc hT hN hW hψ hγ hl hp hS hqE hqV hc0 hβ ht hν hball in
/-- **The error in a local observable of `SU(2)` lattice gauge theory with fermions and
time-dependent couplings, without a cutoff**, for the lattices, observables and states of
`LGT.SU2Lattice.Untruncated.norm_inner_formula_pow_sub_untruncated_le`: the bound of
`LGT.GaugeSystem.IsUnitary.norm_inner_drivenFormula_sub_untruncated_le` holds with `s = n`, the
decay rate `ν` of the weights and `σ = |g²| / 8`. It does not depend on the size of the lattice. -/
theorem norm_inner_drivenFormula_sub_untruncated_le
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet (configBasis V E)
      (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
      (fun i q ↦ chargeEnergy g2 m i (charge V E i q))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a))
    (hosc : 0 ≤ osc) (hlip : 0 ≤ lip) (ℓ : ℕ)
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ p) (μ ^ p * ‖x‖) x) :
    ‖⟪UnitaryFlow.drivenFormula W l (T / N) N x,
        O (UnitaryFlow.drivenFormula W l (T / N) N x)⟫_ℂ - ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
          (2 * n * (2 * χ + 3 * (d + 4 * p * (1 + γ * χ * T) * (|g2| / 8)))) *
          ((n * q + 1) ^ p * coneVolume C ν w
            (2 * (Real.exp ν * (n * χ)) * ((1 + Fintype.card K * γ) * T) / ν)) +
        (1 + γ) * T * (Real.exp (2 * (Real.exp ν * (n * χ)) * ((1 + Fintype.card K * γ) * T) -
          ν * ℓ / 2) * coneVolume C (ν / 2) w 0)) * ‖x‖ ^ 2 :=
  (isUnitary D hD Λ).norm_inner_drivenFormula_sub_untruncated_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) grpD grp
    (by positivity) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hf hβc hT hN hW hψ hγ hl hp hS
    ((by positivity : 0 ≤ |g2| / 4 * μ).trans hμ)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (fluxTermBound_le β t hβ ht) hO hν hball hosc hlip ℓ
    fun i hi ↦ mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV i fun e he ↦ hx e (he ▸ hi)

/-! ### A ramp of the coupling -/

section Ramp

variable {g₀ g₁ : ℝ} (hg1 : 0 < g₁) (hg : g₁ ≤ g₀) (hT0 : 0 < T)
  (hWr : IsMeanFlow (configBasis V E) (diagTerms D hD Λ (g₀ ^ 2) m) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
    grpD grp (electricRamp V E g₀ g₁ T) (magneticRamp P E g₀ g₁ T) (T / N) W)
  (hψr : IsCoefficientSolution (configBasis V E)
    (fun i q ↦ chargeEnergy (g₀ ^ 2) m i (charge V E i q)) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
    (electricRamp V E g₀ g₁ T) (magneticRamp P E g₀ g₁ T) x ψ)
  {order : List K} (horder : order.Perm Finset.univ.toList) {k : ℕ}
  (hk : g₀ ^ 2 / 4 * (k + 1) ≤ d)
  (hx : x ∈ cutoffSpace fun q : (V → SiteLabel) × (E → LinkLabel) ↦ ∀ e, (q.2 e).1 ≤ k)
  {A : ℝ} (hA : 2 * n * (2 * χ + 3 * (d + (1 + χ * T) * g₀ ^ 2)) = A)

include hdV hN hg1 hg hT0 hWr hψr horder hk hx hA

/-- **The number of steps for a ramp of the coupling of `SU(2)` lattice gauge theory with
fermions.** Let the coupling move linearly from `g₀` to `g₁ ≤ g₀` in the time `T`, with the electric
energies `(g(s)²/2) j_e (j_e + 1)`, constant masses `|m_v| ≤ d` and hopping amplitudes `t_e`, and
magnetic amplitudes proportional to `1/g(s)²`, equal to `β_p` at the coupling `g₁`
(`LGT.electricRamp_mul`, `LGT.magneticRamp_mul`). Let the terms at every link and vertex have total
norm at most `χ` at the coupling `g₁`, and every loop at most `n ≥ 3` links. The initial state has
`2 j_e ≤ k` on every link, with `g₀² (k + 1) / 4 ≤ d`; the strong-coupling state has `k = 0`. With
`A = 2 n (2 χ + 3 (d + (1 + χ T) g₀²))` let
`N² ε ≥ 2 e (4 ∑_p |β_p| + 2 ∑_e |t_e|) T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁))`. Then `N` steps of
the symmetric formula of order two, over any number of parts in any order, change the final state by
at most `ε ‖x‖`. -/
theorem norm_sub_drivenFormula_ramp_le {ε : ℝ}
    (hε : 2 * Real.exp 1 * (4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖) *
      (T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁))) ≤ N ^ 2 * ε) :
    ‖ψ T - UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x‖ ≤ ε * ‖x‖ :=
  (isUnitary D hD Λ).norm_sub_drivenFormula_ramp_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ (g₀ ^ 2) m) (abs_halfSecondDiff_chargeEnergy_le' (g₀ ^ 2) m)
    (by positivity) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hg1 hg hT0 hN hWr hψr horder
    ((by positivity : 0 ≤ g₀ ^ 2 / 4 * (k + 1)).trans hk) (mulNormLE_ramp m hdV hk hx) (A := A)
    (by rw [← hA, abs_of_nonneg (sq_nonneg g₀)]; ring) (by
      rw [show ∑ a, GaugeSystem.fluxTermBound (Fin 2) β t a =
          4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖ by
        rw [GaugeSystem.sum_fluxTermBound, Fintype.card_fin]; push_cast; ring]
      exact hε)

include hqE hqV hc0 hβ ht hν hball in
/-- **The number of steps for a ramp of the coupling, for a local observable of `SU(2)` lattice
gauge theory with fermions**, does not depend on the size of the lattice: for `κ` parts,
`ρ = 2 e^ν n χ (1 + κ) T` and `V_ν(u) = C w! (2 + u)^w / (1 - e^{-ν})^{w+1}` the condition
`N² ε ≥ 4 e c₀ |S₀| (n q + 1)² V_ν(ρ/ν) T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁))` implies that the
final expectation value of `O` changes by at most `ε ‖O‖ ‖x‖²`. -/
theorem norm_inner_drivenFormula_sub_ramp_le
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet (configBasis V E)
      (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
      (fun i q ↦ chargeEnergy (g₀ ^ 2) m i (charge V E i q))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a)) {ε : ℝ}
    (hε : 4 * Real.exp 1 * c₀ * S₀.card * ((n * q + 1) ^ 2 * coneVolume C ν w
        (2 * (Real.exp ν * (n * χ)) * ((1 + Fintype.card K) * T) / ν)) *
      (T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁))) ≤ N ^ 2 * ε) :
    ‖⟪UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x,
        O (UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x)⟫_ℂ -
      ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 :=
  (isUnitary D hD Λ).norm_inner_drivenFormula_sub_ramp_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ (g₀ ^ 2) m) (abs_halfSecondDiff_chargeEnergy_le' (g₀ ^ 2) m)
    (by positivity) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hg1 hg hT0 hN hWr hψr horder
    ((by positivity : 0 ≤ g₀ ^ 2 / 4 * (k + 1)).trans hk) (mulNormLE_ramp m hdV hk hx) (A := A)
    (by rw [← hA, abs_of_nonneg (sq_nonneg g₀)]; ring)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (fluxTermBound_le β t hβ ht) hO hν hball hε

end Ramp

end Untruncated

end SU2Lattice

end LGT

end
