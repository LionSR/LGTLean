/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Trotter
import LGTLean.Reduction.Digital.UntruncatedLocalOrder

/-!
# Product formulas of any order for `SU(2)` theory with fermions, without a cutoff

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice of any kind,
with all spins, as in `LGTLean/Models/SU2Lattice/Trotter.lean`, the coupling `g²` being any real
number. The terms are grouped into any number of parts, and the formula may have any order `p ≥ 1`.
`LGT.SU2Lattice.Untruncated.norm_sub_formula_pow_untruncated_le` bounds the error on every state
with moments of order `p` of `2 j_e + 1`, and
`LGT.SU2Lattice.Untruncated.norm_sub_suzuki_pow_untruncated_le` is the case of Suzuki's formulas. A
state with `2 j_e ≤ k` on every link has these moments, with the bound `k + 1`, by
`ManyBody.MulNormLE.of_mem_cutoffSpace`.

For a bounded observable the error of the expectation value contains the moments of `2 j_e + 1` in
the light cone of the observable only and does not depend on the size of the lattice:
`LGT.SU2Lattice.Untruncated.norm_inner_formula_pow_sub_untruncated_le` and
`LGT.SU2Lattice.Untruncated.norm_inner_suzuki_pow_sub_untruncated_le`.

They are the case of the gauge group `SU(2)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedOrder.lean` and
`LGTLean/Reduction/Digital/UntruncatedLocalOrder.lean`, with the same restriction on the paths.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.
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
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {μ d : ℝ} (hμ0 : 0 ≤ μ) (hμ : |g2| / 4 * μ ≤ d)
  (hdV : ∀ v, |m v| ≤ d) {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K)
  (grp : P ⊕ E → K) {W : K → UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis V E) (W κ)
    (∑ i with grpD i = κ, diagTerms D hD Λ g2 m i + ∑ a with grp a = κ, GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t a))
  {U : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- Half the second differences of the electric and mass energies are at most `|g²| / 8`. -/
theorem abs_halfSecondDiff_chargeEnergy_le' (i : E ⊕ V) (l : ℤ) :
    |halfSecondDiff (chargeEnergy g2 m i) l| ≤ |g2| / 8 := by
  rw [halfSecondDiff_chargeEnergy]
  rcases i with e | v
  · exact (abs_div _ _).trans_le (by norm_num)
  · simp only [Sum.elim_inr, Pi.zero_apply, abs_zero]; positivity

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hμ0 hμ hdV in
/-- The moments of the energies from those of `2 j_e + 1`. -/
theorem mulNormLE_centralDiff_chargeEnergy {p : ℕ}
    {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} (i : E ⊕ V)
    (hx : ∀ e, i = .inl e → MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ p) (μ ^ p * ‖x‖) x) :
    MulNormLE (fun q ↦ |centralDiff (chargeEnergy g2 m i) (charge V E i q)| ^ p)
      (d ^ p * ‖x‖) x := by
  have hd0 : 0 ≤ |g2| / 4 * μ := by positivity
  rcases i with e | v
  · have h1 := (hx e rfl).const_mul (a := (|g2| / 4) ^ p) (by positivity)
    have h2 : (|g2| / 4) ^ p * (μ ^ p * ‖x‖) ≤ d ^ p * ‖x‖ := by
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hμ p) (norm_nonneg _)
    refine (h1.mono h2).of_abs_le fun q ↦ le_of_eq ?_
    rw [centralDiff_chargeEnergy, Sum.elim_inl]
    simp only [Sum.elim_inl]
    rw [abs_mul, abs_div, mul_pow,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num), Int.cast_natCast,
      abs_of_nonneg (show 0 ≤ ((q.2 e).1 : ℝ) + 1 by positivity)]
  · refine .of_mem_cutoffSpace (p := fun _ ↦ True) (fun _ h ↦ absurd trivial h) (fun q _ ↦ ?_)
      (pow_nonneg (hd0.trans hμ) p)
    rw [centralDiff_chargeEnergy, Sum.elim_inr, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdV v) p

include hplaq hloop hχ0 hχE hχV hn hlen hμ0 hμ hdV hW hU

/-- **The error of a product formula of any order for `SU(2)` lattice gauge theory with fermions,
without a cutoff.** Let `𝒮` be a product formula of order `p ≥ 1` over any grouping of the electric
energies, the masses, the loops and the hopping terms, with `∑_{j : k_j = κ} |a_j| ≤ γ` for every
group. Let the terms at every link and at every vertex have total norm at most `χ`, every loop have
at most `n ≥ 3` links, `|g²| μ/4 ≤ d` and `|m_v| ≤ d`. For a state `x` with
`‖(2 j_e + 1)^p x‖ ≤ μ^p ‖x‖` on every link and `N` steps
`‖U(T) x - 𝒮(T/N)^N x‖ ≤ γ^{p+1}/(p+1) |T|^{p+1}/N^p 2 e p!
(2 n (2 χ + 3 (d + (p/2) (1 + γ χ |T|) |g²|)))^p (4 ∑_p |β_p| + 2 ∑_e |t_e|) ‖x‖`. -/
theorem norm_sub_formula_pow_untruncated_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
      ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ), IsOrder (productFormula A l) (∑ κ, A κ) p)
    (T : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : ∀ e, MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ p) (μ ^ p * ‖x‖) x) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * n * (2 * χ + 3 * (d + p / 2 * (1 + γ * χ * |T|) * |g2|))) ^ p *
          (4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖)) * ‖x‖ := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [show 4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound (Fin 2) β t a by
    rw [GaugeSystem.sum_fluxTermBound, Fintype.card_fin]; push_cast; ring]
  refine ((isUnitary D hD Λ).norm_sub_formula_pow_untruncated_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hW hU hγ hl hp hS T hN
    ((by positivity : 0 ≤ |g2| / 4 * μ).trans hμ) (by positivity)
    fun i ↦ mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV i fun e _ ↦ hx e).trans_eq ?_
  rw [show 4 * (p : ℝ) * (1 + γ * χ * |T|) * (|g2| / 8) = p / 2 * (1 + γ * χ * |T|) * |g2| by ring]

/-- **The error of Suzuki's formulas for `SU(2)` lattice gauge theory with fermions, without a
cutoff**: the bound of `LGT.SU2Lattice.Untruncated.norm_sub_formula_pow_untruncated_le` for the
formula of order `2 j + 2` over any number of groups in any order, for which `γ = (7/3)^j`. -/
theorem norm_sub_suzuki_pow_untruncated_le {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (T : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : ∀ e, MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ (2 * j + 2))
      (μ ^ (2 * j + 2) * ‖x‖) x) :
    ‖U T x - (UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x‖ ≤
      ((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) * (|T| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * n * (2 * χ + 3 * (d +
          (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * |g2|))) ^ (2 * j + 2) *
            (4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖)) * ‖x‖ := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [show 4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound (Fin 2) β t a by
    rw [GaugeSystem.sum_fluxTermBound, Fintype.card_fin]; push_cast; ring]
  refine ((isUnitary D hD Λ).norm_sub_suzuki_pow_untruncated_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hW hU horder j T hN
    ((by positivity : 0 ≤ |g2| / 4 * μ).trans hμ) (by positivity)
    fun i ↦ mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV i fun e _ ↦ hx e).trans_eq ?_
  rw [show 8 * ((j : ℝ) + 1) * (1 + (7 / 3) ^ j * χ * |T|) * (|g2| / 8) =
    (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * |g2| by ring]

/-! ### Local observables -/

variable {q : ℕ} (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
  (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
  (hβ : ∀ p, 4 * ‖β p‖ ≤ c₀) (ht : ∀ e, 2 * ‖t e‖ ≤ c₀) {S₀ : Finset (P ⊕ E)}
  {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ] ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet (configBasis V E) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
        (fun i q ↦ chargeEnergy g2 m i (charge V E i q))
        (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a))
  {ν : ℝ} (hν : 0 < ν) {C : ℝ} {w : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (GaugeSystem.termGraph plaq Λ.linkPath) a R).card : ℝ) ≤ C * (1 + R) ^ w)
include hqE hqV hc0 hβ ht hO hν hball

/-- **The error of a product formula of any order in a local observable of `SU(2)` lattice gauge
theory with fermions, without a cutoff.** In the setting of
`LGT.SU2Lattice.Untruncated.norm_sub_formula_pow_untruncated_le`, with `γ ≥ 1` and `k` groups, let
at most `q - 1` loops contain a given link, at most `q` links end at a given vertex, and let
`4 |β_p| ≤ c₀` and `2 |t_e| ≤ c₀`. Let the bounded observable `O` commute with the terms outside
`S₀` and with the energies that they change, let the balls of radius `r` around the terms of `S₀`
have at most `C (1 + r)^w` elements, and let `‖(2 j_e + 1)^p x‖ ≤ μ^p ‖x‖` for the links `e` of the
terms at distance at most `ℓ` from `S₀`. The bound of
`LGT.GaugeSystem.IsUnitary.norm_inner_formula_pow_sub_untruncated_le` holds with `s = n`, the decay
rate `ν` of the weights and `σ = |g²| / 8`. It does not depend on the size of the lattice. -/
theorem norm_inner_formula_pow_sub_untruncated_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ)
    (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
      ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ), IsOrder (productFormula A l) (∑ κ, A κ) p)
    (T : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} (ℓ : ℕ)
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ p) (μ ^ p * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W l (T / N) ^ N) x, O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ -
      ⟪U T x, O (U T x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * n * (2 * χ + 3 * (d + p / 2 * (1 + γ * χ * |T|) * |g2|))) ^ p *
          ((n * q + 1) ^ p * coneVolume C ν w
            (2 * (Real.exp ν * (n * χ)) * ((1 + Fintype.card K * γ) * |T|) / ν))) +
        (1 + γ) * |T| * (Real.exp (2 * (Real.exp ν * (n * χ)) *
          ((1 + Fintype.card K * γ) * |T|) - ν * ℓ / 2) * coneVolume C (ν / 2) w 0)) *
            ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  refine ((isUnitary D hD Λ).norm_inner_formula_pow_sub_untruncated_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) (by positivity)
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [le_trans (le_of_eq (by
          change 2 * (Fintype.card (Fin 2) : ℝ) * ‖β p‖ = _
          rw [Fintype.card_fin]; push_cast; ring)) (hβ p),
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hO hν hball hγ hl hp hS T
    hN ((by positivity : 0 ≤ |g2| / 4 * μ).trans hμ) ℓ fun i hi ↦
      mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV i fun e he ↦ hx e (he ▸ hi)).trans_eq ?_
  rw [show 4 * (p : ℝ) * (1 + γ * χ * |T|) * (|g2| / 8) = p / 2 * (1 + γ * χ * |T|) * |g2| by ring]

/-- **The error of Suzuki's formulas in a local observable of `SU(2)` lattice gauge theory with
fermions, without a cutoff**: the bound of
`LGT.SU2Lattice.Untruncated.norm_inner_formula_pow_sub_untruncated_le` for the formula of order
`2 j + 2` over any number of groups in any order, for which `γ = (7/3)^j`. -/
theorem norm_inner_suzuki_pow_sub_untruncated_le {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (T : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} (ℓ : ℕ)
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ (2 * j + 2)) (μ ^ (2 * j + 2) * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x,
        O ((UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x)⟫_ℂ -
      ⟪U T x, O (U T x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
        (|T| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * n * (2 * χ + 3 * (d +
          (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * |g2|))) ^ (2 * j + 2) *
          ((n * q + 1) ^ (2 * j + 2) * coneVolume C ν w
            (2 * (Real.exp ν * (n * χ)) * ((1 + Fintype.card K * (7 / 3) ^ j) * |T|) / ν))) +
        (1 + (7 / 3) ^ j) * |T| * (Real.exp (2 * (Real.exp ν * (n * χ)) *
          ((1 + Fintype.card K * (7 / 3) ^ j) * |T|) - ν * ℓ / 2) *
            coneVolume C (ν / 2) w 0)) * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  refine ((isUnitary D hD Λ).norm_inner_suzuki_pow_sub_untruncated_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le' g2 m) (by positivity)
    hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [le_trans (le_of_eq (by
          change 2 * (Fintype.card (Fin 2) : ℝ) * ‖β p‖ = _
          rw [Fintype.card_fin]; push_cast; ring)) (hβ p),
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hO hν hball horder j T
    hN ((by positivity : 0 ≤ |g2| / 4 * μ).trans hμ) ℓ fun i hi ↦
      mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV i fun e he ↦ hx e (he ▸ hi)).trans_eq ?_
  rw [show 8 * ((j : ℝ) + 1) * (1 + (7 / 3) ^ j * χ * |T|) * (|g2| / 8) =
    (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * |g2| by ring]

end Untruncated

end SU2Lattice

end LGT

end
