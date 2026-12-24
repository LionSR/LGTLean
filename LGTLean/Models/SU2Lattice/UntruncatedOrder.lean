/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Trotter
import LGTLean.Reduction.Digital.UntruncatedOrder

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

They are the case of the gauge group `SU(2)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedOrder.lean`, with the same restriction on the paths.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat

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
private theorem abs_halfSecondDiff_chargeEnergy_le' (i : E ⊕ V) (l : ℤ) :
    |halfSecondDiff (chargeEnergy g2 m i) l| ≤ |g2| / 8 := by
  rw [halfSecondDiff_chargeEnergy]
  rcases i with e | v
  · exact (abs_div _ _).trans_le (by norm_num)
  · simp only [Sum.elim_inr, Pi.zero_apply, abs_zero]; positivity

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hμ0 hμ hdV in
/-- The moments of the energies from those of `2 j_e + 1`. -/
private theorem mulNormLE_centralDiff_chargeEnergy {p : ℕ}
    {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : ∀ e, MulNormLE (fun q ↦ (((q.2 e).1 : ℝ) + 1) ^ p) (μ ^ p * ‖x‖) x) (i : E ⊕ V) :
    MulNormLE (fun q ↦ |centralDiff (chargeEnergy g2 m i) (charge V E i q)| ^ p)
      (d ^ p * ‖x‖) x := by
  have hd0 : 0 ≤ |g2| / 4 * μ := by positivity
  rcases i with e | v
  · have h1 := (hx e).const_mul (a := (|g2| / 4) ^ p) (by positivity)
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
    (mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV hx)).trans_eq ?_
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
    (mulNormLE_centralDiff_chargeEnergy g2 m hμ0 hμ hdV hx)).trans_eq ?_
  rw [show 8 * ((j : ℝ) + 1) * (1 + (7 / 3) ^ j * χ * |T|) * (|g2| / 8) =
    (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * |g2| by ring]

end Untruncated

end SU2Lattice

end LGT

end
