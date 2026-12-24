/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Trotter
import LGTLean.Reduction.Digital.UntruncatedOrder

/-!
# Product formulas of any order for `U(1)` theory with fermions, without a cutoff

Compact lattice QED with staggered fermions on a finite lattice of any kind, with all integer
fluxes, as in `LGTLean/Models/FluxMatter/Trotter.lean`. The electric energies `f_e(l_e)` are
arbitrary functions of the flux with half the second differences at most `σ`, bounded from below or
not. The terms are grouped into any number of parts, and the formula may have any order `p ≥ 1`.
`LGT.FluxMatter.norm_sub_formula_pow_untruncated_le` bounds the error on every state with moments of
order `p` of the derivatives `f_e'(l_e)`, for the energy `(g²/2)(l - θ)²` those of `g² (l_e - θ)`
(`LGT.FluxMatter.centralDiff_electric`), and `LGT.FluxMatter.norm_sub_suzuki_pow_untruncated_le` is
the case of Suzuki's formulas. A state of flux at most `k` on every link has these moments, by
`ManyBody.MulNormLE.of_mem_cutoffSpace`.

They are the case of the gauge group `U(1)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedOrder.lean`, with the same restriction on the paths.
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (f : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {σ : ℝ} (hσ0 : 0 ≤ σ)
  (hσ : ∀ e l, |halfSecondDiff (f e) l| ≤ σ) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {d : ℝ} (hd0 : 0 ≤ d) (hdV : ∀ v, |m v| ≤ d)
  {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
  {W : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis ℤ V E) (W κ)
    (∑ i with grpD i = κ, diagTerms (integerPairing c) 1 (integerPairing_one c) Λ s f m i +
      ∑ a with grp a = κ, GaugeSystem.fluxTerms
        (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath
          t a))
  {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hd0 hdV in
/-- The moments of the masses are bounded for every state. -/
private theorem mulNormLE_centralDiff_chargeEnergy {p : ℕ} {x : ℓ²(Config ℤ V E, ℂ)}
    (hx : ∀ e, MulNormLE (fun q ↦ |centralDiff (f e) (q.2 e)| ^ p) (d ^ p * ‖x‖) x) (i : E ⊕ V) :
    MulNormLE (fun q ↦ |centralDiff (chargeEnergy f m i) (charge V E i q)| ^ p)
      (d ^ p * ‖x‖) x := by
  rcases i with e | v
  · exact hx e
  · refine .of_mem_cutoffSpace (p := fun _ ↦ True) (fun _ h ↦ absurd trivial h) (fun q _ ↦ ?_)
      (by positivity)
    have h : centralDiff (chargeEnergy f m (.inr v : E ⊕ V)) (charge V E (.inr v) q) = m v := by
      simp only [centralDiff, chargeEnergy, Sum.elim_inr]; push_cast; ring
    rw [h, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdV v) p

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hσ0 hσ in
private theorem abs_halfSecondDiff_chargeEnergy_le' (i : E ⊕ V) (l : ℤ) :
    |halfSecondDiff (chargeEnergy f m i) l| ≤ σ :=
  (abs_halfSecondDiff_chargeEnergy_le f m (σ := fun _ ↦ σ) hσ i l).trans
    (by rcases i with e | v; exacts [le_rfl, hσ0])

include hplaq hloop hσ0 hσ hχ0 hχE hχV hn hlen hd0 hdV hW hU

/-- **The error of a product formula of any order for `U(1)` lattice gauge theory with staggered
fermions, without a cutoff.** Let `𝒮` be a product formula of order `p ≥ 1` over any grouping of the
electric energies, the masses, the loops and the hopping terms, with `∑_{j : k_j = κ} |a_j| ≤ γ` for
every group. Let the terms at every link and at every vertex have total norm at most `χ`, every loop
have at most `n ≥ 3` links, half the second differences of the electric energies be at most `σ`, and
`|m_v| ≤ d`. For a state `x` with `‖|f_e'(l_e)|^p x‖ ≤ d^p ‖x‖` on every link and `N` steps
`‖U(T) x - 𝒮(T/N)^N x‖ ≤ γ^{p+1}/(p+1) |T|^{p+1}/N^p 2 e p!
(2 n (2 χ + 3 (d + 4 p (1 + γ χ |T|) σ)))^p (2 ∑_p |β_p| + ∑_e |t_e|) ‖x‖`. -/
theorem norm_sub_formula_pow_untruncated_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
      IsOrder (productFormula A l) (∑ κ, A κ) p) (T : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℓ²(Config ℤ V E, ℂ)}
    (hx : ∀ e, MulNormLE (fun q ↦ |centralDiff (f e) (q.2 e)| ^ p) (d ^ p * ‖x‖) x) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * n * (2 * χ + 3 * (d + 4 * p * (1 + γ * χ * |T|) * σ))) ^ p *
          (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖)) * ‖x‖ := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [show 2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound Unit β t a by
    rw [GaugeSystem.sum_fluxTermBound]; simp]
  exact (isUnitary _ 1 _ Λ s).norm_sub_formula_pow_untruncated_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le' f m hσ0 hσ) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hW hU hγ hl hp hS T hN hd0 hσ0
    (mulNormLE_centralDiff_chargeEnergy f m hd0 hdV hx)

/-- **The error of Suzuki's formulas for `U(1)` lattice gauge theory with staggered fermions,
without a cutoff**: the bound of `LGT.FluxMatter.norm_sub_formula_pow_untruncated_le` for the
formula of order `2 j + 2` over any number of groups in any order, for which `γ = (7/3)^j`. -/
theorem norm_sub_suzuki_pow_untruncated_le {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (T : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, MulNormLE (fun q ↦
      |centralDiff (f e) (q.2 e)| ^ (2 * j + 2)) (d ^ (2 * j + 2) * ‖x‖) x) :
    ‖U T x - (UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x‖ ≤
      ((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) * (|T| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * n * (2 * χ + 3 * (d +
          8 * (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * σ))) ^ (2 * j + 2) *
            (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖)) * ‖x‖ := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [show 2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound Unit β t a by
    rw [GaugeSystem.sum_fluxTermBound]; simp]
  exact (isUnitary _ 1 _ Λ s).norm_sub_suzuki_pow_untruncated_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le' f m hσ0 hσ) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) grpD grp hW hU horder j T hN hd0 hσ0
    (mulNormLE_centralDiff_chargeEnergy f m hd0 hdV hx)

end FluxMatter

end LGT

end
