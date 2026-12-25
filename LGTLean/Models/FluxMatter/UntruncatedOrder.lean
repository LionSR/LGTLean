/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Trotter
import LGTLean.Reduction.Digital.UntruncatedLocalOrder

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

For a bounded observable the error of the expectation value contains the moments of the electric
field in the light cone of the observable only and does not depend on the size of the lattice:
`LGT.FluxMatter.norm_inner_formula_pow_sub_untruncated_le` and
`LGT.FluxMatter.norm_inner_suzuki_pow_sub_untruncated_le`.

They are the case of the gauge group `U(1)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedOrder.lean` and
`LGTLean/Reduction/Digital/UntruncatedLocalOrder.lean`, with the same restriction on the paths.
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
theorem mulNormLE_centralDiff_chargeEnergy {p : ℕ} {x : ℓ²(Config ℤ V E, ℂ)} (i : E ⊕ V)
    (hx : ∀ e, i = .inl e →
      MulNormLE (fun q ↦ |centralDiff (f e) (q.2 e)| ^ p) (d ^ p * ‖x‖) x) :
    MulNormLE (fun q ↦ |centralDiff (chargeEnergy f m i) (charge V E i q)| ^ p)
      (d ^ p * ‖x‖) x := by
  rcases i with e | v
  · exact hx e rfl
  · refine .of_mem_cutoffSpace (p := fun _ ↦ True) (fun _ h ↦ absurd trivial h) (fun q _ ↦ ?_)
      (by positivity)
    have h : centralDiff (chargeEnergy f m (.inr v : E ⊕ V)) (charge V E (.inr v) q) = m v := by
      simp only [centralDiff, chargeEnergy, Sum.elim_inr]; push_cast; ring
    rw [h, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdV v) p

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
include hσ0 hσ in
/-- Half the second differences of the electric and mass energies, with one bound for all. -/
theorem abs_halfSecondDiff_chargeEnergy_le' (i : E ⊕ V) (l : ℤ) :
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
    fun i ↦ mulNormLE_centralDiff_chargeEnergy f m hd0 hdV i fun e _ ↦ hx e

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
    fun i ↦ mulNormLE_centralDiff_chargeEnergy f m hd0 hdV i fun e _ ↦ hx e

/-! ### Local observables -/

variable {q : ℕ} (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
  (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
  (hβ : ∀ p, 2 * ‖β p‖ ≤ c₀) (ht : ∀ e, ‖t e‖ ≤ c₀) {S₀ : Finset (P ⊕ E)}
  {O : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet (configBasis ℤ V E) (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
        (fun i q ↦ chargeEnergy f m i (charge V E i q))
        (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a))
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {D : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (GaugeSystem.termGraph plaq Λ.linkPath) a R).card : ℝ) ≤ C * (1 + R) ^ D)
include hqE hqV hc0 hβ ht hO hμ hball

/-- **The error of a product formula of any order in a local observable of `U(1)` lattice gauge
theory with staggered fermions, without a cutoff.** In the setting of
`LGT.FluxMatter.norm_sub_formula_pow_untruncated_le`, with `γ ≥ 1` and `k` groups, let at most
`q - 1` loops contain a given link, at most `q` links end at a given vertex, and let
`2 |β_p| ≤ c₀` and `|t_e| ≤ c₀`. Let the bounded observable `O` commute with the terms outside `S₀`
and with the energies that they change, let the balls of radius `r` around the terms of `S₀` have at
most `C (1 + r)^D` elements, and let `‖|f_e'(l_e)|^p x‖ ≤ d^p ‖x‖` for the links `e` of the terms at
distance at most `ℓ` from `S₀`. The bound of
`LGT.GaugeSystem.IsUnitary.norm_inner_formula_pow_sub_untruncated_le` holds with `s = n`. It does
not depend on the size of the lattice. -/
theorem norm_inner_formula_pow_sub_untruncated_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ)
    (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
      IsOrder (productFormula A l) (∑ κ, A κ) p) (T : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℓ²(Config ℤ V E, ℂ)} (ℓ : ℕ)
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      MulNormLE (fun q ↦ |centralDiff (f e) (q.2 e)| ^ p) (d ^ p * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W l (T / N) ^ N) x, O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ -
      ⟪U T x, O (U T x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * n * (2 * χ + 3 * (d + 4 * p * (1 + γ * χ * |T|) * σ))) ^ p *
          ((n * q + 1) ^ p * coneVolume C μ D
            (2 * (Real.exp μ * (n * χ)) * ((1 + Fintype.card K * γ) * |T|) / μ))) +
        (1 + γ) * |T| * (Real.exp (2 * (Real.exp μ * (n * χ)) *
          ((1 + Fintype.card K * γ) * |T|) - μ * ℓ / 2) * coneVolume C (μ / 2) D 0)) *
            ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  exact (isUnitary _ 1 _ Λ s).norm_inner_formula_pow_sub_untruncated_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le' f m hσ0 hσ) hσ0 hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [by simpa [GaugeSystem.fluxTermBound] using hβ p,
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hO hμ hball hγ hl hp hS T
    hN hd0 ℓ fun i hi ↦ mulNormLE_centralDiff_chargeEnergy f m hd0 hdV i fun e he ↦
      hx e (he ▸ hi)

/-- **The error of Suzuki's formulas in a local observable of `U(1)` lattice gauge theory with
staggered fermions, without a cutoff**: the bound of
`LGT.FluxMatter.norm_inner_formula_pow_sub_untruncated_le` for the formula of order `2 j + 2` over
any number of groups in any order, for which `γ = (7/3)^j`. -/
theorem norm_inner_suzuki_pow_sub_untruncated_le {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (T : ℝ) {N : ℕ} (hN : 0 < N)
    {x : ℓ²(Config ℤ V E, ℂ)} (ℓ : ℕ)
    (hx : ∀ e, (∃ a, .inl e ∈ GaugeSystem.termSites plaq Λ.linkPath a ∧ ∃ a₀ ∈ S₀,
        (GaugeSystem.termGraph plaq Λ.linkPath).edist a₀ a ≤ ℓ) →
      MulNormLE (fun q ↦ |centralDiff (f e) (q.2 e)| ^ (2 * j + 2)) (d ^ (2 * j + 2) * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x,
        O ((UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x)⟫_ℂ -
      ⟪U T x, O (U T x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
        (|T| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * n * (2 * χ + 3 * (d +
          8 * (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * σ))) ^ (2 * j + 2) *
          ((n * q + 1) ^ (2 * j + 2) * coneVolume C μ D
            (2 * (Real.exp μ * (n * χ)) * ((1 + Fintype.card K * (7 / 3) ^ j) * |T|) / μ))) +
        (1 + (7 / 3) ^ j) * |T| * (Real.exp (2 * (Real.exp μ * (n * χ)) *
          ((1 + Fintype.card K * (7 / 3) ^ j) * |T|) - μ * ℓ / 2) *
            coneVolume C (μ / 2) D 0)) * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  exact (isUnitary _ 1 _ Λ s).norm_inner_suzuki_pow_sub_untruncated_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le' f m hσ0 hσ) hσ0 hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen)
    (GaugeSystem.card_filter_mem_termSites_linkPath_le plaq hqE hqV) hc0
    (by rintro (p | e)
        exacts [by simpa [GaugeSystem.fluxTermBound] using hβ p,
          by simpa [GaugeSystem.fluxTermBound] using ht e]) grpD grp hW hU hO hμ hball horder j T
    hN hd0 ℓ fun i hi ↦ mulNormLE_centralDiff_chargeEnergy f m hd0 hdV i fun e he ↦
      hx e (he ▸ hi)

end FluxMatter

end LGT

end
