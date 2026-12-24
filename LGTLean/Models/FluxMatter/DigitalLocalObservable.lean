/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.TruncatedLocalObservable
import LGTLean.Reduction.Digital.DigitalLocalObservable

/-!
# Local observables in a digital simulation of `U(1)` lattice gauge theory

Compact lattice QED with staggered fermions on a finite lattice, with integer flux without bound and
arbitrary electric energies `f_e(l)`, is simulated by `N` steps of a product formula of order `p`
over any grouping of the terms, with links cut off at `|l| ≤ k + r`. For an observable `O` on a set
`X` of links and vertices and a state of flux at most `k`, the two expectation values at time `T`
differ by at most `ε ‖O‖` if

* `r ≥ e² χT`, `r ≥ log(16 √n C_R T / ε)`, where `R ≥ 2(1 + e) n χT + log(16 C_X T / ε)`;
* `N ≥ 8 n χ γ T`, `N ≥ (2 C T^{p+1} / ε)^{1/p}`, where
  `C = 2 γ p! (2 n (χ + δ) γ)^p e^{8nχγT} C_X`

(`LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_of_le`). Here `|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ`
for every link, `∑_{e ∋ v} |t_e| ≤ χ` for every vertex, a plaquette has at most `n ≥ 3` links, the
electric energies change by at most `δ` between neighbouring fluxes within the cutoff, `|m_v| ≤ δ`,
`C_X` is the total norm of the terms that meet `X` and `C_R` that of the terms at distance less than
`R` from `X`. The numbers of links and vertices of the lattice do not enter.

*Electric energy* (`LGT.FluxMatter.abs_tsum_electricEnergy_sub_formula_pow_le_of_le`). For the
energy `a l²` of one link the error is at most `(ε E(k + r) + 2 e^{-2(r+1)} E(k + r + 1)) ‖x‖²` with
the same `R`, `r` and `N`, where `E(l) = a l²`.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `U(1)` theory) and 486 (the questions of bounds for local and for unbounded
observables); Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `prop:pf-local-obs` (product
formulas for local observables).
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat InnerProductSpace

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (f : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {k r : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
  (hδE : ∀ e (l : ℤ), l.natAbs ≤ k + r → (l - 1).natAbs ≤ k + r → |f e l - f e (l - 1)| ≤ δ)
  (hδV : ∀ v, |m v| ≤ δ) {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K)
  (grp : P ⊕ E → K) {W : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis ℤ V E) (W κ)
    (truncatedPart c Λ s f m plaq β t (k + r) grpD grp κ))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
    IsOrder (productFormula A l) (∑ κ, A κ) p)
  {X : Finset (E ⊕ V)} {d : P ⊕ E → ℕ}
  (hd : ∀ a a', ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a)
    (GaugeSystem.termSites plaq Λ.linkPath a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → d a = 0)
  {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))
  {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k)
  {R : ℕ} {T : ℝ} {N : ℕ} (hN : 0 < N) (hN' : 8 * (n * χ) * γ * |T| ≤ N)

include hplaq hloop hχ0 hχE hχV hn hlen hδ0 hδE hδV hW hγ hl hp hS hd hdX hU hx hN hN'

section Bounded

variable {O : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)}
  (hO : ∀ a, Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → IsAwayFrom (configBasis ℤ V E)
    (GaugeSystem.fluxTerms (system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (τ (𝕜 := ℂ)) plaq β Λ.linkPath t) (charge V E)
    (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
    (fun e q ↦ (q.2 e).natAbs) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a)
include hO

/-- **The total error of a digital simulation of a local observable in `U(1)` lattice gauge theory,
independent of the size of the lattice.** Let `U` be the unitary group of the Hamiltonian with all
integer fluxes, `W_κ` those of the parts of the Hamiltonian with links truncated at `|l| ≤ k + r`,
and `𝒮` a product formula of order `p ≥ 1` over the parts. Let `O` be a bounded observable on the
set `X` of links and vertices and `d_a` a distance of the terms from `X`. For a state `x` of flux at
most `k` on every link, `μ ≥ 1`, every `R` and `N ≥ 8 n χ γ |T|`
`|⟨U(T)x, O U(T)x⟩ - ⟨𝒮(T/N)^N x, O 𝒮(T/N)^N x⟩| ≤ (
  4 (√n ∑_{d_a < R} c_a |T| (χ|T|)^r/(r+1)! + ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)nχ|T|}/μ^R) +
  2 γ p! (2 n (χ + δ) γ)^p |T|^{p+1}/N^p e^{8nχγ|T|} ∑_{a ∩ X ≠ ∅} c_a) ‖O‖ ‖x‖²`,
with `c_a = 2 |β_p|` for a plaquette and `|t_e|` for a hopping term. -/
theorem norm_inner_sub_inner_formula_pow_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤
      (4 * (√n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
            (|T| * (χ * |T|) ^ r / (r + 1)!) +
          (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
            GaugeSystem.fluxTermBound Unit β t a) *
            (|T| * (Real.exp (2 * ((1 + μ) * (n * χ)) * |T|) / μ ^ R))) +
        2 * γ * p ! * (2 * (n * χ + n * δ) * γ) ^ p * (|T| ^ (p + 1) / N ^ p) *
          Real.exp (8 * (n * χ) * γ * |T|) *
          ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
            GaugeSystem.fluxTermBound Unit β t a) * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  exact (isUnitary _ 1 _ Λ s).norm_inner_sub_inner_formula_pow_le (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hδ0 (abs_chargeEnergy_sub_le f m hδE hδV)
    grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' hO hμ

/-- **The cost of a digital simulation of a local observable in `U(1)` lattice gauge theory,
independent of the size of the lattice.** The error of
`LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le` is at most `ε ‖O‖ ‖x‖²` if

* `R ≥ 2(1 + e) n χ|T| + log(16 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`;
* `r ≥ e² χ|T|` and `r ≥ log(16 √n ∑_{d_a < R} c_a |T| / ε)`;
* `N ≥ 8 n χ γ |T|` and `N ≥ (2 C |T|^{p+1} / ε)^{1/p}` with
  `C = 2 γ p! (2 n (χ + δ) γ)^p e^{8nχγ|T|} ∑_{a ∩ X ≠ ∅} c_a`. -/
theorem norm_inner_sub_inner_formula_pow_le_of_le {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (n * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
      |T| / ε) ≤ r)
    (hNε : (2 * (2 * γ * p ! * (2 * (n * χ + n * δ) * γ) ^ p * Real.exp (8 * (n * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  exact (isUnitary _ 1 _ Λ s).norm_inner_sub_inner_formula_pow_le_of_le (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hδ0 (abs_chargeEnergy_sub_le f m hδE hδV)
    grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' hO hε hR hr hr' hNε

end Bounded

/-- **A function of the flux of one link in a digital simulation of `U(1)` lattice gauge theory**,
which may be unbounded, independent of the size of the lattice. Let `w` be a real function of the
flux `l` with `|w| ≤ Γ(|l|)` for an increasing `Γ ≥ 0` that grows by at most the factor `K' ≤ 4` in
one step beyond the cutoff. Under the conditions on `R`, `r` and `N` of
`LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_of_le` the error of the expectation value is at
most `(ε Γ(k + r) + 2 e^{-2(r+1)} Γ(k + r + 1)) ‖x‖²`. -/
theorem abs_tsum_flux_sub_formula_pow_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {w : ℤ → ℝ}
    {Γ : ℕ → ℝ} (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ) (hw : ∀ l, |w l| ≤ Γ l.natAbs) {K' : ℝ}
    (hK4 : K' ≤ 4) (hK : ∀ l, k + r < l → Γ (l + 1) ≤ K' * Γ l) {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (n * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
      |T| / ε) ≤ r)
    (hNε : (2 * (2 * γ * p ! * (2 * (n * χ + n * δ) * γ) ^ p * Real.exp (8 * (n * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    |∑' q, w (q.2 e₀) * ‖U T x q‖ ^ 2 -
        ∑' q, w (q.2 e₀) * ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * Γ (k + r) + 2 * Real.exp (-(2 * (r + 1))) * Γ (k + (r + 1))) * ‖x‖ ^ 2 := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  have h1 := (isUnitary _ 1 _ Λ s).abs_tsum_sub_tsum_formula_pow_le_of_le (isFluxHeight _ 1 _ Λ s
    natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s) (isSiteHeight_charge c Λ s)
    plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hδ0 (abs_chargeEnergy_sub_le f m hδE hδV)
    grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' (w := fun q ↦ w (q.2 e₀))
    (fun q q' h ↦ congr_arg w (h (.inl e₀) he₀)) (Y := {e₀})
    (fun e he ↦ Finset.mem_singleton.1 he ▸ he₀) hΓ0 hΓ
    (fun q ↦ by simpa using hw (q.2 e₀)) hε hR hr hr' hNε hK
    (two_mul_mul_sq_le_of_exp_le hK4 (by positivity) hr)
  simpa using h1

/-- **The electric energy of one link in a digital simulation of `U(1)` lattice gauge theory,
independent of the size of the lattice.** For the energy `a l²`, `a ≥ 0`, of a link of `X`, under
the conditions on `R`, `r` and `N` of `LGT.FluxMatter.norm_inner_sub_inner_formula_pow_le_of_le`,
the expectation values in the theory with all fluxes and in the simulation differ by at most
`(ε a (k + r)² + 2 e^{-2(r+1)} a (k + r + 1)²) ‖x‖²`. -/
theorem abs_tsum_electricEnergy_sub_formula_pow_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {a : ℝ}
    (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (n * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √n * (∑ a with d a < R, GaugeSystem.fluxTermBound Unit β t a) *
      |T| / ε) ≤ r)
    (hNε : (2 * (2 * γ * p ! * (2 * (n * χ + n * δ) * γ) ^ p * Real.exp (8 * (n * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound Unit β t a) * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    |∑' q, a * (q.2 e₀ : ℝ) ^ 2 * ‖U T x q‖ ^ 2 -
        ∑' q, a * (q.2 e₀ : ℝ) ^ 2 * ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * (a * (k + r : ℕ) ^ 2) + 2 * Real.exp (-(2 * (r + 1))) * (a * (k + (r + 1) : ℕ) ^ 2)) *
        ‖x‖ ^ 2 :=
  abs_tsum_flux_sub_formula_pow_le_of_le c Λ s f m plaq β t hplaq hloop hχ0 hχE hχV hn hlen hδ0 hδE
    hδV grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' he₀ (w := fun l ↦ a * (l : ℝ) ^ 2)
    (Γ := fun l ↦ a * (l : ℝ) ^ 2) (by simp) (fun l l' h ↦ by dsimp only; gcongr)
    (fun l ↦ by rw [abs_of_nonneg (by positivity), Nat.cast_natAbs, Int.cast_abs, sq_abs])
    (K' := 4) le_rfl (fun l hl ↦ by
      have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.zero_le _).trans_lt hl
      have h2 : ((l + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by push_cast; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 ha]) hε hR hr hr' hNε

end FluxMatter

end LGT

end
