/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.TruncatedLocalObservable
import LGTLean.Reduction.Digital.DigitalLocalObservable

/-!
# Local observables in a digital simulation of `SU(2)` lattice gauge theory

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice, with all
spins, is simulated by `N` steps of a product formula of order `p` over any grouping of the terms,
with link variables cut off at the spin `2 j ≤ k + r`. For an observable `O` on a set `X` of links
and vertices and a state of spins `2 j_e ≤ k`, the two expectation values at time `T` differ by at
most `ε ‖O‖` if

* `r ≥ e² χT`, `r ≥ log(16 √s C_R T / ε)`, where `R ≥ 2(1 + e) s χT + log(16 C_X T / ε)`;
* `N ≥ 8 s χ γ T`, `N ≥ (2 C T^{p+1} / ε)^{1/p}`, where
  `C = 2 γ p! (2 s (χ + δ) γ)^p e^{8sχγT} C_X`

(`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_formula_pow_le_of_le`). Here
`2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for every link, `2 ∑_{e ∋ v} |t_e| ≤ χ` for every vertex, a
plaquette has at most `s ≥ 3` links, `|g²|(2(k + r) + 1)/8 ≤ δ`, `|m_v| ≤ δ`, `C_X` is the total
norm of the terms that meet `X` and `C_R` that of the terms at distance less than `R` from `X`. The
numbers of links and vertices of the lattice do not enter.

*Electric energy* (`LGT.SU2Lattice.Untruncated.abs_tsum_electricEnergy_sub_formula_pow_le_of_le`).
For the energy `a j(j+1)` of one link the error is at most
`(ε E(k + r) + 2 e^{-2(r+1)} E(k + r + 1)) ‖x‖²` with the same `R`, `r` and `N`, where
`E(l) = a (l/2)(l/2 + 1)`.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `SU(2)` theory) and 486 (the questions of bounds for local and for unbounded
observables); Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `prop:pf-local-obs` (product
formulas for local observables).
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat InnerProductSpace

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
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {s : ℕ} (hs : 3 ≤ s)
  (hlen : ∀ p, (plaq p).2.links.card ≤ s) {k r : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
  (hδE : |g2| * (2 * (k + r : ℕ) + 1) / 8 ≤ δ) (hδV : ∀ v, |m v| ≤ δ) {K : Type*} [Fintype K]
  [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
  {W : K → UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis V E) (W κ)
    (truncatedPart D hD Λ plaq β g2 m t (k + r) grpD grp κ))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
    ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ), IsOrder (productFormula A l) (∑ κ, A κ) p)
  {X : Finset (E ⊕ V)} {d : P ⊕ E → ℕ}
  (hd : ∀ a a', ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a)
    (GaugeSystem.termSites plaq Λ.linkPath a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → d a = 0)
  {U : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
  {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k)
  {R : ℕ} {T : ℝ} {N : ℕ} (hN : 0 < N) (hN' : 8 * (s * χ) * γ * |T| ≤ N)

include hplaq hloop hχ0 hχE hχV hs hlen hδ0 hδE hδV hW hγ hl hp hS hd hdX hU hx hN hN'

section Bounded

variable {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
    ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hO : ∀ a, Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → IsAwayFrom (configBasis V E)
    (GaugeSystem.fluxTerms (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity)
      plaq β Λ.linkPath t) (charge V E)
    (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
    (fun e q ↦ (q.2 e).1) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a)
include hO

/-- **The total error of a digital simulation of a local observable in `SU(2)` lattice gauge theory,
independent of the size of the lattice.** Let `U` be the unitary group of the Kogut–Susskind
Hamiltonian with all spins, `W_κ` those of the parts of the Hamiltonian truncated at `2 j ≤ k + r`,
and `𝒮` a product formula of order `p ≥ 1` over the parts. Let `O` be a bounded observable on the
set `X` of links and vertices and `d_a` a distance of the terms from `X`. For a state `x` with
`2 j_e ≤ k` on every link, `μ ≥ 1`, every `R` and `N ≥ 8 s χ γ |T|`
`|⟨U(T)x, O U(T)x⟩ - ⟨𝒮(T/N)^N x, O 𝒮(T/N)^N x⟩| ≤ (
  4 (√s ∑_{d_a < R} c_a |T| (χ|T|)^r/(r+1)! + ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|}/μ^R) +
  2 γ p! (2 s (χ + δ) γ)^p |T|^{p+1}/N^p e^{8sχγ|T|} ∑_{a ∩ X ≠ ∅} c_a) ‖O‖ ‖x‖²`,
with `c_a = 4 |β_p|` for a plaquette and `2 |t_e|` for a hopping term. -/
theorem norm_inner_sub_inner_formula_pow_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤
      (4 * (√s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
            (|T| * (χ * |T|) ^ r / (r + 1)!) +
          (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
            GaugeSystem.fluxTermBound (Fin 2) β t a) *
            (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) +
        2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * (|T| ^ (p + 1) / N ^ p) *
          Real.exp (8 * (s * χ) * γ * |T|) *
          ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
            GaugeSystem.fluxTermBound (Fin 2) β t a) * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  exact (isUnitary D hD Λ).norm_inner_sub_inner_formula_pow_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen) hδ0
    (fun i q q' hq _ ↦ abs_chargeEnergy_sub_le g2 m hδE hδV i q q' hq)
    grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' hO hμ

/-- **The cost of a digital simulation of a local observable in `SU(2)` lattice gauge theory,
independent of the size of the lattice.** The error of
`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_formula_pow_le` is at most `ε ‖O‖ ‖x‖²` if

* `R ≥ 2(1 + e) s χ|T| + log(16 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`;
* `r ≥ e² χ|T|` and `r ≥ log(16 √s ∑_{d_a < R} c_a |T| / ε)`;
* `N ≥ 8 s χ γ |T|` and `N ≥ (2 C |T|^{p+1} / ε)^{1/p}` with
  `C = 2 γ p! (2 s (χ + δ) γ)^p e^{8sχγ|T|} ∑_{a ∩ X ≠ ∅} c_a`. -/
theorem norm_inner_sub_inner_formula_pow_le_of_le {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r)
    (hNε : (2 * (2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * Real.exp (8 * (s * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (T / N) ^ N) x,
        O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  exact (isUnitary D hD Λ).norm_inner_sub_inner_formula_pow_le_of_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen) hδ0
    (fun i q q' hq _ ↦ abs_chargeEnergy_sub_le g2 m hδE hδV i q q' hq)
    grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' hO hε hR hr hr' hNε

end Bounded

/-- **A function of the spin of one link in a digital simulation of `SU(2)` lattice gauge theory**,
which may be unbounded, independent of the size of the lattice. Let `w` be a real function of the
label `l = 2j ≥ 0` with `|w| ≤ Γ(l)` for an increasing `Γ ≥ 0` that grows by at most the factor
`K' ≤ 4` in one step beyond the cutoff. Under the conditions on `R`, `r` and `N` of
`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_formula_pow_le_of_le` the error of the expectation
value is at most `(ε Γ(k + r) + 2 e^{-2(r+1)} Γ(k + r + 1)) ‖x‖²`. -/
theorem abs_tsum_flux_sub_formula_pow_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {w : ℕ → ℝ}
    {Γ : ℕ → ℝ} (hΓ0 : 0 ≤ Γ 0) (hΓ : Monotone Γ) (hw : ∀ l, |w l| ≤ Γ l) {K' : ℝ}
    (hK4 : K' ≤ 4) (hK : ∀ l, k + r < l → Γ (l + 1) ≤ K' * Γ l) {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r)
    (hNε : (2 * (2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * Real.exp (8 * (s * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    |∑' q, w ((q.2 e₀).1) * ‖U T x q‖ ^ 2 -
        ∑' q, w ((q.2 e₀).1) * ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * Γ (k + r) + 2 * Real.exp (-(2 * (r + 1))) * Γ (k + (r + 1))) * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  have h1 := (isUnitary D hD Λ).abs_tsum_sub_tsum_formula_pow_le_of_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen) hδ0
    (fun i q q' hq _ ↦ abs_chargeEnergy_sub_le g2 m hδE hδV i q q' hq)
    grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' (w := fun q ↦ w (q.2 e₀).1)
    (fun q q' h ↦ congr_arg w (Nat.cast_injective (R := ℤ) (h (.inl e₀) he₀))) (Y := {e₀})
    (fun e he ↦ Finset.mem_singleton.1 he ▸ he₀) hΓ0 hΓ
    (fun q ↦ by simpa using hw (q.2 e₀).1) hε hR hr hr' hNε hK
    (two_mul_mul_sq_le_of_exp_le hK4 (by positivity) hr)
  simpa using h1

/-- **The electric energy of one link in a digital simulation of `SU(2)` lattice gauge theory,
independent of the size of the lattice.** For the energy `a j(j + 1)`, `a ≥ 0`, of a link of `X` of
spin `j`, under the conditions on `R`, `r` and `N` of
`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_formula_pow_le_of_le`, the expectation values in
the theory with all spins and in the simulation differ by at most
`(ε E(k + r) + 2 e^{-2(r+1)} E(k + r + 1)) ‖x‖²`, with `E(l) = a (l/2)(l/2 + 1)`. -/
theorem abs_tsum_electricEnergy_sub_formula_pow_le_of_le {e₀ : E} (he₀ : .inl e₀ ∈ X) {a : ℝ}
    (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (16 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (16 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r)
    (hNε : (2 * (2 * γ * p ! * (2 * (s * χ + s * δ) * γ) ^ p * Real.exp (8 * (s * χ) * γ * |T|) *
      ∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    |∑' q, a * (((q.2 e₀).1 : ℝ) / 2 * (((q.2 e₀).1 : ℝ) / 2 + 1)) * ‖U T x q‖ ^ 2 -
        ∑' q, a * (((q.2 e₀).1 : ℝ) / 2 * (((q.2 e₀).1 : ℝ) / 2 + 1)) *
          ‖(UnitaryFlow.formula W l (T / N) ^ N) x q‖ ^ 2| ≤
      (ε * (a * (((k + r : ℕ) : ℝ) / 2 * (((k + r : ℕ) : ℝ) / 2 + 1))) +
        2 * Real.exp (-(2 * (r + 1))) *
          (a * (((k + (r + 1) : ℕ) : ℝ) / 2 * (((k + (r + 1) : ℕ) : ℝ) / 2 + 1)))) * ‖x‖ ^ 2 :=
  abs_tsum_flux_sub_formula_pow_le_of_le D hD Λ plaq β g2 m t hplaq hloop hχ0 hχE hχV hs hlen hδ0
    hδE hδV grpD grp hW hγ hl hp hS hd hdX hU hx hN hN' he₀
    (w := fun l ↦ a * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1)))
    (Γ := fun l ↦ a * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1))) (by simp)
    (fun l l' h ↦ by dsimp only; gcongr)
    (fun l ↦ by rw [abs_of_nonneg (by positivity)])
    (K' := 4) le_rfl (fun l hl ↦ by
      have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.zero_le _).trans_lt hl
      have h2 : ((l + 1 : ℕ) : ℝ) / 2 * (((l + 1 : ℕ) : ℝ) / 2 + 1) ≤
          4 * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1)) := by push_cast; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 ha]) hε hR hr hr' hNε

end Untruncated

end SU2Lattice

end LGT

end
