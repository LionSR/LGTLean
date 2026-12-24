/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.TruncatedSimulation
import LGTLean.Reduction.Digital.TruncatedLocalObservable

/-!
# Local observables of `SU(2)` lattice gauge theory with truncated links

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice, with all
spins, is compared with the Hamiltonian whose link variables are cut off at the spin `2 j ≤ k + r`.
For an observable `O` on a set `X` of links and vertices and a state of spins `2 j_e ≤ k`, the two
expectation values at time `T` differ by at most `ε ‖O‖` if

`r ≥ e² χT`, `r ≥ log(8 √s C_R T / ε)`, where `R ≥ 2(1 + e) s χT + log(8 C_X T / ε)`

(`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_cutoff_le_of_le`). Here
`2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for every link, `2 ∑_{e ∋ v} |t_e| ≤ χ` for every vertex, a
plaquette has at most `s ≥ 3` links, `C_X` is the total norm of the terms that meet `X` and `C_R`
that of the terms at distance less than `R` from `X`. The numbers of links and vertices of the
lattice, the electric coupling and the masses do not enter.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `SU(2)` theory) and 486, where a bound on the error of a local observable that respects
locality is an open question.
-/

open Matrix ManyBody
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
  (hlen : ∀ p, (plaq p).2.links.card ≤ s) {k r : ℕ}
  {X : Finset (E ⊕ V)} {d : P ⊕ E → ℕ}
  (hd : ∀ a a', ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a)
    (GaugeSystem.termSites plaq Λ.linkPath a') → d a' ≤ d a + 1)
  (hdX : ∀ a, ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → d a = 0)
  {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
    ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hO : ∀ a, Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X → IsAwayFrom (configBasis V E)
    (GaugeSystem.fluxTerms (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ SU2Fermion.parity)
      plaq β Λ.linkPath t) (charge V E)
    (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
    (fun e q ↦ (q.2 e).1) (GaugeSystem.fluxTermsAt plaq Λ.linkPath) O a)
  {U U' : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
  (hU' : IsGeneratedBy (configBasis V E) U'
    (hermitianTruncatedHamiltonian D hD Λ (k + r) plaq β g2 m t))
  {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k)

include hplaq hloop hχ0 hχE hχV hs hlen hd hdX hO hU hU' hx

/-- **The truncation error of a local observable in `SU(2)` lattice gauge theory, independent of the
size of the lattice.** Let `U` be the unitary group of the Kogut–Susskind Hamiltonian with all spins
and `U'` that of the Hamiltonian truncated at `2 j ≤ k + r`; let `O` be a bounded observable on the
set `X` of links and vertices and `d_a` a distance of the terms from `X`. For a state `x` with
`2 j_e ≤ k` on every link, all `T`, `μ ≥ 1` and `R`
`|⟨U(T)x, O U(T)x⟩ - ⟨U'(T)x, O U'(T)x⟩| ≤ 4 ‖O‖ (√s ∑_{d_a < R} c_a |T| (χ|T|)^r / (r+1)! +
  ∑_{a ∩ X ≠ ∅} c_a |T| e^{2(1+μ)sχ|T|} / μ^R) ‖x‖²`,
with `c_a = 4 |β_p|` for a plaquette and `2 |t_e|` for a hopping term. -/
theorem norm_inner_sub_inner_cutoff_le {μ : ℝ} (hμ : 1 ≤ μ) (R : ℕ) (T : ℝ) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
          (|T| * (χ * |T|) ^ r / (r + 1)!) +
        (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
          GaugeSystem.fluxTermBound (Fin 2) β t a) *
          (|T| * (Real.exp (2 * ((1 + μ) * (s * χ)) * |T|) / μ ^ R))) * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [hermitianTruncatedHamiltonian_eq, ← sum_diagTerms] at hU'
  exact (isUnitary D hD Λ).norm_inner_sub_inner_truncation_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen) (exists_chargeEnergy_le g2 m)
    hd hdX hO hU hU' hμ R hx T

/-- **The cutoff for a local observable in `SU(2)` lattice gauge theory, independent of the size of
the lattice.** The error of `LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_cutoff_le` is at most
`ε ‖O‖ ‖x‖²` if `R ≥ 2(1 + e) s χ|T| + log(8 ∑_{a ∩ X ≠ ∅} c_a |T| / ε)`, `r ≥ e² χ|T|` and
`r ≥ log(8 √s ∑_{d_a < R} c_a |T| / ε)`. -/
theorem norm_inner_sub_inner_cutoff_le_of_le {R : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * (s * χ) * |T| +
      Real.log (8 * (∑ a with ¬Disjoint (GaugeSystem.termSites plaq Λ.linkPath a) X,
        GaugeSystem.fluxTermBound (Fin 2) β t a) * |T| / ε) ≤ R)
    (hr : Real.exp 2 * (χ * |T|) ≤ r)
    (hr' : Real.log (8 * √s * (∑ a with d a < R, GaugeSystem.fluxTermBound (Fin 2) β t a) *
      |T| / ε) ≤ r) :
    ‖⟪U T x, O (U T x)⟫_ℂ - ⟪U' T x, O (U' T x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [hermitianTruncatedHamiltonian_eq, ← sum_diagTerms] at hU'
  exact (isUnitary D hD Λ).norm_inner_sub_inner_truncation_le_of_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by push_cast [Fintype.card_fin]; ring)).trans (hχE e)) hχV)
    (GaugeSystem.card_termSites_linkPath_le plaq hs hlen) (exists_chargeEnergy_le g2 m)
    hd hdX hO hU hU' hx hε hR hr hr'

end Untruncated

end SU2Lattice

end LGT

end
