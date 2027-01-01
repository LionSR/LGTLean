/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Trotter
import LGTLean.Reduction.Digital.UntruncatedLocalObservable

/-!
# Trotter errors of local observables of `SU(2)` theory with fermions, without a cutoff

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice of any kind,
with all spins, as in `LGTLean/Models/SU2Lattice/Trotter.lean`. The expectation value of a bounded
observable after `N` steps of the first-order formula
(`LGT.SU2Lattice.Untruncated.norm_inner_lieStep_iterate_sub_le`) or of the symmetric formula
(`LGT.SU2Lattice.Untruncated.norm_inner_strangStep_iterate_sub_le`) has an error that contains the
moments of `(g²/4) (2 j_e + 1)` (`LGT.SU2Lattice.Untruncated.centralDiff_chargeEnergy`) on the links
in the light cone of the observable only.

They are the case of the gauge group `SU(2)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedLocalObservable.lean`, with the same restriction on the paths.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.
-/

open Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) {g2 : ℝ} (hg : 0 ≤ g2) (m : V → ℝ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  {U W : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
  (hW : IsGeneratedBy (configBasis V E) W (∑ a, GaugeSystem.fluxTerms
    (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t a))
  {S₀ : Finset (P ⊕ E)}
  {O : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ] ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet (configBasis V E) (GaugeSystem.fluxTerms
      (RepBasis.system D (normCoupling D hD) Λ) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t)
        (fun i q ↦ chargeEnergy g2 m i (charge V E i q))
        (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a))
  {n : ℕ} (hn : 3 ≤ n) (hlen : ∀ p, (plaq p).2.links.card ≤ n) {χ₀ : ℝ}
  (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ₀)
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
  {μ : ℝ} (hμ : 0 ≤ μ)

include hg hplaq hloop hU hW hO hn hlen hχE hχV hχ0 hμ

/-- **The first-order Trotter error of a local observable of `SU(2)` theory with fermions, without a
cutoff.** Let the bounded observable `O` commute with the loops and hopping terms outside `S₀` and
with the energies that they change. For every state `x` in the domain of the electric energy the
expectation values of `O` after `N` steps and after the exact evolution differ by at most
`2 ‖O‖ ‖x‖ ∑_i λ_i m_i T² / N`: the sum over the links and vertices, with weights `λ_i` that
decrease exponentially outside the light cone of `S₀`, of the first moments
`ManyBody.ChargeSteps.lieMoment` of the electric field. -/
theorem norm_inner_lieStep_iterate_sub_le
    (x : (diagonalFlow (diagEnergy g2 m)).generatorGraph) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (diagEnergy g2 m) (T / N) (W (T / N) y))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (diagEnergy g2 m) (T / N) (W (T / N) y))^[N] x.val.1)⟫_ℂ -
      ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight (GaugeSystem.fluxTermBound (Fin 2) β t)
          (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
          (distWeight (GaugeSystem.termGraph plaq Λ.linkPath) μ S₀)
          (2 * (Real.exp μ * (n * χ₀)) * |T|) i *
        ChargeSteps.lieMoment (configBasis V E) _
          (fun i q ↦ centralDiff (chargeEnergy g2 m i) (charge V E i q))
          (Sum.elim (fun _ ↦ g2 / 8) 0)
          (Sum.elim (fun e ↦ 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖)
            fun v ↦ 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) x T i) * (|T| ^ 2 / N) := by
  have hω : diagEnergy g2 m = fun q : (V → SiteLabel) × (E → LinkLabel) ↦
      ∑ i, chargeEnergy g2 m i (charge V E i q) := funext (diagEnergy_eq_sum_chargeEnergy g2 m)
  revert x
  rw [hω]
  intro x
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  have hs := GaugeSystem.card_termSites_linkPath_le plaq hn hlen
  refine (isUnitary D hD Λ).norm_inner_lieStep_iterate_sub_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le m hg)
    (bddBelow_chargeEnergy m hg) (fun v q ↦ abs_fermionNumber_le (q.1 v))
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).trans_le ?_) hU hW hs
    (by rintro (e | v); exacts [hχE e, hχV v]) hχ0 hO hμ x T hN
  · rcases i with e | v
    · refine le_of_eq ?_
      simp only [Sum.elim_inl, Fintype.card_fin, Nat.cast_ofNat]
      ring
    · simp

/-- **The second-order Trotter error of a local observable of `SU(2)` theory with fermions, without
a cutoff.** In the notation of `LGT.SU2Lattice.Untruncated.norm_inner_lieStep_iterate_sub_le`, the
expectation values for the symmetric formula differ by at most `2 ‖O‖ ‖x‖ ∑_i λ_i m_i |T|³ / N²`,
with the moments `ManyBody.ChargeSteps.strangMoment` of order at most two of the electric field. -/
theorem norm_inner_strangStep_iterate_sub_le
    (x : (diagonalFlow (diagEnergy g2 m)).generatorGraph) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (diagEnergy g2 m) (T / N / 2) (W (T / N)
          (diagonalFlow (diagEnergy g2 m) (T / N / 2) y)))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (diagEnergy g2 m) (T / N / 2) (W (T / N)
          (diagonalFlow (diagEnergy g2 m) (T / N / 2) y)))^[N] x.val.1)⟫_ℂ -
      ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight (GaugeSystem.fluxTermBound (Fin 2) β t)
          (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
          (distWeight (GaugeSystem.termGraph plaq Λ.linkPath) μ S₀)
          (2 * (Real.exp μ * (n * χ₀)) * (2 * |T|)) i *
        ChargeSteps.strangMoment (configBasis V E) _
          (fun i q ↦ centralDiff (chargeEnergy g2 m i) (charge V E i q))
          (Sum.elim (fun _ ↦ g2 / 8) 0)
          (Sum.elim (fun e ↦ 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖)
            fun v ↦ 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖)
          n (n * (g2 / 8)) (2 * (Real.exp μ * (n * χ₀))) x T i) * (|T| ^ 3 / N ^ 2) := by
  have hω : diagEnergy g2 m = fun q : (V → SiteLabel) × (E → LinkLabel) ↦
      ∑ i, chargeEnergy g2 m i (charge V E i q) := funext (diagEnergy_eq_sum_chargeEnergy g2 m)
  revert x
  rw [hω]
  intro x
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  have hs := GaugeSystem.card_termSites_linkPath_le plaq hn hlen
  refine (isUnitary D hD Λ).norm_inner_strangStep_iterate_sub_le (isFluxHeight_charge D hD Λ)
    (isSiteHeight_charge D hD Λ) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis D hD Λ g2 m) (abs_halfSecondDiff_chargeEnergy_le m hg)
    (bddBelow_chargeEnergy m hg) (fun v q ↦ abs_fermionNumber_le (q.1 v))
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).trans_le ?_) hU hW hs
    (by rintro (e | v); exacts [hχE e, hχV v]) hχ0 hO hμ (fun a ↦ ?_) (by positivity) x T hN
  · rcases i with e | v
    · refine le_of_eq ?_
      simp only [Sum.elim_inl, Fintype.card_fin, Nat.cast_ofNat]
      ring
    · simp
  · refine (Finset.sum_le_card_nsmul _ _ (g2 / 8) fun i _ ↦ ?_).trans ?_
    · rcases i with e | v
      exacts [le_rfl, show 0 ≤ g2 / 8 by positivity]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs a)) (by positivity)

end Untruncated

end SU2Lattice

end LGT

end
