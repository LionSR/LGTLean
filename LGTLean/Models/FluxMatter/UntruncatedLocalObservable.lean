/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Trotter
import LGTLean.Reduction.Digital.UntruncatedLocalObservable

/-!
# Trotter errors of local observables of `U(1)` theory with fermions, without a cutoff

Compact lattice QED with staggered fermions on a finite lattice of any kind, with all integer
fluxes, as in `LGTLean/Models/FluxMatter/Trotter.lean`. For a bounded observable, the error of the
expectation value after `N` steps contains the moments of the electric field on the links in the
light cone of the observable only: `LGT.FluxMatter.norm_inner_lieStep_iterate_sub_le` for the
first-order formula and `LGT.FluxMatter.norm_inner_strangStep_iterate_sub_le` for the symmetric one.
The electric energies are arbitrary functions of the fluxes, bounded from below and with bounded
second differences.

They are the case of the gauge group `U(1)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedLocalObservable.lean`, with the same restriction on the paths.
-/

open Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (f : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  (hf : ∀ e, BddBelow (Set.range (f e))) {σ : E → ℝ} (hσ : ∀ e l, |halfSecondDiff (f e) l| ≤ σ e)
  {U W : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))
  (hW : IsGeneratedBy (configBasis ℤ V E) W (∑ a, GaugeSystem.fluxTerms
    (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t a))
  {S₀ : Finset (P ⊕ E)} {O : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet (configBasis ℤ V E) (GaugeSystem.fluxTerms
      (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t)
        (fun i q ↦ chargeEnergy f m i (charge V E i q))
        (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a) a))
  {n : ℕ} (hn : 3 ≤ n) (hlen : ∀ p, (plaq p).2.links.card ≤ n) {χ₀ : ℝ}
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ₀)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
  {μ : ℝ} (hμ : 0 ≤ μ)

include hplaq hloop hf hσ hU hW hO hn hlen hχE hχV hχ0 hμ

/-- **The first-order Trotter error of a local observable of `U(1)` theory with fermions, without a
cutoff.** Let the bounded observable `O` commute with the loops and hopping terms outside `S₀` and
with the energies that they change. For every state `x` in the domain of the electric energy the
expectation values of `O` after `N` steps and after the exact evolution differ by at most
`2 ‖O‖ ‖x‖ ∑_i λ_i m_i T² / N`: the sum over the links and vertices, with weights `λ_i` that
decrease exponentially outside the light cone of `S₀`, of the first moments
`ManyBody.ChargeSteps.lieMoment` of the electric field. -/
theorem norm_inner_lieStep_iterate_sub_le
    (x : (diagonalFlow (diagEnergy f m)).generatorGraph) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (diagEnergy f m) (T / N) (W (T / N) y))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (diagEnergy f m) (T / N) (W (T / N) y))^[N] x.val.1)⟫_ℂ -
      ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight (GaugeSystem.fluxTermBound Unit β t)
          (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
          (distWeight (GaugeSystem.termGraph plaq Λ.linkPath) μ S₀)
          (2 * (Real.exp μ * (n * χ₀)) * |T|) i *
        ChargeSteps.lieMoment (configBasis ℤ V E) _
          (fun i q ↦ centralDiff (chargeEnergy f m i) (charge V E i q)) (Sum.elim σ 0)
          (Sum.elim (fun e ↦ ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖)
            fun v ↦ ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) x T i) * (|T| ^ 2 / N) := by
  have hω : diagEnergy f m = fun q : Config ℤ V E ↦ ∑ i, chargeEnergy f m i (charge V E i q) :=
    funext (diagEnergy_eq_sum_chargeEnergy f m)
  revert x
  rw [hω]
  intro x
  rw [hermitianFermionicHamiltonian_eq] at hU
  have hs := GaugeSystem.card_termSites_linkPath_le plaq hn hlen
  refine (isUnitary _ 1 _ Λ s).norm_inner_lieStep_iterate_sub_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le f m hσ) hf (B := 1)
    (fun v q ↦ by simp only [occupationCharge]; split_ifs <;> simp)
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).trans_le ?_) hU hW hs
    (by rintro (e | v); exacts [hχE e, hχV v]) hχ0 hO hμ x T hN
  · rcases i with e | v <;> simp [add_comm]

/-- **The second-order Trotter error of a local observable of `U(1)` theory with fermions, without a
cutoff.** In the notation of `LGT.FluxMatter.norm_inner_lieStep_iterate_sub_le`, the expectation
values for the symmetric formula differ by at most `2 ‖O‖ ‖x‖ ∑_i λ_i m_i |T|³ / N²`, with the
moments `ManyBody.ChargeSteps.strangMoment` of order at most two of the electric field. -/
theorem norm_inner_strangStep_iterate_sub_le {σ₀ : ℝ} (hσ₀ : ∀ e, σ e ≤ σ₀) (hσ0 : 0 ≤ σ₀)
    (x : (diagonalFlow (diagEnergy f m)).generatorGraph) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (diagEnergy f m) (T / N / 2) (W (T / N)
          (diagonalFlow (diagEnergy f m) (T / N / 2) y)))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (diagEnergy f m) (T / N / 2) (W (T / N)
          (diagonalFlow (diagEnergy f m) (T / N / 2) y)))^[N] x.val.1)⟫_ℂ -
      ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight (GaugeSystem.fluxTermBound Unit β t)
          (fun i ↦ Finset.univ.filter fun a ↦ i ∈ GaugeSystem.termSites plaq Λ.linkPath a)
          (distWeight (GaugeSystem.termGraph plaq Λ.linkPath) μ S₀)
          (2 * (Real.exp μ * (n * χ₀)) * (2 * |T|)) i *
        ChargeSteps.strangMoment (configBasis ℤ V E) _
          (fun i q ↦ centralDiff (chargeEnergy f m i) (charge V E i q)) (Sum.elim σ 0)
          (Sum.elim (fun e ↦ ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖)
            fun v ↦ ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖)
          n (n * σ₀) (2 * (Real.exp μ * (n * χ₀))) x T i) * (|T| ^ 3 / N ^ 2) := by
  have hω : diagEnergy f m = fun q : Config ℤ V E ↦ ∑ i, chargeEnergy f m i (charge V E i q) :=
    funext (diagEnergy_eq_sum_chargeEnergy f m)
  revert x
  rw [hω]
  intro x
  rw [hermitianFermionicHamiltonian_eq] at hU
  have hs := GaugeSystem.card_termSites_linkPath_le plaq hn hlen
  refine (isUnitary _ 1 _ Λ s).norm_inner_strangStep_iterate_sub_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le f m hσ) hf (B := 1)
    (fun v q ↦ by simp only [occupationCharge]; split_ifs <;> simp)
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).trans_le ?_) hU hW hs
    (by rintro (e | v); exacts [hχE e, hχV v]) hχ0 hO hμ (fun a ↦ ?_) (by positivity) x T hN
  · rcases i with e | v <;> simp [add_comm]
  · refine (Finset.sum_le_card_nsmul _ _ σ₀ fun i _ ↦ ?_).trans ?_
    · rcases i with e | v; exacts [hσ₀ e, hσ0]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs a)) hσ0

end FluxMatter

end LGT

end
