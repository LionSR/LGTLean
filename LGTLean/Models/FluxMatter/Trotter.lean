/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.TruncatedSimulation
import LGTLean.Reduction.Digital.UntruncatedTrotter

/-!
# Trotter errors of `U(1)` lattice gauge theory with fermions, without a cutoff

Compact lattice QED with staggered fermions on a finite lattice of any kind, with all integer
fluxes, has the Hamiltonian `H = D + B` with

* `D = ∑_e f_e(l_e) + ∑_v m_v n_v`, the electric energies, arbitrary functions of the flux bounded
  from below with half the second differences at most `σ_e`, and the masses, of any sign;
* `B`, the loops with couplings `β_p` and the hopping terms with amplitudes `t_e`, with their
  adjoints.

This file bounds the error of the product formulas over `D` and `B` on every state in the domain of
`D`: `LGT.FluxMatter.norm_lieStep_iterate_sub_le` for the first-order formula and
`LGT.FluxMatter.norm_strangStep_iterate_sub_le` for the symmetric one. For the electric energy
`(g²/2) (l - θ)²` in a background field `θ` the derivative is `f' = g² (l - θ)` and `σ = g²/2`
(`LGT.FluxMatter.centralDiff_electric`). The constants are sums over the links and vertices, with
`χ_e = |t_e| + 2 ∑_{p ∋ e} |β_p|` for a link, the constant that also bounds the leakage of its flux,
and `χ_v = ∑_{e ∋ v} |t_e|` for a vertex.

They are the case of the gauge group `U(1)` of the theorems in
`LGTLean/Reduction/Digital/UntruncatedTrotter.lean`, with the same restriction on the paths.
-/

open Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

/-- **The derivative and the curvature of the electric energy** `(g²/2) (l - θ)²`. -/
theorem centralDiff_electric (g2 θ : ℝ) (l : ℤ) :
    centralDiff (fun l : ℤ ↦ g2 / 2 * ((l : ℝ) - θ) ^ 2) l = g2 * (l - θ) ∧
      halfSecondDiff (fun l : ℤ ↦ g2 / 2 * ((l : ℝ) - θ) ^ 2) l = g2 / 2 := by
  constructor <;> simp only [centralDiff, halfSecondDiff] <;> push_cast <;> ring

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) (f : E → ℤ → ℝ) (m : V → ℝ) [LinearOrder V] [Fintype V] [Fintype E] {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)

omit [DecidableEq E] [LinearOrder V] in
theorem diagEnergy_eq_sum_chargeEnergy (q : Config ℤ V E) :
    diagEnergy f m q = ∑ i, chargeEnergy f m i (charge V E i q) := by
  rw [diagEnergy, Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [chargeEnergy, Sum.elim_inr, occupationCharge]
  split_ifs <;> simp

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
theorem abs_halfSecondDiff_chargeEnergy_le {σ : E → ℝ} (hσ : ∀ e l, |halfSecondDiff (f e) l| ≤ σ e)
    (i : E ⊕ V) (l : ℤ) : |halfSecondDiff (chargeEnergy f m i) l| ≤ Sum.elim σ 0 i := by
  rcases i with e | v
  · exact hσ e l
  · refine le_of_eq (abs_eq_zero.2 ?_)
    simp only [halfSecondDiff, chargeEnergy, Sum.elim_inr]; push_cast; ring

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  (hf : ∀ e, BddBelow (Set.range (f e))) {σ : E → ℝ} (hσ : ∀ e l, |halfSecondDiff (f e) l| ≤ σ e)
  {U W : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))
  (hW : IsGeneratedBy (configBasis ℤ V E) W (∑ a, GaugeSystem.fluxTerms
    (system (integerPairing c) 1 (integerPairing_one c) Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t a))

include hplaq hloop hf hσ hU hW

/-- **The first-order Trotter error of `U(1)` lattice gauge theory with staggered fermions, without
a cutoff.** Let `D = ∑_e f_e(l_e) + ∑_v m_v n_v` with electric energies bounded from below whose
half second differences are at most `σ_e`, let `W` be the unitary group of the loop and hopping
terms, `χ_e = |t_e| + 2 ∑_{p ∋ e} |β_p|` and `χ_v = ∑_{e ∋ v} |t_e|`. For every state `x` in the
domain of `D` the error of `N` steps `e^{-iTD/N} W(T/N)` is at most
`(1/2) (∑_e χ_e (‖f_e'(l_e) x‖ + σ_e (1 + 2 χ_e |T|) ‖x‖) + ∑_v χ_v |m_v| ‖x‖) T² / N`, with `f_e'`
the central difference. -/
theorem norm_lieStep_iterate_sub_le (x : (diagonalFlow (diagEnergy f m)).generatorGraph) (T : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (diagEnergy f m) (T / N) (W (T / N) y))^[N] x.val.1 - U T x.val.1‖ ≤
      (∑ e, (‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖) *
          (‖graphMul (configBasis ℤ V E) _ (fun q ↦ centralDiff (f e) (q.2 e)) x‖ +
            σ e * (1 + 2 * (‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖) * |T|) *
              ‖x.val.1‖) +
        ∑ v, (∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) * (|m v| * ‖x.val.1‖)) / 2 *
        (|T| ^ 2 / N) := by
  have hω : diagEnergy f m = fun q : Config ℤ V E ↦ ∑ i, chargeEnergy f m i (charge V E i q) :=
    funext (diagEnergy_eq_sum_chargeEnergy f m)
  revert x
  rw [hω]
  intro x
  rw [hermitianFermionicHamiltonian_eq] at hU
  refine ((isUnitary _ 1 _ Λ s).norm_lieStep_iterate_sub_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le f m hσ) hf (B := 1)
    (fun v q ↦ by simp only [occupationCharge]; split_ifs <;> simp)
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).le) hU hW x T hN).trans_eq ?_
  have h1 : ∀ v, ChargeSteps.moment (configBasis ℤ V E) _ (fun i q ↦
      centralDiff (chargeEnergy f m i) (charge V E i q)) (.inr v) x =
        |m v| * ‖x.val.1‖ := fun v ↦ by
    have h2 : ∀ l, centralDiff (chargeEnergy f m (.inr v : E ⊕ V)) l = m v := fun l ↦ by
      simp only [centralDiff, chargeEnergy, Sum.elim_inr]; push_cast; ring
    simp only [ChargeSteps.moment, h2]
    rw [graphMul_const, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  unfold ChargeSteps.lieConstant
  rw [Fintype.sum_sum_type]
  simp only [h1, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, add_zero, Fintype.card_unit,
    Nat.cast_one, one_mul]
  congr 4
  funext e
  rw [add_comm (2 * _) ‖t e‖]
  rfl

/-- **The second-order Trotter error of `U(1)` lattice gauge theory with staggered fermions, without
a cutoff.** In the notation of `LGT.FluxMatter.norm_lieStep_iterate_sub_le`, let a loop have at most
`n ≥ 3` links, `σ_e ≤ σ₀`, and `χ_e, χ_v ≤ χ₀`. For every state `x` in the domain of `D` the error
of `N` steps `e^{-iTD/2N} W(T/N) e^{-iTD/2N}` is at most `K |T|³ / N²`, with `K` the constant of
`ManyBody.ChargeSteps.strangConstant`: a sum over the links and vertices, with the moments
`‖f_e'(l_e) x‖` and `‖f_e'(l_e)² x‖` of the electric field. -/
theorem norm_strangStep_iterate_sub_le {n : ℕ} (hn : 3 ≤ n)
    (hlen : ∀ p, (plaq p).2.links.card ≤ n) {σ₀ : ℝ} (hσ₀ : ∀ e, σ e ≤ σ₀) (hσ0 : 0 ≤ σ₀) {χ₀ : ℝ}
    (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ₀)
    (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
    (x : (diagonalFlow (diagEnergy f m)).generatorGraph) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (diagEnergy f m) (T / N / 2) (W (T / N)
        (diagonalFlow (diagEnergy f m) (T / N / 2) y)))^[N] x.val.1 - U T x.val.1‖ ≤
      ChargeSteps.strangConstant (configBasis ℤ V E) _
        (fun i q ↦ centralDiff (chargeEnergy f m i) (charge V E i q)) (Sum.elim σ 0)
        (Sum.elim (fun e ↦ ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖)
          fun v ↦ ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) n (n * σ₀) (n * χ₀) x T *
        (|T| ^ 3 / N ^ 2) := by
  have hω : diagEnergy f m = fun q : Config ℤ V E ↦ ∑ i, chargeEnergy f m i (charge V E i q) :=
    funext (diagEnergy_eq_sum_chargeEnergy f m)
  revert x
  rw [hω]
  intro x
  rw [hermitianFermionicHamiltonian_eq] at hU
  have hs := GaugeSystem.card_termSites_linkPath_le plaq hn hlen
  refine (isUnitary _ 1 _ Λ s).norm_strangStep_iterate_sub_le (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (diagTerms_configBasis c Λ s f m) (abs_halfSecondDiff_chargeEnergy_le f m hσ) hf (B := 1)
    (fun v q ↦ by simp only [occupationCharge]; split_ifs <;> simp)
    (fun i ↦ (GaugeSystem.sum_fluxTermBound_linkPath plaq β t i).trans_le ?_) hU hW hs
    (fun a ↦ ?_) (by positivity) (by rintro (e | v); exacts [hχE e, hχV v]) hχ0 x T hN
  · rcases i with e | v <;> simp [add_comm]
  · refine (Finset.sum_le_card_nsmul _ _ σ₀ fun i _ ↦ ?_).trans ?_
    · rcases i with e | v; exacts [hσ₀ e, hσ0]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs a)) hσ0

end FluxMatter

end LGT

end
