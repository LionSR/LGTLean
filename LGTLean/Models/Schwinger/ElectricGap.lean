/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Source
import Mathlib.Analysis.Complex.Basic

/-!
# The gap of the massless Schwinger model without hopping

Without mass and hopping the dimensionless Hamiltonian of the lattice Schwinger model is the
electric energy `Σ_n L_n²`. Whether it has a gap depends on the space of states.

* Without the Gauss law, already for vanishing total charge, the lowest value `0` belongs to more
  than one configuration of the matter: the flux may vanish for every one of them
  (`LGT.Schwinger.exists_two_zeroEnergy`). The gap vanishes.
* On the states that satisfy the Gauss law, with zero boundary field and zero total charge, the
  value `0` belongs to the configuration with the odd sites occupied only, and every other
  configuration has the energy `1` or more (`LGT.Schwinger.sum_flux_sq_eq_zero_iff`,
  `LGT.Schwinger.one_le_sum_flux_sq`). The value `1` is attained
  (`LGT.Schwinger.sum_flux_sq_swap`), so the gap is `1`, for every number of sites.

Source: arXiv:1407.4995, lines 149–156. The text says that the gap vanishes in the massless case for
`x = 0`, which holds in the space without the Gauss law. The gap in the sector of the Gauss law,
which its figure shows and which governs the preparation from a gauge-invariant state, does not
vanish.

## Main definitions

* `LGT.Schwinger.oddOccupation` — the configuration with the odd sites occupied.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open HardCoreBoson FluxMatter

variable {L : ℕ}

/-- The odd sites are occupied and the even ones empty. -/
def oddOccupation (L : ℕ) (n : Fin (L + 1)) : Bool :=
  decide (Odd (n : ℕ))

theorem charge_eq_zero_iff (occ : Fin (L + 1) → Bool) (v : Fin (L + 1)) :
    charge (bccjBackground 0) occ v = 0 ↔ occ v = oddOccupation L v := by
  rcases Nat.even_or_odd (v : ℕ) with h | h
  · have h1 : (v : ℕ) % 2 = 0 := Nat.even_iff.mp h
    cases h2 : occ v <;>
      simp [charge, chargeOf, bccjBackground, oddOccupation, h1, h2, Nat.not_odd_iff_even.mpr h]
  · have h1 : (v : ℕ) % 2 = 1 := Nat.odd_iff.mp h
    cases h2 : occ v <;> simp [charge, chargeOf, bccjBackground, oddOccupation, h1, h2, h]

/-- **The configuration of zero electric energy is unique in the sector of the Gauss law** with zero
boundary field and zero total charge. -/
theorem sum_flux_sq_eq_zero_iff {occ : Fin (L + 1) → Bool}
    (hQ : ∑ v, charge (bccjBackground 0) occ v = 0) :
    ∑ e, flux (bccjBackground 0) occ e ^ 2 = 0 ↔ occ = oddOccupation L := by
  constructor
  · intro h
    have hf : ∀ e, flux (bccjBackground 0) occ e = 0 := fun e ↦
      pow_eq_zero_iff two_ne_zero |>.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h e (mem_univ e))
    have hc : ∀ e : Fin L, charge (bccjBackground 0) occ (Fin.castSucc e) = 0 := fun e ↦ by
      rcases Nat.eq_zero_or_pos (e : ℕ) with h0 | h0
      · rw [← gaussFlux_of_val_eq_zero (charge (bccjBackground 0) occ) e h0]
        exact hf e
      · have h1 : (e : ℕ) = ((⟨(e : ℕ) - 1, by omega⟩ : Fin L) : ℕ) + 1 := by simp; omega
        have h2 := gaussFlux_of_val_eq_succ (charge (bccjBackground 0) occ) e _ h1
        have h3 := hf e
        have h4 := hf ⟨(e : ℕ) - 1, by omega⟩
        rw [flux] at h3 h4
        omega
    funext v
    rw [← charge_eq_zero_iff]
    refine Fin.lastCases ?_ hc v
    rwa [Fin.sum_univ_castSucc, sum_eq_zero fun e _ ↦ hc e, zero_add] at hQ
  · rintro rfl
    refine sum_eq_zero fun e _ ↦ ?_
    rw [flux, gaussFlux, sum_eq_zero fun v _ ↦ (charge_eq_zero_iff _ v).mpr rfl]
    rfl

/-- **Every other configuration of the sector has at least the energy `1`.** -/
theorem one_le_sum_flux_sq {occ : Fin (L + 1) → Bool}
    (hQ : ∑ v, charge (bccjBackground 0) occ v = 0) (h : occ ≠ oddOccupation L) :
    1 ≤ ∑ e, flux (bccjBackground 0) occ e ^ 2 := by
  have h0 : 0 ≤ ∑ e, flux (bccjBackground 0) occ e ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := mt (sum_flux_sq_eq_zero_iff hQ).mp h
  omega

/-- The configuration in which the particle at the site `1` has moved to the site `0`. -/
def swapOccupation (L : ℕ) : Fin (L + 2) → Bool :=
  hopCfg (Fin.castSucc 0) (Fin.succ 0) (oddOccupation (L + 1))

theorem swapOccupation_ne (L : ℕ) : swapOccupation L ≠ oddOccupation (L + 1) := fun h ↦ by
  have h1 := congrFun h (Fin.castSucc 0)
  simp [swapOccupation, hopCfg, oddOccupation] at h1

theorem sum_charge_swapOccupation (L : ℕ) :
    ∑ v, charge (bccjBackground 0) (swapOccupation L) v = 0 := by
  have h := charge_hop (bccjBackground 0) (oddOccupation (L + 1)) (x := Fin.castSucc 0)
    (y := Fin.succ 0) Fin.castSucc_lt_succ.ne (by simp [oddOccupation]) (by simp [oddOccupation])
  rw [swapOccupation, hopCfg, h]
  simp only [Pi.add_apply, Pi.sub_apply, sum_sub_distrib, sum_add_distrib, sum_pi_single', mem_univ,
    ite_true]
  rw [sum_eq_zero fun v _ ↦ (charge_eq_zero_iff _ v).mpr rfl]
  ring

/-- **The energy `1` is attained in the sector of the Gauss law**, by the hop on the first link. -/
theorem sum_flux_sq_swap (L : ℕ) :
    ∑ e, flux (bccjBackground 0) (swapOccupation L) e ^ 2 = 1 := by
  have h := flux_hopForward (bccjBackground 0) (oddOccupation (L + 1)) 0 (by simp [oddOccupation])
    (by simp [oddOccupation])
  have h0 : ∀ e, flux (bccjBackground 0) (oddOccupation (L + 1)) e = 0 := fun e ↦ by
    rw [flux, gaussFlux, sum_eq_zero fun v _ ↦ (charge_eq_zero_iff _ v).mpr rfl]
  rw [swapOccupation, hopCfg, h, sum_eq_single 0 (fun e _ he ↦ by simp [he, h0]) (by simp)]
  simp [h0]

/-- The Hamiltonian without mass and hopping is the electric energy. -/
theorem electricHamiltonian_tensorBasis {G : Type*} [Group G] (c : G →* ℂˣ) (bg : Fin (L + 1) → ℤ)
    (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    integerHamiltonian c bg 0 1 0 (tensorBasis ℂ occ l) =
      ((∑ e, l e ^ 2 : ℤ) : ℂ) • tensorBasis ℂ occ l := by
  rw [integerHamiltonian, hamiltonian, FluxMatter.hamiltonian_eq]
  simp only [zero_smul, map_zero, sum_const_zero, Pi.zero_apply, univ_eq_empty, sum_empty, add_zero,
    LinearMap.sum_apply, fluxOperator_tensorBasis, one_mul]
  rw [← sum_smul]
  push_cast
  rfl

/-- **Without the Gauss law the energy `0` is degenerate**, for every number of sites from two on,
also when the total charge is required to vanish: two different configurations of the matter with
zero flux have the energy `0`. -/
theorem exists_two_zeroEnergy {G : Type*} [Group G] (c : G →* ℂˣ) (L : ℕ) :
    ∃ occ occ' : Fin (L + 2) → Bool, occ ≠ occ' ∧
      ∑ v, charge (bccjBackground 0) occ v = 0 ∧ ∑ v, charge (bccjBackground 0) occ' v = 0 ∧
      integerHamiltonian c (bccjBackground 0) 0 1 0 (tensorBasis ℂ occ 0) = 0 ∧
      integerHamiltonian c (bccjBackground 0) 0 1 0 (tensorBasis ℂ occ' 0) = 0 :=
  ⟨oddOccupation (L + 1), swapOccupation L, (swapOccupation_ne L).symm,
    sum_eq_zero fun v _ ↦ (charge_eq_zero_iff _ v).mpr rfl, sum_charge_swapOccupation L,
    by rw [electricHamiltonian_tensorBasis]; simp, by rw [electricHamiltonian_tensorBasis]; simp⟩

end Schwinger

end LGT

end
