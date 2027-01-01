/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTraceBounds
import LGTLean.Net.InfluenceInequality

/-!
# Mixing for all domains and all fields, uniform in the time step

The classical approximations of the quantum Ising model on `(ℤ/L)²` with the time step `1/(m + 1)`,
for couplings at which the finite criterion holds; by
`LGT.Z2.exists_topologicalOrder_iff` and `LGT.GroupElement.hasFiniteCriterion_of_lt` these are, for
the `ℤ₂` gauge theory, the couplings with topological order.

There are `C` and `κ > 0` such that for infinitely many time steps, on all large space-time tori,
for **all** couplings `0 ≤ t_e` that are at most those of the model, and **all** positive functions
`φ_v` of the single spins, the influence of the spin at `x` on that at `z` and their truncated
correlation are at most `C e^{-κ (|x - z| + |time|)}`, where the time is measured in units of
`m + 1` steps (`LGT.Ising.exists_mixing`).

This contains every subdomain `V` with every configuration `τ` of fixed spins outside: the links
that leave the domain are taken out, `t_e = 0`, and a fixed neighbour `y` of `v` gives the factor
`1 + t σ_v τ_y > 0` of `φ_v`. If one fixed spin `y` is kept as a vertex, its influence on a spin
of `V` is the change of the mean when `τ_y` is flipped.

*Proof.* The influence and the truncated correlation are at most those without fields
(`LGT.Ising.influence_le`, `LGT.Ising.covariance_le`), by the inequality of J. Ding, J. Song and
R. Sun, arXiv:2107.09243. Those increase with the couplings, and for the full model they decay by
the finite criterion (`LGT.Ising.pair_le_prod`).

**Scope.** The bound is for pairs of spins. The source states strong spatial mixing in total
variation for sets of spins, Corollary `C:mixing`; this is not formalized.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

/-- The mean without fields. -/
theorem fieldMean_one_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (t : E → ℝ) (x z : V) :
    fieldMean src dst t (fun _ _ ↦ 1) (fun σ ↦ sgnR (σ x) * sgnR (σ z)) =
      mean src dst t fun σ ↦ spin {x} σ * spin {z} σ := by
  have h1 : ∀ σ : V → ℤˣ, fieldWeight src dst t (fun _ _ ↦ 1) σ = weight src dst t σ := fun σ ↦ by
    rw [fieldWeight, weight_apply, prod_const_one, mul_one]
    exact prod_congr rfl fun e _ ↦ by rw [bond_apply]; rfl
  rw [fieldMean, mean_eq]
  simp only [h1, spin, prod_singleton]
  rfl

/-- **Mixing for all domains and all fields**, with constants that do not depend on the time
step. -/
theorem exists_mixing {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (κ : ℝ) (M R : ℕ), 0 < κ ∧ ∃ᶠ m : ℕ in atTop, ∀ (l N : ℕ) [NeZero l] [NeZero N],
      M + 1 ≤ l → (R + 1) * (m + 1) ≤ N → ∀ t : Box (sides l N) × Option (Fin 2) → ℝ,
        (∀ e, 0 ≤ t e) → (∀ e, t e ≤ stepPlane a β m e.2) →
        ∀ φ : Box (sides l N) → ℤˣ → ℝ, (∀ v s, 0 < φ v s) → ∀ x z : Box (sides l N),
          (0 ≤ influence (bsrc _) (bdst _) t φ x z ∧
            influence (bsrc _) (bdst _) t φ x z ≤ 4 * Real.exp (-(κ *
              (torusDist (x none) (z none) / (m + 1) +
                ∑ μ : Fin 2, (torusDist (x (some μ)) (z (some μ)) : ℝ))))) ∧
          (0 ≤ fieldMean (bsrc _) (bdst _) t φ (fun σ ↦ sgnR (σ x) * sgnR (σ z)) -
              fieldMean (bsrc _) (bdst _) t φ (fun σ ↦ sgnR (σ x)) *
                fieldMean (bsrc _) (bdst _) t φ (fun σ ↦ sgnR (σ z)) ∧
            fieldMean (bsrc _) (bdst _) t φ (fun σ ↦ sgnR (σ x) * sgnR (σ z)) -
              fieldMean (bsrc _) (bdst _) t φ (fun σ ↦ sgnR (σ x)) *
                fieldMean (bsrc _) (bdst _) t φ (fun σ ↦ sgnR (σ z)) ≤ 2 * Real.exp (-(κ *
              (torusDist (x none) (z none) / (m + 1) +
                ∑ μ : Fin 2, (torusDist (x (some μ)) (z (some μ)) : ℝ))))) := by
  obtain ⟨M, R, hfreq⟩ := h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set κ := Real.log 2 / (3 * (M + R + 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ, M, R, hκ0, hfreq.mono fun m ⟨S, hS, x₀, hx₀, hexit⟩ l N _ _ hM hN
    t ht htt φ hφ x z ↦ ?_⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hb : 0 < -(2 * β) := by linarith
  have hy : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  have hs : ∀ i, 0 ≤ stepPlane a β m i ∧ stepPlane a β m i < 1 := fun i ↦ by
    rw [stepPlane_eq]
    exact spaceTime_mem (stepTime_pos _ m).le (stepTime_lt_one hb m) hy i
  have ht1 : ∀ e, t e < 1 := fun e ↦ (htt e).trans_lt (hs e.2).2
  -- the decay without fields
  have hdecay : ∀ x z : Box (sides l N), fieldMean (bsrc _) (bdst _) t (fun _ _ ↦ 1)
      (fun σ ↦ sgnR (σ x) * sgnR (σ z)) ≤ 2 * Real.exp (-(κ *
        (torusDist (x none) (z none) / (m + 1) +
          ∑ μ : Fin 2, (torusDist (x (some μ)) (z (some μ)) : ℝ)))) := fun x z ↦ by
    rw [fieldMean_one_eq]
    have h1 := mean_mono (src := bsrc (sides l N)) (dst := bdst (sides l N))
      (t' := dirCoupling (sides l N) (stepPlane a β m)) ht htt (fun e ↦ (hs e.2).2)
      ((isPositive_spin {x}).mul (isPositive_spin {z}))
    have h2 := pair_le_prod (M := sides (M + 1) ((R + 1) * (m + 1))) (L := sides l N)
      (fun i ↦ (hs i).1) (fun i ↦ (hs i).2.le)
      (fun i ↦ by rcases i with - | i; exacts [hN, hM]) hS hx₀ hexit x z
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hexp : ∀ (A : ℝ) (B : Fin 2 → ℝ), Real.exp (-(κ * (A + ∑ μ, B μ))) =
        Real.exp (-(κ * A)) * ∏ μ, Real.exp (-(κ * B μ)) := fun A B ↦ by
      rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, ← mul_sum]
      congr 1
      ring
    rw [Fintype.prod_option, hexp]
    have hcard : (Fintype.card (Option (Fin 2)) : ℝ) = 3 := by simp
    refine mul_le_mul ?_ ?_ (prod_nonneg fun μ _ ↦ pow_nonneg (Real.exp_pos _).le _)
      (Real.exp_pos _).le
    · rw [decayRate, ← Real.exp_natCast_mul, hcard]
      refine Real.exp_le_exp.2 ?_
      change (torusDist (x none) (z none) : ℝ) *
        -(Real.log 2 / (3 * (((R + 1) * (m + 1) : ℕ) + 1))) ≤ _
      rw [mul_neg, neg_le_neg_iff, hκ]
      have h3 : (torusDist (x none) (z none) : ℝ) * (Real.log 2 / (3 * ((M + R + 2) * (m + 1)))) ≤
          torusDist (x none) (z none) * (Real.log 2 / (3 * (((R + 1) * (m + 1) : ℕ) + 1))) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hl2.le (by positivity) ?_)
          (Nat.cast_nonneg _)
        push_cast
        have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h5 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith [mul_nonneg h5 h4]
      refine le_trans (le_of_eq ?_) h3
      field_simp
    · refine prod_le_prod₀ (fun μ _ ↦ pow_nonneg (Real.exp_pos _).le _) fun μ _ ↦ ?_
      rw [decayRate, ← Real.exp_natCast_mul, hcard]
      refine Real.exp_le_exp.2 ?_
      change (torusDist (x (some μ)) (z (some μ)) : ℝ) *
        -(Real.log 2 / (3 * ((M + 1 : ℕ) + 1))) ≤ _
      rw [mul_neg, neg_le_neg_iff, hκ, mul_comm]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hl2.le (by positivity) ?_)
        (Nat.cast_nonneg _)
      push_cast
      have h5 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith
  refine ⟨⟨influence_nonneg ht ht1 hφ x z, ?_⟩, (covariance_le _ _ ht ht1 hφ x z).1,
    (covariance_le _ _ ht ht1 hφ x z).2.trans (hdecay x z)⟩
  refine (influence_le _ _ ht ht1 hφ x z).trans ?_
  rw [influence_one _ _ ht ht1]
  have h1 : (fun σ : Box (sides l N) → ℤˣ ↦ sgnR (σ z) * sgnR (σ x)) =
      fun σ ↦ sgnR (σ x) * sgnR (σ z) := funext fun σ ↦ mul_comm _ _
  rw [h1]
  linarith [hdecay x z]

end LGT.Ising

end
