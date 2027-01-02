/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreeTail

/-!
# An open product of the Ising transfer matrices

There are n + 1 observed times and n + 1 steps. The first n vertical
kernels are internal bonds. The last joins the final observed spin
configuration to a prescribed configuration U.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides signEquiv)

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The horizontal bonds of a time slice. -/
def sliceFactor (τ : ℝ) (U : 𝕌) :=
  ∏ p : 𝕍, ∏ i : Fin 2, (1 + τ * (sgn (U p) * sgn (U (p + Pi.single i 1))))

theorem step_factorization (a b : ℝ) (m : ℕ) (U V : 𝕌) :
    stepMatrix L a b m U V = stepFactor L (a / (m + 1)) *
      (terminalKernel (stepTime b m) (signEquiv ∘ U) V *
        sliceFactor (Real.tanh (a / (m + 1))) U) := by
  have ht (x : ℝ) : ((m + 1 : ℕ) : ℝ)⁻¹ * x = x / (m + 1) := by push_cast; ring
  rw [stepMatrix, signedStep, Matrix.of_apply, exp_isingPotential _ _ _ 0 (fun p _ ↦ U p) 0,
    sliceFactor,
    ← Fintype.prod_prod_type']
  simp only [weight_two, ht]
  have h : sgnR 1 = 1 := by simp [sgnR]
  simp only [prod_mul_distrib, prod_const, card_univ, h, one_mul, stepFactor, stepTime,
    terminalKernel,
    Function.comp_apply, sgn, pairValue, mul_pow]
  ring

theorem slab_weight_prod (w τ : ℝ) (n : ℕ) (u : Fin (n + 1) → 𝕌) :
    weight (bsrc _) (bdst _) (slabCoupling L (n + 1) w τ) (pathSpins n fun p j ↦ u j p) =
      ∏ j : ZMod (n + 1), terminalKernel (openTime w j) (signEquiv ∘ u j) (u (j +
        1 : ZMod (n + 1))) *
        sliceFactor τ (u j) := by
  rw [weight_apply, Fintype.prod_prod_type, ← Equiv.prod_comp (columnEquiv L (n + 1)),
    Fintype.prod_prod_type, prod_comm (s := (univ : Finset (𝕍)))]
  refine prod_congr rfl fun j _ ↦ ?_
  unfold terminalKernel sliceFactor
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [Fintype.prod_option]
  simp only [bond_apply, bsrc, bdst, columnEquiv_add_time, columnEquiv_add_space]
  rfl

theorem open_steps (a b : ℝ) (m n : ℕ) (u : Fin (n + 1) → 𝕌) (U : 𝕌) :
    (∏ i : Fin n, stepMatrix L a b m (u i.castSucc) (u i.succ)) *
      stepMatrix L a b m (u (Fin.last n)) U =
    stepFactor L (a / (m + 1)) ^ (n + 1) *
      (weight (bsrc _) (bdst _)
        (slabCoupling L (n + 1) (stepTime b m) (Real.tanh (a / (m + 1))))
        (pathSpins n fun p j ↦ u j p) *
      terminalKernel (stepTime b m) (signEquiv ∘ u (Fin.last n)) U) := by
  let w := stepTime b m
  let τ := Real.tanh (a / (m + 1))
  let D := stepFactor L (a / (m + 1))
  let F (j : Fin (n + 1)) := terminalKernel (openTime (N := n + 1) w j)
    (signEquiv ∘ u j) (u (j + 1)) * sliceFactor τ (u j)
  have he (i : Fin n) : stepMatrix L a b m (u i.castSucc) (u i.succ) = D * F i.castSucc := by
    have hu : i.castSucc + 1 ≠ 0 := by rw [Fin.coeSucc_eq_succ]; exact Fin.succ_ne_zero _
    unfold F openTime
    change _ = D * (terminalKernel (if i.castSucc + 1 = 0 then 0 else w)
      (signEquiv ∘ u i.castSucc) (u (i.castSucc + 1)) * _)
    rw [ite_eq_right hu, Fin.coeSucc_eq_succ]
    exact step_factorization _ _ _ _ _
  have hl : F (Fin.last n) = sliceFactor τ (u (Fin.last n)) := by
    have hv : openTime (N := n + 1) w (Fin.last n) = 0 :=
      ite_eq_left (Fin.last_add_one n)
    simp [F, hv, terminalKernel]
  rw [slab_weight_prod]
  change _ = D ^ (n + 1) * ((∏ j, F j) * _)
  rw [Fin.prod_univ_castSucc, hl, prod_congr rfl fun i _ ↦ he i, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, step_factorization, pow_succ]
  unfold D τ
  ring

end LGT.Ising.Boundary
