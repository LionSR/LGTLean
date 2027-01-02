/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreeTail

/-!
# Products of transfer matrices as weights of a slab

Discretize the imaginary-time evolution of the transverse-field Ising model on `(ℤ/L)²` with step
`1/(m+1)`. One step is the matrix `stepMatrix L a b m`, with the bond coupling `a` and the
transverse field `b`. It factorizes as `stepMatrix(U, V) = c · ∏_p (1 + w U_p V_p) · ∏_{⟨p,q⟩} (1 +
τ U_p U_q)`, where `w = exp (−2b/(m+1))` (`stepTime b m`), `τ = tanh (a/(m+1))` and
`c = stepFactor L (a/(m+1))`.

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`.

The product of the matrices along a path `u_0, …, u_n, U` is `c^(n+1)` times the weight of the slab
with the `n + 1` time slices `u_0, …, u_n`, times the weight `∏_p (1 + w u_n(p) U(p))` of the bonds
to the final configuration `U`. The first `n` steps are the temporal bonds inside the slab.

## Main definitions

* `LGT.Ising.Boundary.sliceFactor`: the weight of the spatial bonds of a time slice.

## Main results

* `LGT.Ising.Boundary.step_factorization`: the factorization of one step.
* `LGT.Ising.Boundary.open_steps`: the product along a path.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides signEquiv)

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The weight `∏_{⟨p,q⟩} (1 + τ U_p U_q)` of the spatial bonds of one time slice. -/
def sliceFactor (τ : ℝ) (U : 𝕌) :=
  ∏ p : 𝕍, ∏ i : Fin 2, (1 + τ * (sgn (U p) * sgn (U (p + Pi.single i 1))))

/-- One step of the discretized evolution is the constant `stepFactor` times the weight of the
temporal bonds between `U` and `V` times the weight of the spatial bonds in `U`. -/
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

/-- The weight of the slab with `n + 1` slices is the product over the slices of the weight of their
spatial bonds and of the temporal bonds to the next slice, where the last slice has no such bonds.
-/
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

/-- The product of the step matrices along a path `u_0, …, u_n, U` is `stepFactor^(n+1)` times the
weight of the slab with slices `u_0, …, u_n` times the weight of the temporal bonds between `u_n`
and `U`. -/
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
