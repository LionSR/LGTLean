/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.MomentAction

/-!
# The ground state transform on sets of sources

The identity also holds for eigenfunctions h with zeros. In that case the
test vector g is required to vanish where h does.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]
  {src dst : E → J} {a : E → ℝ} {b : J → ℝ}
  {h : (J → ZMod 2) → ℝ} {r : ℝ}

local notation "𝕁" => J → ZMod 2

private theorem symmetrize (p : 𝕁) (f : 𝕁 → ℝ) :
    2 * (∑ u, h u * h (u + p) * f u * (f u - f (u + p))) =
    ∑ u, h u * h (u + p) * (f u - f (u + p)) ^ 2 := by
  rw [two_mul]
  conv_lhs => rhs; rw [← sum_shift p]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [cancel_pair]
  ring

theorem moment_dirichlet (he : momentAction src dst a b h = r • h)
    {g f : 𝕁 → ℝ} (hg : ∀ u, g u = h u * f u) :
    2 * (r * (g ⬝ᵥ g) - g ⬝ᵥ momentAction src dst a b g) =
    ∑ i, a i * ∑ u, h u * h (u + pairCharge (src i) (dst i)) *
      (f u - f (u + pairCharge (src i) (dst i))) ^ 2 := by
  let p := fun i ↦ pairCharge (src i) (dst i)
  have hc (u) : r * (g u * g u) - g u * momentAction src dst a b g u =
      ∑ i, a i * (h u * h (u + p i) * f u * (f u - f (u + p i))) := by
    calc
      _ = momentAction src dst a b h u * h u * (f u) ^ 2 -
          g u * momentAction src dst a b g u := by
        rw [he, Pi.smul_apply, smul_eq_mul, hg]
        ring
      _ = _ := by
        rw [momentAction_apply, momentAction_apply, mul_add, add_mul, add_mul,
          add_sub_add_comm, show (∑ x, b x * (if u x = 0 then 1 else -1)) * h u *
            h u * (f u) ^ 2 - g u * ((∑ x, b x * (if u x = 0 then 1 else -1)) * g u) = 0
            by rw [hg]; ring, add_zero, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [p, hg]
        ring
  rw [dotProduct, dotProduct, mul_sum, ← sum_sub_distrib]
  simp only [hc]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, mul_left_comm, symmetrize]

end LGT.Ising.Boundary
