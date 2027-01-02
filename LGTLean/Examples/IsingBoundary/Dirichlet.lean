/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.MomentAction

/-!
# The ground state transform for functions of sets of spins

On a finite set `J` with edges `i` from `src i` to `dst i`, couplings `a_i` and transverse fields
`b_x`, let `A = momentAction src dst a b` be the operator
`(A h)(u) = ∑_i a_i h(u + p_i) + (∑_x b_x (−1)^{u x}) h(u)` on functions of subsets
`u : J → ZMod 2`, with `p_i = δ_{src i} + δ_{dst i}`. It is minus the transverse-field Ising
Hamiltonian in the basis of spin products, without constants.

If `A h = r h` and `g = h f`, then `2 (r ⟨g, g⟩ − ⟨g, A g⟩) = ∑_i a_i ∑_u h(u) h(u + p_i) (f(u) −
f(u + p_i))²`. Since `g` is assumed to be a product `h f`, it vanishes where `h` does. No sign
condition on `a`, `b` or `h` is needed.

## Main results

* `LGT.Ising.Boundary.moment_dirichlet`: the identity above.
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

/-- **Ground state transform.** If `h` is an eigenvector of `A = momentAction src dst a b` with
eigenvalue `r` and `g = h f` pointwise, then `2 (r ⟨g, g⟩ − ⟨g, A g⟩) = ∑_i a_i ∑_u h(u) h(u + p_i)
(f(u) − f(u + p_i))²`, where `p_i` is the pair of the ends of the edge `i`. -/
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
