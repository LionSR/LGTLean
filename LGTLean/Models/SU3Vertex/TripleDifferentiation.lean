/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TriplePower

/-!
# Differential rules for the top coefficient

A derivative on the species of the triple contributes a cofactor. A derivative
on the other species differentiates the input polynomial without changing the
power of the triple. In a trace, commute the two derivatives into this order.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

theorem mul_pderiv_pow_mul (m : Mode) (H p : Fock) (k : ℕ) :
    H * pderiv m (H ^ k * p) =
      H ^ k * ((k : ℂ) • (pderiv m H * p) + H * pderiv m p) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz, pderiv_pow, smul_eq_mul, smul_eq_mul, smul_eq_C_mul, map_natCast,
      Nat.add_sub_cancel, pow_succ]
    ring

theorem pderiv_clear {m : Mode} {H p x : Fock} {j t : ℕ} (h : H ^ j * x = H ^ t * p) :
    H ^ (j + 1) * pderiv m x =
      H ^ t * ((((t : ℂ) + -(j : ℂ)) • (pderiv m H * p)) + H * pderiv m p) := by
  have he := congrArg (fun u ↦ H * pderiv m u) h
  rw [mul_pderiv_pow_mul, mul_pderiv_pow_mul, mul_add, mul_smul_comm,
    mul_left_comm (H ^ j) (pderiv m H), h] at he
  rw [pow_succ]
  simp only [smul_eq_C_mul, map_add, map_neg] at he ⊢
  linear_combination he

namespace TriplePower

variable {s : Bool} {j d : ℕ} {x : ℕ → Fock} {a : Fock}

theorem active (hx : TriplePower s j d x a) (I c : Fin 3) :
    TriplePower s (j + 1) (d + 1) (fun t ↦ pderiv (s, I, c) (x t))
      (pderiv (s, I, c) (triple s) * a) := by
  obtain ⟨p, hp, he⟩ := hx
  let m : Mode := (s, I, c)
  have h1 := (hp.map (LinearMap.mulLeft ℂ (pderiv m (triple s)))).affine (-(j : ℂ))
  have h2 := ((hp.map (pderiv m).toLinearMap).map
    (LinearMap.mulLeft ℂ (triple s))).raise (Nat.lt_succ_self _)
  have ht := h1.add h2
  rw [add_zero] at ht
  exact ⟨_, ht, fun t ↦ pderiv_clear (he t)⟩

theorem other (hx : TriplePower s j d x a) (I c : Fin 3) :
    TriplePower s j d (fun t ↦ pderiv (!s, I, c) (x t)) (pderiv (!s, I, c) a) := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨_, hp.map (pderiv (!s, I, c)).toLinearMap, fun t ↦ ?_⟩
  simpa only [Derivation.leibniz, smul_eq_mul, pderiv_pow, pderiv_not_triple,
    mul_zero, add_zero, Derivation.coeFn_coe] using congrArg (pderiv (!s, I, c)) (he t)

end TriplePower

/-- Leading action of a trace on a power of the triple. -/
def cofactorTrace (s : Bool) (I : Fin 3) (p : Fock) : Fock :=
  ∑ c, pderiv (s, I, c) (triple s) * pderiv (!s, I, c) p

theorem trace_species (s : Bool) (I : Fin 3) (p : Fock) :
    trace I p = ∑ c, pderiv (s, I, c) (pderiv (!s, I, c) p) := by
  cases s
  · exact trace_apply _ _
  · rw [trace_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ pderiv_comm _ _ _

theorem TriplePower.trace {s : Bool} {j d : ℕ} {x : ℕ → Fock} {a : Fock}
    (hx : TriplePower s j d x a) (I : Fin 3) :
    TriplePower s (j + 1) (d + 1) (fun t ↦ SU3Vertex.trace I (x t)) (cofactorTrace s I a) := by
  simp only [trace_species s, cofactorTrace]
  exact TriplePower.sum _ fun c ↦ (hx.other I c).active I c

end LGT.SU3Vertex

end
