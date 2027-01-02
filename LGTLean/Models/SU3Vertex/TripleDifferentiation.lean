/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TriplePower

/-!
# Derivatives of polynomials with a large power of a determinant

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. Let `T` be the determinant of the nine variables of the species `s`
(`triple s`). For a sequence `x : ℕ → Fock` the statement `TriplePower s j d x a` says that
`T ^ j * x t = T ^ t * p t`, with `p t` polynomial in `t` of degree at most `d` with coefficient `a`
in degree `d`.

This file computes the leading coefficient of derivatives:

* a derivative `∂` in a variable of the species `s` raises `j` and `d` by one and has the leading
  coefficient `(∂ T) * a`, because `∂ T ^ t = t (∂ T) T ^ (t - 1)`;
* a derivative in a variable of the other species keeps `j` and `d` and differentiates `a`, because
  `T` does not contain this variable;
* the trace operator `∑_c ∂_{a_c(I)} ∂_{b_c(I)}` raises `j` and `d` by one and has the leading
  coefficient `∑_c (∂_{(s, I, c)} T) * ∂_{(!s, I, c)} a` (`cofactorTrace s I a`).

## Main results

* `LGT.SU3Vertex.TriplePower.active`, `LGT.SU3Vertex.TriplePower.other`,
  `LGT.SU3Vertex.TriplePower.trace`: the three rules.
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

/-- If `H ^ j * x = H ^ t * p`, then `H ^ (j + 1) * ∂x = H ^ t * ((t - j) (∂H) p + H ∂p)`. -/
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

/-- A derivative in a variable of the species `s` of the determinant `T` raises the exponent and the
degree by one, and multiplies the leading coefficient by the derivative of `T`. -/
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

/-- A derivative in a variable of the species other than that of the determinant keeps the exponent
and the degree, and differentiates the leading coefficient. -/
theorem other (hx : TriplePower s j d x a) (I c : Fin 3) :
    TriplePower s j d (fun t ↦ pderiv (!s, I, c) (x t)) (pderiv (!s, I, c) a) := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨_, hp.map (pderiv (!s, I, c)).toLinearMap, fun t ↦ ?_⟩
  simpa only [Derivation.leibniz, smul_eq_mul, pderiv_pow, pderiv_not_triple,
    mul_zero, add_zero, Derivation.coeFn_coe] using congrArg (pderiv (!s, I, c)) (he t)

end TriplePower

/-- The operator `∑_c (∂_{(s, I, c)} T) ∂_{(!s, I, c)}`, with `T` the determinant of species `s`:
the leading action, for large `t`, of the trace operator of the leg `I` on `T ^ t * p`. -/
def cofactorTrace (s : Bool) (I : Fin 3) (p : Fock) : Fock :=
  ∑ c, pderiv (s, I, c) (triple s) * pderiv (!s, I, c) p

/-- The trace operator of the leg `I` raises the exponent and the degree by one, and acts on the
leading coefficient as `cofactorTrace s I`. -/
theorem TriplePower.trace {s : Bool} {j d : ℕ} {x : ℕ → Fock} {a : Fock}
    (hx : TriplePower s j d x a) (I : Fin 3) :
    TriplePower s (j + 1) (d + 1) (fun t ↦ SU3Vertex.trace I (x t)) (cofactorTrace s I a) := by
  simp only [trace_eq_sum s, cofactorTrace]
  exact TriplePower.sum _ fun c ↦ (hx.other I c).active I c

end LGT.SU3Vertex

end
