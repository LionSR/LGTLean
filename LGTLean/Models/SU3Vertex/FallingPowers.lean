/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.EvaluationJet
import LGTLean.Models.SU3Vertex.RationalOverlaps

/-!
# Derivatives of a power as functions of the exponent

## Setting

Let `p` be a polynomial with rational coefficients (`ratPoly`) in the Fock space of the trivalent
`SU(3)` vertex, and let `E = evalChain s r` be the evaluation at the following point: the bosons of
species `s` form the identity matrix, and the matrix of the other species has zero diagonal and
entries one, except for the entry `r` that belongs to the pairing `N_{01}`. Let `u : Fin 7 → ℕ` be
the exponents of a product of pairings and of a determinant.

## Main definitions

* `LGT.SU3Vertex.fallingPower`: `n (n - 1) ⋯ (n - k + 1) p^{n - k}`, which is zero for `k > n`.

## Main result

`LGT.SU3Vertex.jet_power`: if `r` is rational and `E p ≠ 0`, then for every exponent `u_i` and
every list `l` of `k` variables, `E (∂_l p^{u_i}) = (E p)^{u_i} P(u)`, with a polynomial `P` with
rational coefficients of degree at most `k`. In the notation of `EvaluationJet.lean` the powers
satisfy `HasJet E v 0` with `v(u) = (E p)^{u_i}`.

The proof is an induction on `l` for products of `fallingPower p u_i k` with a fixed polynomial: a
derivative either increases `k` or acts on the fixed factor. The falling factorials include the
case in which the exponent is smaller than the number of derivatives.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- `n (n - 1) ⋯ (n - k + 1) p^{n - k}`, the `k`-th derivative of the power `x ↦ x^n` at `p`. -/
def fallingPower (p : Fock) (n k : ℕ) : Fock :=
  (n.descFactorial k : Fock) * p ^ (n - k)

/-- The derivative of `fallingPower p n k` is `fallingPower p n (k + 1)` times the derivative of
`p`. -/
theorem pderiv_fallingPower (m : Mode) (p : Fock) (n k : ℕ) :
    pderiv m (fallingPower p n k) = fallingPower p n (k + 1) * pderiv m p := by
  rw [fallingPower, fallingPower, Derivation.leibniz, pderiv_pow,
    Derivation.map_natCast,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Nat.descFactorial_succ,
    Nat.cast_mul, Nat.sub_sub]
  ac_rfl

/-- `E (fallingPower p n (k + 1)) = (E p)⁻¹ (n - k) E (fallingPower p n k)` if `E p ≠ 0`. -/
theorem eval_fallingPower_succ (E : Fock →ₐ[ℂ] ℂ) {p : Fock} (hp : E p ≠ 0) (n k : ℕ) :
    E (fallingPower p n (k + 1)) =
      (E p)⁻¹ * ((n - k : ℂ) * E (fallingPower p n k)) := by
  simp only [fallingPower, map_mul, map_natCast, map_pow]
  rcases lt_trichotomy k n with h | rfl | h
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h.le,
      show n - k = n - (k + 1) + 1 by omega, pow_succ]
    field_simp
  · simp [Nat.descFactorial_succ]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.descFactorial_eq_zero_iff_lt.mpr
      (show n < k + 1 by omega)]
    simp

/-- The evaluation at the point with rational parameter `r` maps polynomials with rational
coefficients to rational numbers. -/
theorem evalChain_rat (s : Bool) (r : ℚ) {p : Fock} (hp : p ∈ ratPoly) :
    ∃ t : ℚ, evalChain s r p = (t : ℂ) := by
  obtain ⟨q, rfl⟩ := hp
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨a, by simp [evalChain]⟩
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, map_add, hx, hy, Rat.cast_add]⟩
  | mul_X p m hp =>
    obtain ⟨x, hx⟩ := hp
    have he : ∃ y : ℚ, evalChain s r (X m) = (y : ℂ) := by
      rw [evalChain, aeval_X]
      split_ifs <;> first | exact ⟨1, (Rat.cast_one).symm⟩ | exact ⟨0, (Rat.cast_zero).symm⟩ |
        exact ⟨r, rfl⟩
    obtain ⟨y, hy⟩ := he
    exact ⟨x * y, by rw [map_mul, map_mul, map_X, hx, hy, Rat.cast_mul]⟩

variable {s : Bool} {r : ℚ} {p : Fock}

/-- `E (fallingPower p u_i k)` is `(E p)^{u_i}` times a polynomial in `u` with rational
coefficients of degree at most `k`. -/
theorem fallingPower_param (hp : p ∈ ratPoly) (h0 : evalChain s r p ≠ 0)
    (i : Fin 7) (k : ℕ) :
    HasParam (fun u ↦ evalChain s r p ^ u i) k
      (fun u ↦ evalChain s r (fallingPower p (u i) k)) := by
  induction k with
  | zero =>
    simpa [fallingPower] using HasParam.const (fun u ↦ evalChain s r p ^ u i) 1
  | succ k ih =>
    obtain ⟨z, hz⟩ := evalChain_rat s r hp
    have he := ((HasParam.variableParam i).sub
      ((HasParam.constant k).mono (by decide : 0 ≤ 1))).mul ih
    simp_rw [eval_fallingPower_succ _ h0]
    simpa only [hz, Rat.cast_inv, Rat.cast_natCast, one_mul, Nat.add_comm 1]
      using he.scale z⁻¹

/-- For a fixed polynomial `q` with rational coefficients, `E (∂_l (fallingPower p u_i k · q))` is
`(E p)^{u_i}` times a polynomial in `u` with rational coefficients of degree at most `k + |l|`. -/
theorem fallingPower_mul_param (hp : p ∈ ratPoly) (h0 : evalChain s r p ≠ 0)
    (i : Fin 7) (k : ℕ) {q : Fock} (hq : q ∈ ratPoly) (l : List Mode) :
    HasParam (fun u ↦ evalChain s r p ^ u i) (k + l.length)
      (fun u ↦ evalChain s r (differentiate l (fallingPower p (u i) k * q))) := by
  induction l generalizing k q with
  | nil =>
    obtain ⟨z, hz⟩ := evalChain_rat s r hq
    simp only [differentiate_nil, map_mul, hz, List.length_nil, Nat.add_zero]
    simpa only [mul_comm (z : ℂ)] using (fallingPower_param hp h0 i k).scale z
  | cons m l ih =>
    have h1 := (ih k (pderiv_mem_ratPoly m hq)).mono
      (show k + l.length ≤ k + (m :: l).length by simp)
    have h2 := ih (k + 1) (mul_mem hq (pderiv_mem_ratPoly m hp))
    rw [show k + 1 + l.length = k + (m :: l).length by simp; omega] at h2
    simp only [differentiate_cons, Derivation.leibniz, pderiv_fallingPower,
      smul_eq_mul, map_add, mul_left_comm q (fallingPower _ _ _)]
    exact h1.add h2

/-- **Derivatives of a power.** If `p` has rational coefficients, `r` is rational and `E p ≠ 0`,
then `E (∂_l p^{u_i})` is `(E p)^{u_i}` times a polynomial in `u` with rational coefficients of
degree at most `|l|`, for every list `l`. -/
theorem jet_power (hp : p ∈ ratPoly) (h0 : evalChain s r p ≠ 0) (i : Fin 7) :
    HasJet (evalChain s r) (fun u ↦ evalChain s r p ^ u i) 0 (fun u ↦ p ^ u i) := by
  intro l
  simpa [fallingPower] using fallingPower_mul_param hp h0 i 0 (one_mem _) l

end LGT.SU3Vertex

end
