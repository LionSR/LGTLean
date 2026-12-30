/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.EvaluationJet
import LGTLean.Models.SU3Vertex.RationalOverlaps

/-!
# Jets of variable powers

A derivative either hits a remaining copy of the base or differentiates
the fixed multiplier. Both cases have the same degree budget. We use falling
factorials so the formulas include all boundary cases, even exponents below
the order of differentiation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- A power with `k` factors marked and removed. -/
def fallingPower (p : Fock) (n k : ℕ) : Fock :=
  (n.descFactorial k : Fock) * p ^ (n - k)

theorem pderiv_fallingPower (m : Mode) (p : Fock) (n k : ℕ) :
    pderiv m (fallingPower p n k) = fallingPower p n (k + 1) * pderiv m p := by
  rw [fallingPower, fallingPower, Derivation.leibniz, pderiv_pow,
    Derivation.map_natCast,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Nat.descFactorial_succ,
    Nat.cast_mul, Nat.sub_sub]
  ac_rfl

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

theorem jet_power (hp : p ∈ ratPoly) (h0 : evalChain s r p ≠ 0) (i : Fin 7) :
    HasJet (evalChain s r) (fun u ↦ evalChain s r p ^ u i) 0 (fun u ↦ p ^ u i) := by
  intro l
  simpa [fallingPower] using fallingPower_mul_param hp h0 i 0 (one_mem _) l

end LGT.SU3Vertex

end
