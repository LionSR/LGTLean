/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ReverseDegree

/-!
# Common number denominators in an alternating sum

In the determinant of annihilations (arXiv:2407.19181v2, Eq. (67)) we need the
same nonzero factors for every permutation of the three colours. The following
elementary closure rules track this directly on products of oscillators.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {α : Type*} {p : α → Fock}

/-- Each shifted inverse number operator acts by a common nonzero scalar. -/
def CommonScale (p : α → Fock) : Prop :=
  ∀ I n, 0 < n → ∃ z : ℂ, z ≠ 0 ∧ ∀ i, legScale I n (p i) = z • p i

theorem CommonScale.one : CommonScale (fun _ : α ↦ 1) := by
  intro I n hn
  refine ⟨(n : ℂ)⁻¹, inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'), fun _ ↦ ?_⟩
  simpa [legNumber] using legScale_monomial I n 0 1

theorem CommonScale.var_mul (h : CommonScale p) (s : Bool) (J : Fin 3) (f : α → Fin 3) :
    CommonScale (fun i ↦ X (s, J, f i) * p i) := by
  intro I n hn
  obtain ⟨z, hz, e⟩ := h I (n + if J = I then 1 else 0) (by omega)
  exact ⟨z, hz, fun i ↦ by rw [legScale_X_mul_general, e, mul_smul_comm]⟩

theorem CommonScale.pair_mul (h : CommonScale p) (J K : Fin 3) :
    CommonScale (fun i ↦ pair false J K * p i) := by
  intro I n hn
  obtain ⟨z, hz, e⟩ :=
    h I ((n + if J = I then 1 else 0) + if K = I then 1 else 0) (by omega)
  exact ⟨z, hz, fun i ↦ by rw [legScale_pair_mul_general, e, mul_smul_comm]⟩

theorem CommonScale.pair_pow_mul (h : CommonScale p) (J K : Fin 3) (k : ℕ) :
    CommonScale (fun i ↦ pair false J K ^ k * p i) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ', mul_assoc]
    exact ih.pair_mul J K

theorem legScale_triple_mul (I : Fin 3) (n : ℕ) (s : Bool) (p : Fock) :
    legScale I n (triple s * p) = triple s * legScale I (n + 1) p := by
  simp only [triple, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    mul_assoc, legScale_X_mul_general]
  fin_cases I <;> simp

theorem CommonScale.triple_mul (h : CommonScale p) (s : Bool) :
    CommonScale (fun i ↦ triple s * p i) := by
  intro I n _
  obtain ⟨z, hz, e⟩ := h I (n + 1) (by omega)
  exact ⟨z, hz, fun i ↦ by rw [legScale_triple_mul, e, mul_smul_comm]⟩

theorem CommonScale.triple_pow_mul (h : CommonScale p) (s : Bool) (k : ℕ) :
    CommonScale (fun i ↦ triple s ^ k * p i) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ', mul_assoc]
    exact ih.triple_mul s

/-- A product of reverse links, with an arbitrary factor on the right. -/
def revProduct (d e f : ℕ) (q : Fock) : Fock :=
  reverseLink 0 ^ d * (reverseLink 1 ^ e * (reverseLink 2 ^ f * q))

theorem CommonScale.revProduct_mul (h : CommonScale p) (d e f : ℕ) :
    CommonScale (fun i ↦ SU3Vertex.revProduct d e f (p i)) :=
  ((h.pair_pow_mul 0 2 f).pair_pow_mul 2 1 e).pair_pow_mul 1 0 d

theorem revProduct_mem (d e f : ℕ) (q : Fock) :
    revProduct d e f q ∈ reverseIdeal ^ (d + e + f) := by
  rw [add_assoc, pow_add, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (reverseLink_mem 0) _)
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow (reverseLink_mem 1) _)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (reverseLink_mem 2) _)))

end LGT.SU3Vertex

end
