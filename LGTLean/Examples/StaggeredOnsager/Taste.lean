/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Shifts of a staggered fermion on its zero modes

The kinetic term of a one-component Hamiltonian staggered fermion on `(ℤ/L)ᵈ`, `L` even, has
`2ᵈ` zero modes: the functions of the parities `r ∈ (ℤ/2)ᵈ` of the coordinates. On them the
shifts of arXiv:2612.10180, eq. (lattice-shift-action), act by the matrices `taste S`, and the
kinetic term has the matrices `velocity eᵢ`:

* `(taste S f)(r) = (-1)^{∑_{i<l} Sᵢ rₗ} f(r + S)`, so that `taste eᵢ` has the phase
  `ζᵢ(r) = (-1)^{∑_{l>i} rₗ}`;
* `(velocity S f)(r) = (-1)^{∑_{l<i} rₗ Sᵢ} f(r + S)`, so that `velocity eᵢ` has the phase
  `ηᵢ(r) = (-1)^{∑_{l<i} rₗ}`, eq. (staggered-phase).

Both are the two regular representations of one twisted group algebra of `(ℤ/2)ᵈ`: they commute
with each other, and a matrix commuting with every `velocity eᵢ` is a combination of the
`taste S` (`eq_sum_taste`).
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

/-- The parities of the `d` coordinates of a site. -/
abbrev Parity (d : ℕ) : Type := Fin d → ZMod 2

variable {d : ℕ} {𝕜 : Type*} [CommRing 𝕜]

/-- The sign `(-1)^z` of a parity. -/
def sgn (𝕜 : Type*) [CommRing 𝕜] (z : ZMod 2) : 𝕜 := if z = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 𝕜 0 = 1 := by simp [sgn]

@[simp] lemma sgn_one : sgn 𝕜 1 = -1 := by simp [sgn]

lemma sgn_add (a b : ZMod 2) : sgn 𝕜 (a + b) = sgn 𝕜 a * sgn 𝕜 b := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

lemma sgn_mul_self (a : ZMod 2) : sgn 𝕜 a * sgn 𝕜 a = 1 := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

lemma sgn_eq_or (a : ZMod 2) : sgn 𝕜 a = 1 ∨ sgn 𝕜 a = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The bilinear form `∑_{i<l} Sᵢ rₗ` on `(ℤ/2)ᵈ`. -/
def twist (S r : Parity d) : ZMod 2 := ∑ i, ∑ l, if i < l then S i * r l else 0

@[simp] lemma twist_zero_left (r : Parity d) : twist 0 r = 0 := by simp [twist]

@[simp] lemma twist_zero_right (r : Parity d) : twist r 0 = 0 := by simp [twist]

lemma twist_add_left (S T r : Parity d) : twist (S + T) r = twist S r + twist T r := by
  simp only [twist, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp [add_mul]

lemma twist_add_right (S r q : Parity d) : twist S (r + q) = twist S r + twist S q := by
  simp only [twist, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp [mul_add]

lemma parity_add_self (S : Parity d) : S + S = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (S i)

lemma eq_add_iff (r q S : Parity d) : q = r + S ↔ r = q + S := by
  constructor <;> rintro rfl <;> rw [add_assoc, parity_add_self, add_zero]

/-- The shift by `S` on the zero modes of the staggered fermion. -/
def taste (𝕜 : Type*) [CommRing 𝕜] (S : Parity d) : Matrix (Parity d) (Parity d) 𝕜 :=
  of fun r q ↦ if q = r + S then sgn 𝕜 (twist S r) else 0

/-- The products of the matrices of the kinetic term on the zero modes. -/
def velocity (𝕜 : Type*) [CommRing 𝕜] (S : Parity d) : Matrix (Parity d) (Parity d) 𝕜 :=
  of fun r q ↦ if q = r + S then sgn 𝕜 (twist r S) else 0

lemma taste_mul_apply (S : Parity d) (M : Matrix (Parity d) (Parity d) 𝕜) (r q : Parity d) :
    (taste 𝕜 S * M) r q = sgn 𝕜 (twist S r) * M (r + S) q := by
  simp [taste, Matrix.mul_apply]

lemma velocity_mul_apply (S : Parity d) (M : Matrix (Parity d) (Parity d) 𝕜) (r q : Parity d) :
    (velocity 𝕜 S * M) r q = sgn 𝕜 (twist r S) * M (r + S) q := by
  simp [velocity, Matrix.mul_apply]

@[simp] lemma taste_zero : taste 𝕜 (0 : Parity d) = 1 := by
  ext r q; simp [taste, Matrix.one_apply, eq_comm]

@[simp] lemma velocity_zero : velocity 𝕜 (0 : Parity d) = 1 := by
  ext r q; simp [velocity, Matrix.one_apply, eq_comm]

lemma taste_mul_taste (S T : Parity d) :
    taste 𝕜 S * taste 𝕜 T = sgn 𝕜 (twist T S) • taste 𝕜 (S + T) := by
  ext r q
  rw [taste_mul_apply]
  simp only [taste, of_apply, Matrix.smul_apply, smul_eq_mul, add_assoc, twist_add_right,
    twist_add_left, sgn_add, mul_ite, mul_zero]
  split_ifs <;> ring

lemma velocity_mul_velocity (S T : Parity d) :
    velocity 𝕜 S * velocity 𝕜 T = sgn 𝕜 (twist S T) • velocity 𝕜 (S + T) := by
  ext r q
  rw [velocity_mul_apply]
  simp only [velocity, of_apply, Matrix.smul_apply, smul_eq_mul, add_assoc, twist_add_right,
    twist_add_left, sgn_add, mul_ite, mul_zero]
  split_ifs <;> ring

/-- The shifts commute with the kinetic term. -/
lemma taste_commute_velocity (S T : Parity d) : Commute (taste 𝕜 S) (velocity 𝕜 T) := by
  ext r q
  rw [taste_mul_apply, velocity_mul_apply]
  simp only [velocity, taste, of_apply, add_assoc, twist_add_right, twist_add_left, sgn_add,
    mul_ite, mul_zero, add_comm T S]
  split_ifs <;> ring

lemma transpose_taste (S : Parity d) : (taste 𝕜 S)ᵀ = sgn 𝕜 (twist S S) • taste 𝕜 S := by
  ext r q
  simp only [taste, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  by_cases h : q = r + S
  · rw [ite_eq_left h, ite_eq_left ((eq_add_iff r q S).1 h), h, twist_add_right, sgn_add, mul_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((eq_add_iff q r S).1 h')]

lemma transpose_velocity (S : Parity d) :
    (velocity 𝕜 S)ᵀ = sgn 𝕜 (twist S S) • velocity 𝕜 S := by
  ext r q
  simp only [velocity, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  by_cases h : q = r + S
  · rw [ite_eq_left h, ite_eq_left ((eq_add_iff r q S).1 h), h, twist_add_left, sgn_add, mul_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((eq_add_iff q r S).1 h')]

/-- A matrix commuting with the `d` matrices of the kinetic term commutes with their products. -/
lemma commute_velocity {M : Matrix (Parity d) (Parity d) 𝕜}
    (hM : ∀ i, Commute M (velocity 𝕜 (Pi.single i 1))) (S : Parity d) :
    Commute M (velocity 𝕜 S) := by
  rw [← Finset.univ_sum_single S]
  refine Finset.sum_induction _ (fun T ↦ Commute M (velocity 𝕜 T)) (fun S T hS hT ↦ ?_)
    (by simp) fun i _ ↦ ?_
  · have h := (hS.mul_right hT).smul_right (sgn 𝕜 (twist S T))
    rwa [velocity_mul_velocity, smul_smul, sgn_mul_self, one_smul] at h
  · rcases Hypercube.zmod_two_eq_zero_or_one (S i) with h | h <;> rw [h]
    · simp
    · exact hM i

/-- **The commutant of the kinetic term is spanned by the shifts.** The coefficients are the
entries of the row of the site `0`. -/
theorem eq_sum_taste {M : Matrix (Parity d) (Parity d) 𝕜}
    (hM : ∀ i, Commute M (velocity 𝕜 (Pi.single i 1))) :
    M = ∑ S, M 0 S • taste 𝕜 S := by
  set N := M - ∑ S, M 0 S • taste 𝕜 S with hN
  have h0 (q : Parity d) : N 0 q = 0 := by
    simp [hN, Matrix.sum_apply, taste]
  have hc (S : Parity d) : Commute N (velocity 𝕜 S) :=
    (commute_velocity hM S).sub_left
      (Commute.sum_left _ _ _ fun T _ ↦ (taste_commute_velocity T S).smul_left _)
  refine sub_eq_zero.1 (Matrix.ext fun S q ↦ ?_)
  have h := congrFun₂ (hc S).eq 0 q
  rw [velocity_mul_apply, Matrix.mul_apply] at h
  change N S q = 0
  rw [← one_mul (N S q), ← sgn_zero, ← twist_zero_left S, ← zero_add S, ← zero_add S]
  simp only [h0, zero_mul, sum_const_zero] at h
  simpa only [zero_add] using h.symm

end LGT.StaggeredOnsager
