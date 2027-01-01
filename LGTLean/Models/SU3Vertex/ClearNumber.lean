/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CommonScale

/-!
# Clearing the inverse number operators

Once the leg numbers on the input are known, a determinant of annihilations
involves just three scalar denominators. The second determinant sees each
number lowered by one. Commuting the inverse number operators through the
first determinant implements this shift even on a nonharmonic input.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

theorem legScale_comm (I J : Fin 3) (n m : ℕ) (p : Fock) :
    legScale I n (legScale J m p) = legScale J m (legScale I n p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial α c =>
    rw [legScale_monomial, legScale_monomial, map_smul, map_smul, legScale_monomial,
      legScale_monomial, smul_comm]

theorem annihilate_legScale (s : Bool) (J c I : Fin 3) (n : ℕ) (p : Fock) :
    annihilate s J c (legScale I n p) =
      legScale I (n + if J = I then 1 else 0) (annihilate s J c p) := by
  simp only [annihilate, LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    LinearMap.mulLeft_apply, map_sub, pderiv_legScale, legScale_X_mul_general]
  rw [legScale_comm J I, trace_legScale]
  split_ifs <;> rfl

theorem tripleAnnihilate_legScale (s : Bool) (I : Fin 3) (n : ℕ) (p : Fock) :
    tripleAnnihilate s (legScale I n p) = legScale I (n + 1) (tripleAnnihilate s p) := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, annihilate_legScale]
  fin_cases I <;> simp

/-- The differential numerator at denominator `z`. -/
def removeBoson (s : Bool) (I c : Fin 3) (z : ℂ) (p : Fock) : Fock :=
  z • pderiv (s, I, c) p - X (!s, I, c) * trace I p

theorem removeBoson_smul (s : Bool) (I c : Fin 3) (z b : ℂ) (p : Fock) :
    removeBoson s I c z (b • p) = b • removeBoson s I c z p := by
  simp only [removeBoson, (pderiv _).map_smul, map_smul, mul_smul_comm, smul_sub, smul_comm z b]

theorem removeBoson_eq (s : Bool) (I c : Fin 3) {z : ℂ} {p : Fock}
    (hp : z • legScale I 1 p = p) :
    removeBoson s I c z p = z • annihilate s I c p := by
  simp only [removeBoson, annihilate, LinearMap.sub_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, LinearMap.mulLeft_apply, smul_sub]
  rw [← mul_smul_comm, ← (trace I).map_smul, hp]

/-- Determinant with its three number denominators cleared. -/
def removeTriple (s : Bool) (z : Fin 3 → ℂ) (p : Fock) : Fock :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
    removeBoson s 0 (τ 0) (z 0) (removeBoson s 1 (τ 1) (z 1)
      (removeBoson s 2 (τ 2) (z 2) p))

theorem removeTriple_smul (s : Bool) (z : Fin 3 → ℂ) (b : ℂ) (p : Fock) :
    removeTriple s z (b • p) = b • removeTriple s z p := by
  simp only [removeTriple, removeBoson_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem removeTriple_eq (s : Bool) {z : Fin 3 → ℂ} {p : Fock}
    (hp : ∀ I, z I • legScale I 1 p = p) :
    removeTriple s z p = (∏ I, z I) • tripleAnnihilate s p := by
  simp only [removeTriple, tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hn {I J : Fin 3} (h : J ≠ I) (c : Fin 3) {q : Fock}
      (hq : z I • legScale I 1 q = q) :
      z I • legScale I 1 (annihilate s J c q) = annihilate s J c q := by
    have he := annihilate_legScale s J c I 1 q
    rw [ite_eq_right h, add_zero] at he
    rw [← he, ← map_smul, hq]
  have h1 := hn (I := 1) (J := 2) (by decide) (τ 2) (hp 1)
  have h0 := hn (I := 0) (J := 1) (by decide) (τ 1)
    (hn (J := 2) (by decide) (τ 2) (hp 0))
  rw [removeBoson_eq _ _ _ (hp 2), removeBoson_smul, removeBoson_eq _ _ _ h1,
    removeBoson_smul, removeBoson_smul, removeBoson_eq _ _ _ h0, Fin.prod_univ_three]
  simp only [smul_smul]
  congr 1
  ac_rfl

end LGT.SU3Vertex

end
