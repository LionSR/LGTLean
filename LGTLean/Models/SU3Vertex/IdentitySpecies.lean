/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TopAnnihilation
import LGTLean.Models.SU3Vertex.CubicSpectrum

/-!
# Setting the matrix of one species to the identity

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. For a species `s` the homomorphism `identitySpecies s : Fock → Fock` sets the
`3 × 3` matrix of the variables of species `s` to the identity matrix and keeps the variables of the
other species. It maps the determinant `T` of species `s` to one and its derivative
`∂_{(s, I, c)} T` to `δ_{Ic}`, and commutes with the derivatives in the variables of the other
species.

The file computes the values of the operators `topRemove s b I c`, which give the leading term, for
large `t`, of an irreducible annihilation operator of species `b` with its denominator cleared,
acting on `T ^ t * p`. After setting the matrix of species `s` to the identity they become

* `δ_{Ic}` for `b = s`;
* `∂_{(!s, I, c)}` if `I ≠ c` and zero if `I = c`, for the other species `b = !s`.

## Main definitions

* `LGT.SU3Vertex.identitySpecies`.

## Main results

* `LGT.SU3Vertex.identitySpecies_remove_self`, `LGT.SU3Vertex.identitySpecies_remove_other`: the two
  values.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- The substitution that sets the matrix of the variables of the species `s` to the identity and
keeps the variables of the other species. -/
def identitySpecies (s : Bool) : Fock →ₐ[ℂ] Fock :=
  aeval fun m ↦ if m.1 = s then (if m.2.1 = m.2.2 then 1 else 0) else X m

theorem identitySpecies_X (s : Bool) (I c : Fin 3) :
    identitySpecies s (X (s, I, c)) = if I = c then 1 else 0 := by
  simp [identitySpecies]

theorem identitySpecies_other (s : Bool) (I c : Fin 3) :
    identitySpecies s (X (!s, I, c)) = X (!s, I, c) := by
  simp [identitySpecies]

theorem identitySpecies_triple (s : Bool) : identitySpecies s (triple s) = 1 := by
  simp [triple_eq, identitySpecies_X]

/-- The evaluation `evalChain s r`, at a point where the matrix of species `s` is the identity,
factors through `identitySpecies s`. -/
theorem evalChain_identitySpecies (s : Bool) (r : ℂ) (p : Fock) :
    evalChain s r (identitySpecies s p) = evalChain s r p := by
  have he : (evalChain s r).comp (identitySpecies s) = evalChain s r := by
    ext m
    simp only [AlgHom.comp_apply, identitySpecies, evalChain, aeval_X]
    by_cases hm : m.1 = s <;> by_cases hi : m.2.1 = m.2.2 <;> simp [hm, hi]
  exact DFunLike.congr_fun he p

/-- The derivative `∂_{(s, I, c)} T` of the determinant `T` of species `s` is `δ_{Ic}` at the
identity matrix. -/
theorem identitySpecies_cofactor (s : Bool) (I c : Fin 3) :
    identitySpecies s (pderiv (s, I, c) (triple s)) = if I = c then 1 else 0 := by
  rw [triple_eq]
  simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_eq, map_mul,
    identitySpecies_X, apply_ite (identitySpecies s), map_zero, map_one]
  fin_cases I <;> fin_cases c <;> simp

/-- Setting the matrix of species `s` to the identity commutes with the derivatives in the variables
of the other species. -/
theorem identitySpecies_pderiv (s : Bool) (I c : Fin 3) (p : Fock) :
    identitySpecies s (pderiv (!s, I, c) p) = pderiv (!s, I, c) (identitySpecies s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [identitySpecies]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p m ih =>
    have he : identitySpecies s (pderiv (!s, I, c) (X m)) =
        pderiv (!s, I, c) (identitySpecies s (X m)) := by
      obtain ⟨b, J, d⟩ := m
      by_cases h : b = s
      · subst b
        rw [identitySpecies_X, pderiv_X_eq]
        split_ifs <;> simp_all
      · have hb : b = !s := by cases s <;> cases b <;> simp_all
        subst b
        rw [identitySpecies_other, pderiv_X_eq]
        split <;> simp
    rw [Derivation.leibniz, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, ih, he]

/-- At the identity matrix the operator `∑_c (∂_{(s, I, c)} T) ∂_{(!s, I, c)}` is the single
derivative `∂_{(!s, I, I)}`. -/
theorem identitySpecies_cofactorTrace (s : Bool) (I : Fin 3) (p : Fock) :
    identitySpecies s (cofactorTrace s I p) = pderiv (!s, I, I) (identitySpecies s p) := by
  simp [cofactorTrace, identitySpecies_cofactor, identitySpecies_pderiv, ite_mul]

/-- At the identity matrix the leading action of an annihilation operator of the species `s` of the
determinant is multiplication by `δ_{Ic}`. -/
theorem identitySpecies_remove_self (s : Bool) (I c : Fin 3) (p : Fock) :
    identitySpecies s (topRemove s s I c p) =
      if I = c then identitySpecies s p else 0 := by
  simp [topRemove, identitySpecies_cofactor, ite_mul]

/-- At the identity matrix the leading action of an annihilation operator of the other species is
the derivative `∂_{(!s, I, c)}` for `I ≠ c`, and zero for `I = c`. -/
theorem identitySpecies_remove_other (s : Bool) (I c : Fin 3) (p : Fock) :
    identitySpecies s (topRemove s (!s) I c p) =
      if I = c then 0 else pderiv (!s, I, c) (identitySpecies s p) := by
  simp only [topRemove, Bool.not_eq_self, ↓reduceIte, map_sub, map_mul,
    identitySpecies_triple, one_mul, identitySpecies_X, identitySpecies_cofactorTrace,
    identitySpecies_pderiv]
  split
  next h => subst c; simp
  · simp

end LGT.SU3Vertex

end
