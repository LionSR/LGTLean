/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TopAnnihilation
import LGTLean.Models.SU3Vertex.CubicSpectrum

/-!
# Evaluate one species at the identity

Sending the three active legs to the coordinate vectors evaluates the
cofactor matrix at the identity. The other species remains a matrix of
indeterminates, so the derivatives in that species still act on polynomials.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- Set the active species to the identity matrix. -/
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

theorem evalChain_identitySpecies (s : Bool) (r : ℂ) (p : Fock) :
    evalChain s r (identitySpecies s p) = evalChain s r p := by
  have he : (evalChain s r).comp (identitySpecies s) = evalChain s r := by
    ext m
    simp only [AlgHom.comp_apply, identitySpecies, evalChain, aeval_X]
    by_cases hm : m.1 = s <;> by_cases hi : m.2.1 = m.2.2 <;> simp [hm, hi]
  exact DFunLike.congr_fun he p

theorem identitySpecies_cofactor (s : Bool) (I c : Fin 3) :
    identitySpecies s (pderiv (s, I, c) (triple s)) = if I = c then 1 else 0 := by
  rw [triple_eq]
  simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_eq, map_mul,
    identitySpecies_X, apply_ite (identitySpecies s), map_zero, map_one]
  fin_cases I <;> fin_cases c <;> simp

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

theorem identitySpecies_cofactorTrace (s : Bool) (I : Fin 3) (p : Fock) :
    identitySpecies s (cofactorTrace s I p) = pderiv (!s, I, I) (identitySpecies s p) := by
  simp [cofactorTrace, identitySpecies_cofactor, identitySpecies_pderiv, ite_mul]

theorem identitySpecies_remove_self (s : Bool) (I c : Fin 3) (p : Fock) :
    identitySpecies s (topRemove s s I c p) =
      if I = c then identitySpecies s p else 0 := by
  simp [topRemove, identitySpecies_cofactor, ite_mul]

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
