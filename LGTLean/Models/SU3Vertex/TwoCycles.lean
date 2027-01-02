/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.IdentitySpecies

/-!
# Only two cycles survive in the leading action

At the identity matrix the active determinant reduces to the identity. For
the opposite species the diagonal derivatives cancel. The two permutations
without fixed points therefore give the whole answer, both with positive sign.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

def forwardPerm : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

theorem sign_forwardPerm : Equiv.Perm.sign forwardPerm = 1 := by
  rw [forwardPerm, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), neg_mul_neg, one_mul]

theorem fixedPoint_or_cycle (τ : Equiv.Perm (Fin 3)) :
    (∃ i, i = τ i) ∨ τ = forwardPerm ∨ τ = forwardPerm.symm := by
  by_cases h : ∃ i, i = τ i
  · exact Or.inl h
  push Not at h
  have h01 := τ.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := τ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := τ.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  right
  by_cases he : τ 0 = 1
  · left
    ext i : 1
    fin_cases i
    · exact he
    · change τ 1 = 2; omega
    · change τ 2 = 0; omega
  · right
    ext i : 1
    fin_cases i
    · change τ 0 = 2; omega
    · change τ 1 = 0; omega
    · change τ 2 = 1; omega

theorem identitySpecies_top_self (s : Bool) (p : Fock) :
    identitySpecies s (topTriple s s p) = identitySpecies s p := by
  rw [topTriple, map_sum, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [identitySpecies_remove_self]
  · intro τ _ hne
    have h : ∃ i, i ≠ τ i := by
      by_contra! he
      exact hne (Equiv.ext fun i ↦ (he i).symm)
    obtain ⟨i, hi⟩ := h
    rw [map_smul]
    fin_cases i <;> simp at hi <;> simp [identitySpecies_remove_self, hi]

/-- The derivative in the three slots of a permutation. -/
def cycleDeriv (s : Bool) (τ : Equiv.Perm (Fin 3)) (p : Fock) : Fock :=
  pderiv (!s, 0, τ 0) (pderiv (!s, 1, τ 1) (pderiv (!s, 2, τ 2) p))

theorem identitySpecies_top_other (s : Bool) (p : Fock) :
    identitySpecies s (topTriple s (!s) p) =
      cycleDeriv s forwardPerm (identitySpecies s p) +
      cycleDeriv s forwardPerm.symm (identitySpecies s p) := by
  rw [topTriple, map_sum]
  have hne : forwardPerm ≠ forwardPerm.symm :=
    fun h ↦ absurd (DFunLike.congr_fun h 0) (show (1 : Fin 3) ≠ 2 by decide)
  rw [← Finset.sum_subset (Finset.subset_univ {forwardPerm, forwardPerm.symm})]
  · have h1 : ∀ i, i ≠ forwardPerm i := by intro i; fin_cases i <;> decide
    have h2 : ∀ i, i ≠ forwardPerm.symm i := by intro i; fin_cases i <;> decide
    simp [hne, sign_forwardPerm, identitySpecies_remove_other, h1, h2, cycleDeriv]
  · intro τ _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    obtain ⟨i, hi⟩ := (fixedPoint_or_cycle τ).resolve_right ht
    rw [map_smul]
    fin_cases i <;> simp at hi <;> simp [identitySpecies_remove_other, ← hi]

theorem identitySpecies_top_double (s : Bool) (p : Fock) :
    identitySpecies s (topTriple s false (topTriple s true p)) =
      cycleDeriv s forwardPerm (identitySpecies s p) +
      cycleDeriv s forwardPerm.symm (identitySpecies s p) := by
  cases s
  · rw [identitySpecies_top_self]
    exact identitySpecies_top_other false p
  · rw [show false = !true from rfl, identitySpecies_top_other, identitySpecies_top_self]

end LGT.SU3Vertex

end
