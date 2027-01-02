/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ReverseDegree

/-!
# The exchange of the two species at a trivalent `SU(3)` vertex

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The exchange of the species is the automorphism `swapSpecies` of `Fock` with
`X (s, I, c) ↦ X (!s, I, c)`. It corresponds to complex conjugation of the representations on the
three legs.

It commutes with the trace operators `∑_c ∂_{a_c(I)} ∂_{b_c(I)}` and the number operators, maps the
irreducible creation and annihilation operators of species `s` to those of species `!s`, and the
pairing `N_IJ = ∑_c a_c(I) b_c(J)` to `N_JI`. Consequently it exchanges the two determinants `T_A†`
and `T_B†` (`tripleCreate`), as well as `T_A` and `T_B` (`tripleAnnihilate`), and maps the naive ket
`ket n s t`, with `n I J` links `I → J` and `t` unpaired determinants of species `s`, to the ket
with all links reversed and `t` unpaired determinants of species `!s`.

## Main definitions

* `LGT.SU3Vertex.swapSpecies`: the exchange of the species.

## Main results

* `LGT.SU3Vertex.swapSpecies_tripleAnnihilate`, `LGT.SU3Vertex.swapSpecies_tripleCreate`: the action
  on the determinants of irreducible operators.
* `LGT.SU3Vertex.swapSpecies_ket`: the action on the naive kets.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The exchange `(s, I, c) ↦ (!s, I, c)` of the species of a mode, with leg and colour unchanged.
-/
def swapMode (m : Mode) : Mode := (!m.1, m.2)

theorem swapMode_injective : Function.Injective swapMode :=
  Function.Involutive.injective (show Function.Involutive swapMode from
    fun ⟨s, I, c⟩ ↦ by simp [swapMode])

/-- The automorphism `X (s, I, c) ↦ X (!s, I, c)` of the Fock space, which exchanges the two
species. -/
def swapSpecies : Fock →ₐ[ℂ] Fock := rename swapMode

theorem swapSpecies_X (s : Bool) (I c : Fin 3) :
    swapSpecies (X (s, I, c)) = X (!s, I, c) := rename_X _ _

theorem swapSpecies_pderiv (s : Bool) (I c : Fin 3) (p : Fock) :
    swapSpecies (pderiv (s, I, c) p) = pderiv (!s, I, c) (swapSpecies p) :=
  (pderiv_rename swapMode_injective (s, I, c) p).symm

theorem swapSpecies_trace (I : Fin 3) (p : Fock) :
    swapSpecies (trace I p) = trace I (swapSpecies p) := by
  simp only [trace, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_sum, swapSpecies_pderiv]
  exact Finset.sum_congr rfl fun _ _ ↦ pderiv_comm _ _ _

theorem swapSpecies_legScale (I : Fin 3) (n : ℕ) (p : Fock) :
    swapSpecies (legScale I n p) = legScale I n (swapSpecies p) := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C z =>
    have hC : swapSpecies (C z) = C z := rename_C _ _
    rw [hC, C_apply, legScale_monomial, map_smul, ← C_apply, hC]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p m ih =>
    obtain ⟨s, J, c⟩ := m
    rw [mul_comm, legScale_X_mul_general, map_mul, map_mul, swapSpecies_X,
      legScale_X_mul_general, ih]

/-- The exchange of the species reverses a link: it maps the pairing `N_IJ` to `N_JI`. -/
theorem swapSpecies_pair (I J : Fin 3) :
    swapSpecies (pair false I J) = pair false J I := by
  rw [pair_comm false J I]
  simp only [pair, map_sum, map_mul, swapSpecies_X]

theorem swapSpecies_triple (s : Bool) :
    swapSpecies (triple s) = triple (!s) := by
  simp only [triple, map_sum, map_smul, map_mul, swapSpecies_X]

theorem swapSpecies_create (s : Bool) (I c : Fin 3) (p : Fock) :
    swapSpecies (create s I c p) = create (!s) I c (swapSpecies p) := by
  simp only [create_apply, map_sub, map_mul, swapSpecies_X, swapSpecies_legScale,
    swapSpecies_pair, swapSpecies_pderiv]

theorem swapSpecies_annihilate (s : Bool) (I c : Fin 3) (p : Fock) :
    swapSpecies (annihilate s I c p) = annihilate (!s) I c (swapSpecies p) := by
  simp only [annihilate, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, map_sub, map_mul, swapSpecies_pderiv, swapSpecies_X,
    swapSpecies_trace, swapSpecies_legScale]

/-- The exchange of the species intertwines `T_A†` and `T_B†`. -/
theorem swapSpecies_tripleCreate (s : Bool) (p : Fock) :
    swapSpecies (tripleCreate s p) = tripleCreate (!s) (swapSpecies p) := by
  simp only [tripleCreate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, swapSpecies_create]

/-- The exchange of the species intertwines `T_A` and `T_B`. -/
theorem swapSpecies_tripleAnnihilate (s : Bool) (p : Fock) :
    swapSpecies (tripleAnnihilate s p) = tripleAnnihilate (!s) (swapSpecies p) := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, swapSpecies_annihilate]

/-- The exchange of the species preserves the ideal generated by the traces `N_II`. -/
theorem swapSpecies_mem_traceIdeal {p : Fock} (hp : p ∈ traceIdeal) :
    swapSpecies p ∈ traceIdeal := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  refine sum_mem fun J _ ↦ ?_
  rw [map_mul, swapSpecies_pair, mul_comm]
  exact pair_mul_mem _ _

/-- The exchange of the species maps a naive ket with `a, b, c` links of the circuit `0 → 1 → 2 → 0`
and `d, e, f` reverse links to the ket with these two triples exchanged and the unpaired
determinants of the other species. -/
theorem swapSpecies_ket (s : Bool) (t a b c d e f : ℕ) :
    swapSpecies (ket (quanta a b c d e f) s t) = ket (quanta d e f a b c) (!s) t := by
  refine eq_of_sub_mem (mem_harmonic.mpr fun I ↦ ?_) (ket_mem_harmonic _ _ _) ?_
  · rw [← swapSpecies_trace, mem_harmonic.mp (ket_mem_harmonic _ _ _) I, map_zero]
  · have h := swapSpecies_mem_traceIdeal (ket_sub_mem (quanta a b c d e f) s t)
    have he : swapSpecies (ketProduct (quanta a b c d e f) s t) =
        ketProduct (quanta d e f a b c) (!s) t := by
      simp only [ketProduct, map_mul, map_pow, swapSpecies_pair, swapSpecies_triple, map_one]
      simp [quanta]
      ac_rfl
    rw [map_sub, he] at h
    simpa only [sub_sub_sub_cancel_right] using sub_mem h (ket_sub_mem (quanta d e f a b c) (!s) t)

end LGT.SU3Vertex

end
