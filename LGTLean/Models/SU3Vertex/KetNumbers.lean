/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ClearNumber

/-!
# Six number factors on the unprojected loop product

There are seven independent exponents. Each of the three leg sizes is a
linear form in them. The common denominator for the six annihilations in
arXiv:2407.19181v2, Eq. (67), is the product of the three sizes and their
successors. This denominator is constant along an entire sector chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- Ordered exponents of links 01, 12, 20, 10, 21, 02 and the triple. -/
abbrev KetPowers := Fin 7 → ℕ

def links (u : KetPowers) := quanta (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)

def bareKet (s : Bool) (u : KetPowers) := ketProduct (links u) s (u 6)

def legSize (u : KetPowers) : Fin 3 → ℕ :=
  ![u 0 + u 2 + u 3 + u 5 + u 6, u 0 + u 1 + u 3 + u 4 + u 6, u 1 + u 2 + u 4 + u 5 + u 6]

def ketDenom (u : KetPowers) : ℕ := (∏ I, (legSize u I + 1)) * ∏ I, legSize u I

theorem ketDenom_pos {u : KetPowers} (hu : ∀ I, 0 < legSize u I) : 0 < ketDenom u :=
  mul_pos (Finset.prod_pos fun I _ ↦ Nat.succ_pos (legSize u I))
    (Finset.prod_pos fun _ _ ↦ hu _)

theorem legScale_pair_pow_mul (I : Fin 3) (n : ℕ) (J K : Fin 3) (k : ℕ) (p : Fock) :
    legScale I n (pair false J K ^ k * p) = pair false J K ^ k *
      legScale I (n + k * ((if J = I then 1 else 0) + if K = I then 1 else 0)) p := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, legScale_pair_mul_general, ih, mul_assoc]
    congr 3
    ring_nf

theorem legScale_triple_pow_mul (I : Fin 3) (n : ℕ) (s : Bool) (k : ℕ) (p : Fock) :
    legScale I n (triple s ^ k * p) = triple s ^ k * legScale I (n + k) p := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, legScale_triple_mul, ih, mul_assoc, show n + 1 + k = n + (k + 1)
      by omega]

theorem legScale_bareKet (I : Fin 3) (n : ℕ) (s : Bool) (u : KetPowers) :
    legScale I n (bareKet s u) = ((legSize u I + n : ℂ)⁻¹) • bareKet s u := by
  have h1 (m : ℕ) : legScale I m 1 = (m : ℂ)⁻¹ • (1 : Fock) := by
    simpa [legNumber] using legScale_monomial I m 0 1
  simp only [bareKet, ketProduct, legScale_pair_pow_mul, legScale_triple_pow_mul, h1, mul_smul_comm]
  congr 2
  fin_cases I <;> simp [legSize, links, quanta] <;> ring

theorem scale_bareKet {u : KetPowers} (s : Bool) (I : Fin 3) (n : ℕ)
    (hn : 0 < legSize u I + n) :
    (legSize u I + n : ℂ) • legScale I n (bareKet s u) = bareKet s u := by
  rw [legScale_bareKet, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- Both determinants of annihilations as a differential operator with no
inverse number operators. -/
def ketNumerator (s : Bool) (u : KetPowers) : Fock :=
  removeTriple false (fun I ↦ legSize u I)
    (removeTriple true (fun I ↦ legSize u I + 1) (bareKet s u))

theorem ketNumerator_eq (s : Bool) {u : KetPowers} (hu : ∀ I, 0 < legSize u I) :
    ketNumerator s u = (ketDenom u : ℂ) •
      tripleAnnihilate false (tripleAnnihilate true (bareKet s u)) := by
  have h1 (I : Fin 3) :
      (legSize u I + 1 : ℂ) • legScale I 1 (bareKet s u) = bareKet s u := by
    simpa using scale_bareKet (u := u) s I 1 (by omega)
  have h0 (I : Fin 3) : (legSize u I : ℂ) • legScale I 1
      (tripleAnnihilate true (bareKet s u)) = tripleAnnihilate true (bareKet s u) := by
    have h := scale_bareKet (u := u) s I 0 (hu I)
    rw [Nat.cast_zero, add_zero] at h
    rw [← tripleAnnihilate_legScale true I 0, ← map_smul, h]
  rw [ketNumerator, removeTriple_eq true h1, removeTriple_smul, removeTriple_eq false h0,
    smul_smul, ketDenom]
  push_cast
  rfl

end LGT.SU3Vertex

end
