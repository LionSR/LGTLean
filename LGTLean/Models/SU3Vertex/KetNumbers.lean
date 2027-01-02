/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ClearNumber

/-!
# Clearing the denominators of the six annihilators on a product of pairings

## Setting

The Fock space of the trivalent `SU(3)` vertex consists of polynomials in bosons `a_c(I)` and
`b_c(I)`, with legs `I = 0, 1, 2` and colours `c`. For seven exponents `u : Fin 7 → ℕ` consider

    m(u) = N_{01}^{u₀} N_{12}^{u₁} N_{20}^{u₂} N_{10}^{u₃} N_{21}^{u₄} N_{02}^{u₅} T_s^{u₆},

where `N_{IJ} = Σ_c a_c(I) b_c(J)` and `T_s` is the determinant of the bosons of species `s`
(`bareKet s u`). The naive ket with these quanta is the harmonic projection of `m(u)`. Let `ℓ_I(u)`
(`legSize u I`) be the number of bosons on leg `I`, a sum of five of the exponents.

The annihilators `T_A`, `T_B` (`tripleAnnihilate`) contain the operators `(P_I + Q_I + n)⁻¹`
(`legScale I n`), where `P_I + Q_I` counts the bosons on leg `I`.

## Main results

* `LGT.SU3Vertex.legScale_bareKet`: `(P_I + Q_I + n)⁻¹ m(u) = (ℓ_I(u) + n)⁻¹ m(u)`.
* `LGT.SU3Vertex.ketNumerator_eq`: if all `ℓ_I(u) > 0`, then `T_A T_B m(u)` times
  `∏_I ℓ_I(u) (ℓ_I(u) + 1)` (`ketDenom u`) is the polynomial `ketNumerator s u`, which is defined
  by derivatives and multiplications without denominators.

This concerns the two annihilators in the seventh Casimir operator of arXiv:2407.19181v2, Eq. (67).
Since `ℓ_I` is the same for all kets of a sector, so is the common denominator.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The exponents of the pairings `01, 12, 20, 10, 21, 02` and of the determinant, in this
order. -/
abbrev KetPowers := Fin 7 → ℕ

/-- The array of link quanta given by the first six exponents. -/
def links (u : KetPowers) := quanta (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)

/-- The product `m(u)` of powers of the pairings and of the determinant of species `s`, without the
harmonic projection. -/
def bareKet (s : Bool) (u : KetPowers) := ketProduct (links u) s (u 6)

/-- The number `ℓ_I(u)` of bosons of both species on leg `I` in `m(u)`. -/
def legSize (u : KetPowers) : Fin 3 → ℕ :=
  ![u 0 + u 2 + u 3 + u 5 + u 6, u 0 + u 1 + u 3 + u 4 + u 6, u 1 + u 2 + u 4 + u 5 + u 6]

/-- The common denominator `∏_I ℓ_I(u) (ℓ_I(u) + 1)`. -/
def ketDenom (u : KetPowers) : ℕ := (∏ I, (legSize u I + 1)) * ∏ I, legSize u I

/-- The common denominator is positive if every leg carries a boson. -/
theorem ketDenom_pos {u : KetPowers} (hu : ∀ I, 0 < legSize u I) : 0 < ketDenom u :=
  mul_pos (Finset.prod_pos fun I _ ↦ Nat.succ_pos (legSize u I))
    (Finset.prod_pos fun _ _ ↦ hu _)

/-- Moving `(P_I + Q_I + n)⁻¹` past `N_{JK}^k` increases `n` by `k` for each of `J`, `K` equal to
`I`. -/
theorem legScale_pair_pow_mul (I : Fin 3) (n : ℕ) (J K : Fin 3) (k : ℕ) (p : Fock) :
    legScale I n (pair false J K ^ k * p) = pair false J K ^ k *
      legScale I (n + k * ((if J = I then 1 else 0) + if K = I then 1 else 0)) p := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, legScale_pair_mul_general, ih, mul_assoc]
    congr 3
    ring_nf

/-- Moving `(P_I + Q_I + n)⁻¹` past the `k`-th power of a determinant increases `n` by `k`. -/
theorem legScale_triple_pow_mul (I : Fin 3) (n : ℕ) (s : Bool) (k : ℕ) (p : Fock) :
    legScale I n (triple s ^ k * p) = triple s ^ k * legScale I (n + k) p := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, legScale_triple_mul, ih, mul_assoc, show n + 1 + k = n + (k + 1)
      by omega]

/-- `(P_I + Q_I + n)⁻¹ m(u) = (ℓ_I(u) + n)⁻¹ m(u)`. -/
theorem legScale_bareKet (I : Fin 3) (n : ℕ) (s : Bool) (u : KetPowers) :
    legScale I n (bareKet s u) = ((legSize u I + n : ℂ)⁻¹) • bareKet s u := by
  have h1 (m : ℕ) : legScale I m 1 = (m : ℂ)⁻¹ • (1 : Fock) := by
    simpa [legNumber] using legScale_monomial I m 0 1
  simp only [bareKet, ketProduct, legScale_pair_pow_mul, legScale_triple_pow_mul, h1, mul_smul_comm]
  congr 2
  fin_cases I <;> simp [legSize, links, quanta] <;> ring

/-- `(ℓ_I(u) + n) (P_I + Q_I + n)⁻¹ m(u) = m(u)` if `ℓ_I(u) + n > 0`. -/
theorem scale_bareKet {u : KetPowers} (s : Bool) (I : Fin 3) (n : ℕ)
    (hn : 0 < legSize u I + n) :
    (legSize u I + n : ℂ) • legScale I n (bareKet s u) = bareKet s u := by
  rw [legScale_bareKet, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- The polynomial obtained from `m(u)` by the two determinants of annihilators `T_B` and then
`T_A`, each annihilator multiplied by its denominator `ℓ_I(u) + 1`, respectively `ℓ_I(u)`. -/
def ketNumerator (s : Bool) (u : KetPowers) : Fock :=
  removeTriple false (fun I ↦ legSize u I)
    (removeTriple true (fun I ↦ legSize u I + 1) (bareKet s u))

/-- **Common denominator.** If every leg carries a boson, then
`ketNumerator s u = ∏_I ℓ_I(u) (ℓ_I(u) + 1) · T_A T_B m(u)`. -/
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
