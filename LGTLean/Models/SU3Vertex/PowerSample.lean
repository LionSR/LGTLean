/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingCycles
import LGTLean.Models.SU3Vertex.WindowSamples

/-!
# Growth of the seventh Casimir operator with the number of determinants

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent `SU(3)`
vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

Let `m_I(u)` be the number of bosons on leg `I`, and `D(u) = ∏ I, m_I (m_I + 1)` (`ketDenom`). The
`m_I` and `D` are the same for all kets of a sector.

For a number `r` let `ev_r` (`evalChain s r`) be the evaluation at a point where the species `s` is
the identity matrix and `a(I)·b(J)` is `0` for `I = J`, `r` for the link `L†₀₁`, and `1` for the
other five links. It maps a naive ket with the power `u 0` of `L†₀₁` to `r^(u 0)`. For rational
`r ≠ 0` there is a polynomial `P` in seven variables over `ℚ`, of total degree at most `12`, with
`D(u) ev_r(C_T ket_u) = r^(u 0) P(u)` for all kets with a boson on each leg (`IsSample s r P`).

Fix the six link powers and the index `i`, and let `t` vary. This file shows that `t ↦ r⁴ P(u_i)`
is a polynomial in `t` of degree at most nine, with the coefficient

  `α r³ + (α + β) r⁴ + β r⁵`,   `α = (a + i) (b + i) (c + i)`,   `β = (d - i) (e - i) (f - i)`,

at `t⁹`.

In comparison, `P` has total degree at most `12` in all seven variables. The exponents `3, 4, 5`
of `r` correspond to the entries of the matrix of `C_T` next to and on the diagonal. So the
leading coefficient of this matrix is tridiagonal (`LeadingMatrix.lean`).

The proof follows the powers of the determinant `T_s` through the six differentiations in
`T_A T_B`. For a product `Λ` of links the polynomial `D T_A T_B (T_s^t Λ)` is, up to a fixed power
of `T_s`, `T_s^t` times a polynomial in `t` of degree at most nine, with the top coefficient
computed in `LeadingCycles.lean`.

## Main definitions

* `LGT.SU3Vertex.forwardWeight`, `LGT.SU3Vertex.reverseWeight` — the numbers `α` and `β`.
* `LGT.SU3Vertex.sampleLeading` — the top coefficient as a function of `α, β, r`.

## Main results

* `LGT.SU3Vertex.IsSample.triplePower` — degree and top coefficient.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- The product of links and determinants of ket `i` is `T_s^t` times the product of links. -/
theorem bareKet_column (s : Bool) (t a b c d e f i : ℕ) :
    bareKet s (columnPowers t a b c d e f i) =
      triple s ^ t * sixLinks (a + i) (b + i) (c + i) (d - i) (e - i) (f - i) := by
  simp [bareKet, columnPowers, links, sixLinks, ketProduct]
  ac_rfl

/-- The number of bosons on a leg is `t` plus its value for `t = 0`. -/
theorem legSize_affine (t a b c d e f i : ℕ) (I : Fin 3) :
    legSize (columnPowers t a b c d e f i) I =
      t + legSize (columnPowers 0 a b c d e f i) I := by
  fin_cases I <;> simp [legSize, columnPowers, add_comm]

/-- Let `p(t)` be the image of ket `i` with `t` determinants under `T_A T_B` with the denominators
cleared (`ketNumerator`). Then `T_s⁶ p(t) = T_s^t q(t)`, where `q` is a polynomial function of `t`
of degree at most nine with top coefficient `topTriple s false (topTriple s true Λ)`, and `Λ` is
the product of links of the ket. -/
theorem triplePower_ketNumerator (s : Bool) (a b c d e f i : ℕ) :
    TriplePower s 6 9 (fun t ↦ ketNumerator s (columnPowers t a b c d e f i))
      (topTriple s false (topTriple s true
        (sixLinks (a + i) (b + i) (c + i) (d - i) (e - i) (f - i)))) := by
  let z (I : Fin 3) : ℂ := legSize (columnPowers 0 a b c d e f i) I
  have he := (TriplePower.start s
    (sixLinks (a + i) (b + i) (c + i) (d - i) (e - i) (f - i))).double z (fun I ↦ z I + 1)
  have hl (t : ℕ) (I : Fin 3) : (legSize (columnPowers t a b c d e f i) I : ℂ) = t + z I := by
    rw [legSize_affine, Nat.cast_add]
  simp only [ketNumerator, bareKet_column, hl, add_assoc]
  exact he

/-- The product `α = (a + i) (b + i) (c + i)` of the three increasing link powers of ket `i`. -/
def forwardWeight (a b c i : ℕ) : ℂ :=
  ((a + i : ℕ) : ℂ) * ((b + i : ℕ) : ℂ) * ((c + i : ℕ) : ℂ)

/-- The product `β = (d - i) (e - i) (f - i)` of the three decreasing link powers of ket `i`. -/
def reverseWeight (d e f i : ℕ) : ℂ :=
  ((d - i : ℕ) : ℂ) * ((e - i : ℕ) : ℂ) * ((f - i : ℕ) : ℂ)

/-- The polynomial `x r³ + (x + y) r⁴ + y r⁵` in `r`. Its coefficients are the three nonzero
entries of a column of the leading matrix. -/
def sampleLeading (x y r : ℂ) : ℂ := x * r ^ 3 + (x + y) * r ^ 4 + y * r ^ 5

/-- For rational `r ≠ 0` and `P` with `IsSample s r P`, the function `t ↦ r⁴ P(u_i)` is a
polynomial in `t` of degree at most nine with coefficient `α r³ + (α + β) r⁴ + β r⁵` at `t⁹`, if
every leg of ket `i` carries a boson for all `t`. -/
theorem IsSample.triplePower {s : Bool} {r : ℚ} (hr : r ≠ 0) {P : KetPolynomial}
    (hp : IsSample s r P) (a b c d e f i : ℕ)
    (hu : ∀ t I, 0 < legSize (columnPowers t a b c d e f i) I) :
    HasTopCoeff 9 (fun t ↦ (r : ℂ) ^ 4 * (atPowers (columnPowers t a b c d e f i) P : ℂ))
      (sampleLeading (forwardWeight a b c i) (reverseWeight d e f i) r) := by
  have ht : evalChain s r (triple s) = 1 := by
    rw [triple_eq]
    cases s <;> simp [evalChain]
  let g := sixLinks (a + i) (b + i) (c + i) (d - i) (e - i) (f - i)
  let α := (r : ℂ) ^ 4 * (1 + r) / (r : ℂ) ^ (a + i)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 (t : ℕ) :
      α * evalChain s r (ketNumerator s (columnPowers t a b c d e f i)) =
        (r : ℂ) ^ 4 * (atPowers (columnPowers t a b c d e f i) P : ℂ) := by
    have h := hp.2 _ (hu t)
    rw [evalChain_seventhCasimir s r (hu t), ← mul_assoc, map_mul, evalChain_triples,
      Rat.cast_mul, Rat.cast_pow] at h
    rw [show columnPowers t a b c d e f i 0 = a + i from rfl] at h
    unfold α
    rw [div_mul_eq_mul_div, mul_assoc, h]
    field_simp
  have h2 : α * evalChain s r (topTriple s false (topTriple s true g)) =
      sampleLeading (forwardWeight a b c i) (reverseWeight d e f i) r := by
    have h := evalChain_top_double s r (a + i) (b + i) (c + i) (d - i) (e - i) (f - i)
    unfold α g sampleLeading forwardWeight reverseWeight
    rw [show (r : ℂ) ^ 4 * (1 + r) = (r : ℂ) ^ 3 * (1 + r) * r by ring,
      div_mul_eq_mul_div, mul_assoc, h]
    field_simp
    ring
  have he := ((triplePower_ketNumerator s a b c d e f i).value (evalChain s r) ht).scale α
  rw [← h2]
  simpa only [h1] using he

end LGT.SU3Vertex

end
