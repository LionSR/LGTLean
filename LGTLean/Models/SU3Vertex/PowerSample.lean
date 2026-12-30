/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingCycles
import LGTLean.Models.SU3Vertex.WindowSamples

/-!
# Degree nine in the triple power, with an explicit top coefficient

The sample multiplied by the fourth power of the evaluation point has just
three monomials in that point in its top coefficient. Their degrees are
three, four and five, corresponding to offsets minus one, zero and one.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

theorem bareKet_column (s : Bool) (t a b c d e f i : ℕ) :
    bareKet s (columnPowers t a b c d e f i) =
      triple s ^ t * sixLinks (a + i) (b + i) (c + i) (d - i) (e - i) (f - i) := by
  simp [bareKet, columnPowers, links, sixLinks, ketProduct]
  ac_rfl

theorem legSize_affine (t a b c d e f i : ℕ) (I : Fin 3) :
    legSize (columnPowers t a b c d e f i) I =
      t + legSize (columnPowers 0 a b c d e f i) I := by
  fin_cases I <;> simp [legSize, columnPowers, add_comm]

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

def forwardWeight (a b c i : ℕ) : ℂ :=
  ((a + i : ℕ) : ℂ) * ((b + i : ℕ) : ℂ) * ((c + i : ℕ) : ℂ)

def reverseWeight (d e f i : ℕ) : ℂ :=
  ((d - i : ℕ) : ℂ) * ((e - i : ℕ) : ℂ) * ((f - i : ℕ) : ℂ)

/-- Three coefficients of the leading action encoded by one evaluation. -/
def sampleLeading (x y r : ℂ) : ℂ := x * r ^ 3 + (x + y) * r ^ 4 + y * r ^ 5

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
