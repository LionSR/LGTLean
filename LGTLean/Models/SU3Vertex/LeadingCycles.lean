/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LinkNumbers

/-!
# The leading three-term action on a chain

Multiply the answer by the sample variable to include the case of a missing
forward factor. The two surviving cycles give the products of the three
forward and the three reverse link numbers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

theorem evalChain_linkMode (s : Bool) (r : ℂ) (I J : Fin 3) :
    evalChain s r (X (linkMode s I J)) =
      if I = J then 0 else if (I, J) = (0, 1) then r else 1 := by
  rw [← identitySpecies_pair, evalChain_identitySpecies, evalChain_pair]

theorem evalChain_sixLinks (s : Bool) (r : ℂ) (a b c d e f : ℕ) :
    evalChain s r (identitySpecies s (sixLinks a b c d e f)) = r ^ a := by
  rw [evalChain_identitySpecies]
  simp [sixLinks, ketProduct, quanta, evalChain_pair]

theorem evalChain_forward (s : Bool) (r : ℂ) (a b c d e f : ℕ) :
    r * evalChain s r (cycleDeriv s (if s then forwardPerm else forwardPerm.symm)
      (identitySpecies s (sixLinks a b c d e f))) = (a : ℂ) * b * c * r ^ a := by
  have h := counts_linkMode s a b c d e f
  have h1 := (h 0 1).eval_three (h 1 2) (h 2 0)
    (by simp [linkMode_eq]) (by simp [linkMode_eq]) (by simp [linkMode_eq]) (evalChain s r)
  have h2 := (h 2 0).eval_three (h 0 1) (h 1 2)
    (by simp [linkMode_eq]) (by simp [linkMode_eq]) (by simp [linkMode_eq]) (evalChain s r)
  cases s
  · rw [show (a : ℂ) * b * c = (c : ℂ) * a * b by ac_rfl]
    simpa [evalChain_linkMode, quanta, evalChain_sixLinks] using! h2
  · simpa [evalChain_linkMode, quanta, evalChain_sixLinks] using! h1

theorem evalChain_reverse (s : Bool) (r : ℂ) (a b c d e f : ℕ) :
    evalChain s r (cycleDeriv s (if s then forwardPerm.symm else forwardPerm)
      (identitySpecies s (sixLinks a b c d e f))) = (d : ℂ) * e * f * r ^ a := by
  have h := counts_linkMode s a b c d e f
  have h1 := (h 1 0).eval_three (h 2 1) (h 0 2)
    (by simp [linkMode_eq]) (by simp [linkMode_eq]) (by simp [linkMode_eq]) (evalChain s r)
  have h2 := (h 0 2).eval_three (h 1 0) (h 2 1)
    (by simp [linkMode_eq]) (by simp [linkMode_eq]) (by simp [linkMode_eq]) (evalChain s r)
  cases s
  · simpa [evalChain_linkMode, quanta, evalChain_sixLinks] using! h1
  · rw [show (d : ℂ) * e * f = (f : ℂ) * d * e by ac_rfl]
    simpa [evalChain_linkMode, quanta, evalChain_sixLinks] using! h2

theorem evalChain_top_double (s : Bool) (r : ℂ) (a b c d e f : ℕ) :
    r * evalChain s r (topTriple s false (topTriple s true (sixLinks a b c d e f))) =
      ((a : ℂ) * b * c + r * d * e * f) * r ^ a := by
  rw [← evalChain_identitySpecies, identitySpecies_top_double, map_add, mul_add]
  have h1 := evalChain_forward s r a b c d e f
  have h2 := evalChain_reverse s r a b c d e f
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> rw [h1, h2] <;> ring

theorem evalChain_triples (s : Bool) (r : ℂ) :
    evalChain s r (triple true * triple false) = 1 + r := by
  rw [triple_eq, triple_eq]
  cases s <;> simp [evalChain]
  ring

end LGT.SU3Vertex

end
