/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LinkNumbers

/-!
# The leading term of the seventh Casimir operator for a large number of determinants

For a number `r` let `ev_r` (`evalChain s r`) be the evaluation at a point where the species `s` is
the identity matrix and `a(I)·b(J)` is `0` for `I = J`, `r` for the link `L†₀₁`, and `1` for the
other five links. It maps a naive ket with the power `u 0` of `L†₀₁` to `r^(u 0)`.

Let `Λ = N₀₁^a N₁₂^b N₂₀^c N₁₀^d N₂₁^e N₀₂^f` (`sixLinks`) be a product of links
`N_{IJ} = a(I)·b(J)`. For kets with `t` unpaired determinants the operator `T_A T_B` is, after
clearing denominators, a polynomial in `t`, whose top coefficient is the operator
`topTriple s false ∘ topTriple s true` applied to `Λ` (`PowerSample.lean`). This file computes its
evaluation:

  `r · ev_r(topTriple s false (topTriple s true Λ)) = (a b c + r d e f) r^a`.

The two summands come from the two cyclic permutations of the three legs: three derivatives in the
links `N₀₁, N₁₂, N₂₀`, respectively `N₁₀, N₂₁, N₀₂`. The factor `r` on the left makes the formula
valid for `a = 0`. Also `ev_r(T_A T_B) = 1 + r` for the product of the two determinants.

## Main results

* `LGT.SU3Vertex.evalChain_forward`, `LGT.SU3Vertex.evalChain_reverse` — the two cyclic terms.
* `LGT.SU3Vertex.evalChain_top_double` — the leading term.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The evaluation of the variable of the link `N_{IJ}`: `0` for `I = J`, `r` for `N₀₁`, and `1`
otherwise. -/
theorem evalChain_linkMode (s : Bool) (r : ℂ) (I J : Fin 3) :
    evalChain s r (X (linkMode s I J)) =
      if I = J then 0 else if (I, J) = (0, 1) then r else 1 := by
  rw [← identitySpecies_pair, evalChain_identitySpecies, evalChain_pair]

/-- The evaluation of the product of links with powers `a, b, c, d, e, f` is `r^a`. -/
theorem evalChain_sixLinks (s : Bool) (r : ℂ) (a b c d e f : ℕ) :
    evalChain s r (identitySpecies s (sixLinks a b c d e f)) = r ^ a := by
  rw [evalChain_identitySpecies]
  simp [sixLinks, ketProduct, quanta, evalChain_pair]

/-- Three derivatives in the variables of the links `N₀₁, N₁₂, N₂₀`, applied to the product of
links: `r` times the evaluation is `a b c r^a`. -/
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

/-- Three derivatives in the variables of the links `N₁₀, N₂₁, N₀₂`, applied to the product of
links: the evaluation is `d e f r^a`. -/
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

/-- The leading coefficient of `T_A T_B` on a product of links: `r` times its evaluation is
`(a b c + r d e f) r^a`. -/
theorem evalChain_top_double (s : Bool) (r : ℂ) (a b c d e f : ℕ) :
    r * evalChain s r (topTriple s false (topTriple s true (sixLinks a b c d e f))) =
      ((a : ℂ) * b * c + r * d * e * f) * r ^ a := by
  rw [← evalChain_identitySpecies, identitySpecies_top_double, map_add, mul_add]
  have h1 := evalChain_forward s r a b c d e f
  have h2 := evalChain_reverse s r a b c d e f
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> rw [h1, h2] <;> ring

/-- The evaluation of the product of the two determinants is `1 + r`. -/
theorem evalChain_triples (s : Bool) (r : ℂ) :
    evalChain s r (triple true * triple false) = 1 + r := by
  rw [triple_eq, triple_eq]
  cases s <;> simp [evalChain]
  ring

end LGT.SU3Vertex

end
