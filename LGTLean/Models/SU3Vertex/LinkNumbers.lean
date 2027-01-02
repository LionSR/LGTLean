/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TwoCycles

/-!
# Number operators on products of links at the identity matrix

The Fock space of a trivalent `SU(3)` vertex is the ring of polynomials in the variables `a(I)_c`,
`b(I)_c` (leg `I`, colour `c`). The links are the pairings `N_{IJ} = ∑ c, a(I)_c b(J)_c`
(`pair false I J`). Setting the variables of one species `s` to the identity matrix
(`identitySpecies s`) turns each link into a single variable of the other species: `N_{IJ}`
becomes `b(J)_I` for `s = false` and `a(I)_J` for `s = true` (`linkMode s I J`).

So the product of the six links `N_{IJ}`, `I ≠ J`, with powers `ℓ_{IJ}` becomes a monomial, and it
satisfies Euler's identity

  `x ∂_x p = ℓ_{IJ} p`   for the variable `x` of the link `N_{IJ}`.

The predicate `CountsMode p x n` states `x ∂_x p = n p`. It is stable under products and under
derivatives in other variables, and it holds also for vanishing powers. For three distinct
variables it gives the value of `x y z ∂_x ∂_y ∂_z p` under any evaluation.

## Main definitions

* `LGT.SU3Vertex.linkMode` — the variable of a link.
* `LGT.SU3Vertex.CountsMode` — Euler's identity `x ∂_x p = n p`.
* `LGT.SU3Vertex.sixLinks` — the product of the six links with given powers.

## Main results

* `LGT.SU3Vertex.counts_linkMode` — Euler's identity for the product of links.
* `LGT.SU3Vertex.CountsMode.eval_three` — three derivatives under an evaluation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The variable that the link `N_{IJ}` becomes when the species `s` is set to the identity
matrix: `b(J)_I` for `s = false`, `a(I)_J` for `s = true`. -/
def linkMode (s : Bool) (I J : Fin 3) : Mode :=
  if s then (false, I, J) else (true, J, I)

/-- Setting the species `s` to the identity matrix maps the link `N_{IJ}` to the variable
`linkMode s I J`. -/
theorem identitySpecies_pair (s : Bool) (I J : Fin 3) :
    identitySpecies s (pair false I J) = X (linkMode s I J) := by
  cases s <;> simp [pair, identitySpecies, linkMode, ite_mul, mul_ite]

theorem linkMode_eq (s : Bool) (I J K L : Fin 3) :
    linkMode s I J = linkMode s K L ↔ I = K ∧ J = L := by
  cases s <;> simp [linkMode, and_comm]

/-- Euler's identity `x ∂_x p = n p`: the polynomial `p` is homogeneous of degree `n` in the
variable `x` with index `m`. -/
def CountsMode (p : Fock) (m : Mode) (n : ℕ) : Prop :=
  X m * pderiv m p = (n : Fock) * p

namespace CountsMode

variable {p q : Fock} {m l : Mode} {n k : ℕ}

/-- The degrees of two factors in a variable add. -/
theorem mul (hp : CountsMode p m n) (hq : CountsMode q m k) :
    CountsMode (p * q) m (n + k) := by
  unfold CountsMode at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (X m) p,
    mul_left_comm (X m) q, hp, hq, Nat.cast_add]
  ring

/-- The power `y^n` of a variable has degree `n` in `y` and degree `0` in every other variable. -/
theorem var_pow (m l : Mode) (n : ℕ) :
    CountsMode (X l ^ n) m (if m = l then n else 0) := by
  unfold CountsMode
  rw [pderiv_pow, pderiv_X_eq]
  split
  next h =>
    subst l
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ, mul_one]
      ac_rfl
  · simp

/-- A derivative in another variable does not change the degree in `x`. -/
theorem deriv (hp : CountsMode p m n) (h : m ≠ l) : CountsMode (pderiv l p) m n := by
  have he := congrArg (pderiv l) hp
  rw [Derivation.leibniz, pderiv_X_eq, ite_eq_right h.symm, smul_zero, add_zero,
    pderiv_comm, Derivation.leibniz _ (n : Fock), Derivation.map_natCast, smul_zero, add_zero] at he
  exact he

/-- Euler's identity under an algebra homomorphism `E` to `ℂ`: `E(x) E(∂_x p) = n E(p)`. -/
theorem eval (hp : CountsMode p m n) (E : Fock →ₐ[ℂ] ℂ) :
    E (X m) * E (pderiv m p) = (n : ℂ) * E p := by
  simpa only [map_mul, map_natCast] using congrArg E hp

/-- For three distinct variables with degrees `a, b, c` in `p`,
`E(z) E(y) E(x) E(∂_x ∂_y ∂_z p) = a b c E(p)` under an algebra homomorphism `E` to `ℂ`. -/
theorem eval_three {m₁ m₂ m₃ : Mode} {a b c : ℕ}
    (h₁ : CountsMode p m₁ a) (h₂ : CountsMode p m₂ b) (h₃ : CountsMode p m₃ c)
    (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h23 : m₂ ≠ m₃) (E : Fock →ₐ[ℂ] ℂ) :
    E (X m₃) * (E (X m₂) * (E (X m₁) * E (pderiv m₁ (pderiv m₂ (pderiv m₃ p))))) =
      (a : ℂ) * b * c * E p := by
  rw [((h₁.deriv h13).deriv h12).eval, mul_left_comm (E (X m₂)) (a : ℂ),
    (h₂.deriv h23).eval, mul_left_comm (E (X m₃)) (a : ℂ),
    mul_left_comm (E (X m₃)) (b : ℂ), h₃.eval]
  ac_rfl

end CountsMode

/-- The product `N₀₁^a N₁₂^b N₂₀^c N₁₀^d N₂₁^e N₀₂^f` of the six links between different legs. -/
def sixLinks (a b c d e f : ℕ) := ketProduct (quanta a b c d e f) false 0

/-- With the species `s` set to the identity matrix, the product of links has in the variable of
`N_{IJ}` the degree of `N_{IJ}` in the product. -/
theorem counts_linkMode (s : Bool) (a b c d e f : ℕ) (I J : Fin 3) :
    CountsMode (identitySpecies s (sixLinks a b c d e f)) (linkMode s I J)
      (quanta a b c d e f I J) := by
  have h (U V : Fin 3) (n : ℕ) :=
    CountsMode.var_pow (linkMode s I J) (linkMode s U V) n
  have he := (h 0 1 a).mul ((h 1 2 b).mul ((h 2 0 c).mul ((h 1 0 d).mul
    ((h 2 1 e).mul (h 0 2 f)))))
  have hg : identitySpecies s (sixLinks a b c d e f) =
      X (linkMode s 0 1) ^ a * (X (linkMode s 1 2) ^ b * (X (linkMode s 2 0) ^ c *
        (X (linkMode s 1 0) ^ d * (X (linkMode s 2 1) ^ e * X (linkMode s 0 2) ^ f)))) := by
    simp [sixLinks, ketProduct, quanta, identitySpecies_pair]
  rw [hg]
  simp only [linkMode_eq] at he
  fin_cases I <;> fin_cases J <;> simpa [quanta] using he

end LGT.SU3Vertex

end
