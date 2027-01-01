/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TwoCycles

/-!
# Euler identities for projected links

At the identity each link becomes a single variable of the other species.
Track its exponent through derivatives in the other slots. Multiplying back
the removed variables keeps the identities valid for zero link powers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

def linkMode (s : Bool) (I J : Fin 3) : Mode :=
  if s then (false, I, J) else (true, J, I)

theorem identitySpecies_pair (s : Bool) (I J : Fin 3) :
    identitySpecies s (pair false I J) = X (linkMode s I J) := by
  cases s <;> simp [pair, identitySpecies, linkMode, ite_mul, mul_ite]

theorem linkMode_eq (s : Bool) (I J K L : Fin 3) :
    linkMode s I J = linkMode s K L ↔ I = K ∧ J = L := by
  cases s <;> simp [linkMode, and_comm]

/-- Euler identity at a single oscillator. -/
def CountsMode (p : Fock) (m : Mode) (n : ℕ) : Prop :=
  X m * pderiv m p = (n : Fock) * p

namespace CountsMode

variable {p q : Fock} {m l : Mode} {n k : ℕ}

theorem mul (hp : CountsMode p m n) (hq : CountsMode q m k) :
    CountsMode (p * q) m (n + k) := by
  unfold CountsMode at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (X m) p,
    mul_left_comm (X m) q, hp, hq, Nat.cast_add]
  ring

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

theorem deriv (hp : CountsMode p m n) (h : m ≠ l) : CountsMode (pderiv l p) m n := by
  have he := congrArg (pderiv l) hp
  rw [Derivation.leibniz, pderiv_X_eq, ite_eq_right h.symm, smul_zero, add_zero,
    pderiv_comm, Derivation.leibniz _ (n : Fock), Derivation.map_natCast, smul_zero, add_zero] at he
  exact he

theorem eval (hp : CountsMode p m n) (E : Fock →ₐ[ℂ] ℂ) :
    E (X m) * E (pderiv m p) = (n : ℂ) * E p := by
  simpa only [map_mul, map_natCast] using congrArg E hp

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

/-- Product with only the six link powers. -/
def sixLinks (a b c d e f : ℕ) := ketProduct (quanta a b c d e f) false 0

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
