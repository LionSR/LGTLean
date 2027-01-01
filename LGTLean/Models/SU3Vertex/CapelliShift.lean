/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TransposeChart

/-!
# Shifting the determinant power in the Capelli identity

A triple derivative at arbitrary excess reduces to its action at
zero excess and one lower-order term. The lower-order term only uses
the sum of the principal two-by-two minors and an Euler operator.
All identities precede any restriction to harmonic polynomials.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

theorem replace_power (s : Bool) (i j : Fin 3) (t : ℕ) (p : Fock) :
    replaceLeg s i j (triple s ^ t * p) = triple s ^ t *
      (replaceLeg s i j p + if j = i then (t : Fock) * p else 0) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, replaceLeg_triple, smul_eq_mul, smul_eq_mul,
    nsmul_eq_mul]
  split
  · cases t with
    | zero => simp
    | succ t => rw [Nat.succ_sub_one, pow_succ]; ring
  · ring

/-- Principal two-row minor of the normally ordered replacement operators. -/
def pairMinor (s : Bool) (i j : Fin 3) (p : Fock) :=
  replaceLeg s i i (replaceLeg s j j p) - replaceLeg s j i (replaceLeg s i j p) +
    replaceLeg s j j p

/-- Sum of all lower-order terms after dividing by the excess. -/
def lowerCapelli (s : Bool) (t : ℕ) (p : Fock) :=
  pairMinor s 0 1 p + pairMinor s 1 2 p + pairMinor s 0 2 p +
    (t + 1 : Fock) * (replaceLeg s 0 0 p + replaceLeg s 1 1 p + replaceLeg s 2 2 p) +
    (t + 1 : Fock) * (t + 2 : Fock) * p

private theorem determinant_six (s : Bool) (p : Fock) :
    triple s * tripleDeriv s p =
      replaceThree s 0 1 2 p + replaceThree s 1 2 0 p + replaceThree s 2 0 1 p -
      replaceThree s 0 2 1 p - replaceThree s 2 1 0 p - replaceThree s 1 0 2 p := by
  rw [triple_mul_tripleDeriv]
  exact alternating_three (fun a b c ↦ replaceThree s a b c p)

/-- **Shift formula** for the unpaired triples, including excess zero. -/
theorem capelli_shift (s : Bool) (t : ℕ) (p : Fock) :
    triple s * tripleDeriv s (triple s ^ t * p) = triple s ^ t *
      (triple s * tripleDeriv s p + (t : Fock) * lowerCapelli s t p) := by
  have ht (i j : Fin 3) (q : Fock) : replaceLeg s i j (t * q) = t * replaceLeg s i j q := by
    simp [Derivation.leibniz]
  rw [determinant_six, determinant_six]
  simp only [replaceThree_eq, replaceTwo_eq, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false, add_zero, sub_zero, zero_add,
    map_add, map_sub, replace_power, lowerCapelli, pairMinor, ht]
  ring

end LGT.SU3Vertex.LoopChart

end
