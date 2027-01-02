/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TransposeChart

/-!
# Capelli's identity with a power of the determinant

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. For a species `s` let `T` be the determinant of its nine variables `x_{Ic}`
(`triple s`), `D` the determinant of the corresponding derivatives (`tripleDeriv s`), and
`E_JI = ∑_c x_{Jc} ∂_{Ic}` the derivation that replaces the leg `I` by the leg `J`
(`replaceLeg s J I`). By Capelli's identity `T D` is a polynomial in the `E_JI`, and
`E_JI T ^ t = T ^ t (E_JI + t δ_IJ)`. This gives for every polynomial `p` and every `t`

  `T D (T ^ t p) = T ^ t (T D p + t L_t p)`,

  `L_t = ∑_{i<j} M_ij + (t + 1) (E_00 + E_11 + E_22) + (t + 1) (t + 2)`,

where `M_ij = E_ii E_jj - E_ji E_ij + E_jj` (`pairMinor s i j`) is the normally ordered principal
minor of the two legs `i, j`. So the action of `D` at an arbitrary power of `T` is reduced to the
one at power zero and a differential operator of second order. No restriction to harmonic
polynomials is made.

## Main definitions

* `LGT.SU3Vertex.LoopChart.pairMinor`, `LGT.SU3Vertex.LoopChart.lowerCapelli`: the operators `M_ij`
  and `L_t`.

## Main results

* `LGT.SU3Vertex.LoopChart.capelli_shift`: the identity above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- `E_ij (T ^ t p) = T ^ t (E_ij p + t δ_ij p)` for the derivation `E_ij = replaceLeg s i j` and
the determinant `T` of species `s`. -/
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

/-- The operator `E_ii E_jj - E_ji E_ij + E_jj`, with `E_ji = replaceLeg s j i`: for `i ≠ j` the
normally ordered principal minor of the legs `i, j`. -/
def pairMinor (s : Bool) (i j : Fin 3) (p : Fock) :=
  replaceLeg s i i (replaceLeg s j j p) - replaceLeg s j i (replaceLeg s i j p) +
    replaceLeg s j j p

/-- The operator `∑_{i<j} M_ij + (t + 1) (E_00 + E_11 + E_22) + (t + 1) (t + 2)`, with `E_ii` the
number of bosons of species `s` on the leg `i` and `M_ij` the principal minors `pairMinor s i j`. -/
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

/-- **Capelli's identity with a power of the determinant**:
`T D (T ^ t p) = T ^ t (T D p + t L_t p)`, with `T` the determinant of the variables of species `s`,
`D` that of the derivatives, and `L_t` the operator `lowerCapelli s t`. -/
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
