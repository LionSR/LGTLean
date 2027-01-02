/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# The five-term action of `T_A T_A†` and `T_B T_B†` on the naive kets

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. The product of the three entries of `x` is written `V(x) = x 0 * x 1 * x 2`
(`volume x`).

The seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), is `C_T = (T_A T_B)† T_A T_B`, with
`T_A`, `T_B` the determinants of the irreducible annihilation operators of the two species. Its
nonzero spectrum is determined by the operators `T_A T_A†` on kets with `t` unpaired determinants
and `T_B T_B†` on kets with `t + 1` of them (`block s`, `height s t`). This file proves, for both
species `s`, in the Fock space itself,

  `D T_s T_s† |x, y⟩ = d |x, y⟩ + p |x - 1, y + 1⟩ - V(x) V(x - 1) |x - 2, y + 2⟩`
  `                          + q |x + 1, y - 1⟩ - V(y) V(y - 1) |x + 2, y - 2⟩`,

where all kets have `height s t` unpaired determinants, `D` (`denominator`) is the product of the
three leg factors, and `d = center s x y t`, `p = firstEntry s x y t`, `q = firstEntry s y x t` are
explicit integers. The formula holds for all `x`, `y`: a ket with a truncated subtraction has the
coefficient zero.

Both sides are harmonic polynomials with the same number of unpaired determinants, and the
substitution `chart`, which is injective on them, maps them to the same polynomial in the six link
variables.

## Main definitions

* `LGT.SU3Vertex.LoopChart.fiveKets`: the right side.

## Main results

* `LGT.SU3Vertex.LoopChart.block_action`: the formula.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

/-- The combination of five naive kets on the right side of `block_action`: the ket with link
numbers `x`, `y`, and those with one or two circuits replaced by the reverse one, in either
direction. -/
def fiveKets :=
  let v := fun a b ↦ ket (triangle a b) false (height s t)
  (center s x y t : ℂ) • v x y +
    ((firstEntry s x y t : ℂ) • v (x - 1) (y + 1) -
      (secondSize x : ℂ) • v (x - 1 - 1) (y + 1 + 1)) +
    ((firstEntry s y x t : ℂ) • v (x + 1) (y - 1) -
      (secondSize y : ℂ) • v (x + 1 + 1) (y - 1 - 1))

/-- A subspace that contains all naive kets with `height s t` unpaired determinants of species `a`
contains the five-term combination. -/
theorem fiveKets_mem {S : Submodule ℂ Fock}
    (h : ∀ a b, ket (triangle a b) false (height s t) ∈ S) : fiveKets s x y t ∈ S :=
  add_mem (add_mem (S.smul_mem _ (h _ _))
    (sub_mem (S.smul_mem _ (h _ _)) (S.smul_mem _ (h _ _))))
    (sub_mem (S.smul_mem _ (h _ _)) (S.smul_mem _ (h _ _)))

theorem chart_smul (c : ℂ) (p : Fock) : chart (c • p) = C c * chart p := by
  rw [map_smul, smul_eq_C_mul]

/-- The image of the five-term combination under the chart, in terms of the monomial `word x y`. -/
theorem chart_fiveKets :
    chart (fiveKets s x y t) =
      five (center s x y t) (adjacent s x y t) (adjacent s y x t) (word x y) := by
  simp only [fiveKets, map_add, map_sub, chart_smul, chart_word, firstEntry, secondSize,
    map_mul, five, word_shift, word_shift_rev, shift_C, mul_assoc]

/-- The operator `T_s T_s†` maps a ket with `t` or `t + 1` unpaired determinants to a polynomial of
the form `T_a ^ t * F(N)` with the same exponent. -/
theorem block_pair :
    block s (ket (triangle x y) false (height s t)) ∈ pairFunctions false (height s t) := by
  cases s <;>
    simp only [height, Bool.false_eq_true, ite_true, ite_false, block, LinearMap.comp_apply]
  · rw [create_same, tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _)]
    exact tripleDeriv_mem_of_succ (ket_pair _ _ _)
  · rw [create_other, tripleAnnihilate_eq _
      (add_mem (ket_mem_harmonic _ _ _) (ket_mem_harmonic _ _ _))]
    exact tripleDeriv_mem_pairFunctions (s := false) (k := t)
      (add_mem (ket_pair _ _ _) (ket_pair _ _ _))

/-- The operators `T_s T_s†` preserve the harmonic polynomials. -/
theorem block_harmonic {p : Fock} (hp : p ∈ harmonic) : block s p ∈ harmonic := by
  rw [block, LinearMap.comp_apply]
  exact tripleAnnihilate_mem_harmonic s (tripleCreate_mem_harmonic s hp)

/-- **The five-term action of `T_s T_s†`** on the naive kets with unpaired determinants of species
`a`, multiplied by the product of the three leg factors. The two operators determine the nonzero
spectrum of the seventh Casimir operator of arXiv:2407.19181v2, Eq. (67). -/
theorem block_action :
    (denominator s x y t : ℂ) • block s (ket (triangle x y) false (height s t)) =
      fiveKets s x y t := by
  apply chart_injective ((pairFunctions false _).smul_mem _ (block_pair s x y t))
    (fiveKets_mem _ _ _ _ fun _ _ ↦ ket_pair _ _ _)
    (harmonic.smul_mem _ (block_harmonic _ (ket_mem_harmonic _ _ _)))
    (fiveKets_mem _ _ _ _ fun _ _ ↦ ket_mem_harmonic _ _ _)
  rw [chart_smul, block_chart, chart_fiveKets]

end LGT.SU3Vertex.LoopChart

end
