/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.LoopFactors

/-!
# The operators `T_A T_A†` and `T_B T_B†` in the link variables

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. The chart `chart` maps `Fock` to the polynomials in nine variables `X_IJ`
(`PairPoly`). It sets the matrix of the species `a` to the identity, so that `N_IJ` becomes `X_IJ`
and `T_a` becomes `1`, and then sets the three diagonal variables `X_II` to zero; the last step
alone is `off`. It is injective on the harmonic polynomials of the form `T_a ^ t * F(N)` with `t`
fixed. It maps `|x, y; t⟩` to the monomial `word x y`.

The seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` of the vertex has the same nonzero spectrum
as a product of the two operators `T_A T_A†` on kets with `t` unpaired determinants and `T_B T_B†`
on kets with `t + 1` of them (`block false`, `block true`), where `T_A†`, `T_B†` are the
determinants of the irreducible creation operators (`tripleCreate`). The operator `shift s` replaces
a circuit of orientation `s` by the reverse one. This file proves that the chart maps
`D T_s T_s† |x, y; ·⟩` to

  `d W + l shift false W - shift false (shift false W)`
  `    + u shift true W - shift true (shift true W)`,

where `W = word x y` and `D = r_0 r_1 r_2` is the product of the leg factors
`r_i = t + 2 + ∑_{k ≠ i} (x k + y k)` for `T_A T_A†`, and `t + 3` in place of `t + 2` for
`T_B T_B†`. The coefficients `d` (`center`) and `l`, `u` (`adjacent`) are polynomials with integer
coefficients in `x`, `y`, `t`, defined here in any commutative ring.

## Main definitions

* `LGT.SU3Vertex.LoopChart.block`: the operator `T_s T_s†`.
* `LGT.SU3Vertex.LoopChart.rates`, `LGT.SU3Vertex.LoopChart.denominator`: the leg factors and their
  product.
* `LGT.SU3Vertex.LoopChart.center`, `LGT.SU3Vertex.LoopChart.adjacent`,
  `LGT.SU3Vertex.LoopChart.firstEntry`, `LGT.SU3Vertex.LoopChart.secondSize`: the coefficients.

## Main results

* `LGT.SU3Vertex.LoopChart.block_chart`: the action of both operators in the link variables.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The number of unpaired determinants of species `a` in the kets on which `T_s T_s†` is
considered: `t` for `s = false`, and `t + 1` for `s = true`. -/
def height (s : Bool) (t : ℕ) := if s then t + 1 else t

/-- The operator `T_s T_s†`: the determinant of irreducible creation operators of species `s`
followed by that of the annihilation operators. -/
def block (s : Bool) := tripleAnnihilate s ∘ₗ tripleCreate s

section Coefficients

variable {R : Type*} [CommRing R] (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

/-- The leg factors `t + 2 + ∑_{k ≠ i} (x k + y k)` for `s = false`, and
`t + 3 + ∑_{k ≠ i} (x k + y k)` for `s = true`. They are the numbers of bosons plus one on each leg
of the vectors on which the annihilation operator acts in `T_s T_s†`. -/
def rates : Fin 3 → R :=
  factors (counts x) (counts y) ((t : R) + if s then 2 else 1)

theorem rates_symm : rates s x y t = (rates s y x t : Fin 3 → R) := factors_symm _ _ _

/-- The product of the three leg factors, which clears the denominators of `T_s T_s†` on the kets
with link numbers `x`, `y`. -/
def denominator : R := volume (rates s x y t)

/-- The diagonal entry of `denominator s x y t` times `T_s T_s†` on the ket with link numbers `x`,
`y`. -/
def center : R :=
  if s then passiveCenter (rates s x y t) (counts x) (counts y)
  else activeCenter (rates s x y t) (counts x) (counts y) ((t : R) + 1)

/-- The coefficient of the replacement of one circuit `0 → 1 → 2 → 0` by the reverse one in
`denominator s x y t` times `T_s T_s†`, without the factor `x 0 * x 1 * x 2`. -/
def adjacent : R :=
  if s then passiveNear (rates s x y t) (counts x) (counts y)
  else activeNear (rates s x y t) (counts x) (counts y) ((t : R) + 1)

/-- The coefficient `adjacent s x y t * (x 0 * x 1 * x 2)` of the ket with link numbers `x - 1`,
`y + 1` in `denominator s x y t` times the image under `T_s T_s†` of the ket with link numbers `x`,
`y`. -/
def firstEntry : R := adjacent s x y t * volume (counts x)

/-- The product of `x 0 * x 1 * x 2` and of the same product for `x - 1`. Its negative is the
coefficient of the ket with two circuits replaced, for both species. -/
def secondSize (x : Fin 3 → ℕ) : R := volume (counts x) * volume (counts (x - 1))

end Coefficients

variable (x y : Fin 3 → ℕ)
variable (t : ℕ)

/-- The action of `T_A T_A†` on a ket with `t` unpaired determinants, in the link variables,
multiplied by the product of the leg factors. -/
theorem active_ket :
    C (denominator false x y t) *
        chart (block false (ket (triangle x y) false t)) =
      five (center false x y t) (adjacent false x y t) (adjacent false y x t) (word x y) := by
  obtain ⟨F, h, hF, hw⟩ := harmonic_word x y (t + 1)
  have g := word_powers x y
  rw [← hw] at g
  have he := h.active_value g
  rw [hF, hw, H, legFactor_eq, Nat.cast_succ] at he
  rw [block, LinearMap.comp_apply, create_same, tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _),
    denominator, volume, center, adjacent, adjacent, rates_symm false y]
  simp only [rates, Bool.false_eq_true, ite_false]
  exact he

/-- The action of `T_B` on a ket with `t` unpaired determinants of species `a`, in the link
variables and multiplied by the product of the leg factors of the ket: the sum of the terms
`descent`, which remove circuits, for the two orientations. -/
theorem passive_ket_leg :
    C (volume (factors (counts x) (counts y) (t : ℂ))) *
        chart (tripleAnnihilate true (ket (triangle x y) false t)) =
      descent false (factors (counts x) (counts y) (t : ℂ)) (counts x) (counts y) (word x y) +
      descent true (factors (counts x) (counts y) (t : ℂ)) (counts y) (counts x) (word x y) := by
  obtain ⟨F, h, hF, hw⟩ := harmonic_word x y t
  have g := word_powers x y
  rw [← hw] at g
  have he := h.passive_value g
  rw [hF, hw, H, legFactor_eq] at he
  rw [volume, tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _)]
  exact he

/-- The action of `T_B T_B†` on a ket with `t + 1` unpaired determinants of species `a`, in the link
variables, multiplied by the product of the leg factors. -/
theorem passive_ket :
    C (denominator true x y t) *
        chart (block true (ket (triangle x y) false (t + 1))) =
      five (center true x y t) (adjacent true x y t) (adjacent true y x t) (word x y) := by
  have hx := passive_ket_leg (x + 1) y t
  have hy := passive_ket_leg x (y + 1) t
  simp only [word_add_left, counts_add_one, factors_left] at hx
  simp only [word_add_right, counts_add_one, factors_right] at hy
  rw [block, LinearMap.comp_apply, create_other, map_add, map_add, mul_add,
    center, adjacent, adjacent, rates_symm true y]
  simp only [denominator, rates, ite_true]
  rw [hx, hy]
  exact (word_powers x y).passive_pair _

/-- **The action of `T_s T_s†` in the link variables**, multiplied by the product of the leg
factors: both operators have the same five-term form, with the coefficients `center` and `adjacent`.
-/
theorem block_chart (s : Bool) :
    C (denominator s x y t) *
        chart (block s (ket (triangle x y) false (height s t))) =
      five (center s x y t) (adjacent s x y t) (adjacent s y x t) (word x y) := by
  cases s <;> simp only [height, Bool.false_eq_true, ite_true, ite_false]
  · exact active_ket x y t
  · exact passive_ket x y t

end LGT.SU3Vertex.LoopChart

end
