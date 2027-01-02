/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalStar
import LGTLean.Models.DualWeights.TwoPairHaar

/-!
# The integral over a link of a cubical surface

Setting: choose a subset `h` of the unit cubes of the torus `(ℤ/L)³` (`Region L`). A plaquette is
*active* if exactly one of the two cubes next to it is chosen; the active plaquettes, oriented
from the chosen to the other cube, form the boundary surface of `h`. Around a link there are four
plaquettes, of which none, two or four are active (`Pattern`). For each active plaquette the
product of traces contains a matrix entry of the link variable `U ∈ SU(N)` or a conjugate entry,
alternating around the link.

The file computes the Haar integral of this product as a sum over two channels of products of one
tensor for each end of the link:

`∫ ∏_i U^{(*)}_{x_i y_i} dU = ∑_s c_s T_s(x) T_s(y)`.

With `A` the pairing of neighbouring plaquettes around the chosen cubes and `B` the other pairing,
as products of Kronecker deltas, the tensors are `T_first = A` and `T_second = N B - A`, and the
coefficients are

* `1` and `1/N` in the first channel if zero or two plaquettes are active;
* `1/N²` in the first and `1/(N² (N² - 1))` in the second channel if all four are active.

All coefficients are nonnegative, and both ends of a link see the same pairing.

## Main definitions

* `LGT.DualWeights.Cubical.coefficient`, `LGT.DualWeights.Cubical.endTensor`,
  `LGT.DualWeights.Cubical.linkTensor`, `LGT.DualWeights.Cubical.strands`

## Main results

* `LGT.DualWeights.Cubical.integral_strands`
-/

open MeasureTheory Finset LGT.LoopPolynomial
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {N : ℕ}

/-- The coefficients `c_s` of the two channels, `false` for the first. They are `1`, `1/N` and
`1/N²` in the first channel for zero, two and four active plaquettes, and `1/(N² (N² - 1))` in the
second channel for four; the second channel does not occur otherwise. -/
def coefficient (N : ℕ) : Pattern → Bool → ℂ
  | .empty, false => 1
  | .pair _ _, false => (N : ℂ)⁻¹
  | .four _, false => ((N : ℂ) ^ 2)⁻¹
  | .four _, true => ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2 - 1)⁻¹
  | _, true => 0

theorem coefficient_first_pos (hN : 2 ≤ N) (p : Pattern) : 0 < coefficient N p false := by
  have hn : 0 < (N : ℂ) := by exact_mod_cast (show 0 < N by omega)
  cases p <;> simp only [coefficient] <;> positivity

theorem coefficient_nonneg (hN : 2 ≤ N) (p : Pattern) (s : Bool) :
    0 ≤ coefficient N p s := by
  cases s
  · exact (coefficient_first_pos hN p).le
  have hn : 0 < (N : ℂ) := by exact_mod_cast (show 0 < N by omega)
  have hn' : 0 < (N : ℂ) ^ 2 - 1 := sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith))
  cases p <;> simp only [coefficient] <;> positivity

/-- The tensor `T_s` at one end of a link, as a function of the colours `x` of the four
plaquettes. -/
def endTensor (p : Pattern) (s : Bool) (x : Fin 4 → Fin N) : ℂ :=
  LoopPolynomial.value x ((choices id p).choose s)

theorem endTensor_comp {T : Type} (p : Pattern) (s : Bool) (x : T → Fin N) (u : Fin 4 → T) :
    endTensor p s (x ∘ u) = LoopPolynomial.value x ((choices u p).choose s) := by
  cases p with
  | four b => cases b <;> cases s <;> rfl
  | _ => cases s <;> rfl

/-- The sum over the two channels, `∑_s c_s T_s(x) T_s(y)`. -/
def linkTensor (p : Pattern) (x y : Fin 4 → Fin N) : ℂ :=
  ∑ s, coefficient N p s * (endTensor p s x * endTensor p s y)

private theorem pair_eq (hN : 2 ≤ N) (x y : Fin 4 → Fin N) (i j : Fin 4) :
    (∫ U, entry U (x i) (y i) * (starRingEnd ℂ) (entry U (x j) (y j)) ∂haar N) =
      linkTensor (.pair i j) x y := by
  simp [integral_entry_mul_conj hN, linkTensor, coefficient, endTensor, LoopPolynomial.value,
    Choices.choose, choices, matchingValue, delta, ← ite_and, and_comm]

private theorem pair_rev (hN : 2 ≤ N) (x y : Fin 4 → Fin N) (i j : Fin 4) :
    (∫ U, (starRingEnd ℂ) (entry U (x i) (y i)) * entry U (x j) (y j) ∂haar N) =
      linkTensor (.pair i j) x y := by
  simp_rw [mul_comm ((starRingEnd ℂ) _), pair_eq hN x y j i]
  simp [linkTensor, coefficient, endTensor, LoopPolynomial.value, Choices.choose, choices,
    matchingValue, delta, eq_comm]

private theorem delta_flip (a b : Fin N) : colorDelta a b = colorDelta b a := by
  simp [colorDelta, eq_comm]

private theorem regroup (n A B A' B' : ℂ) :
    (A * A' + (n * B - A) * (n * B' - A') / (n ^ 2 - 1)) / n ^ 2 =
      (n ^ 2)⁻¹ * (n ^ 2 - 1)⁻¹ * ((n * B - A) * (n * B' - A')) +
      (n ^ 2)⁻¹ * (A * A') := by ring

private theorem four_eq (hN : 2 ≤ N) (x y : Fin 4 → Fin N) (b : Bool) :
    (∫ U, entry U (x 0) (y 0) * star (entry U (x 1) (y 1)) *
      entry U (x 2) (y 2) * star (entry U (x 3) (y 3)) ∂haar N) =
      linkTensor (.four b) x y := by
  unfold linkTensor
  rw [Fintype.sum_bool]
  cases b
  · refine Eq.trans ?_ ((integral_two_pairs hN (x 0) (x 2) (x 3) (x 1) (y 0) (y 2) (y 3)
      (y 1)).trans ?_)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp; ring)
    dsimp only
    rw [delta_flip (x 2) (x 1), delta_flip (y 2) (y 1), regroup]
    rfl
  · refine Eq.trans ?_ ((integral_two_pairs hN (x 0) (x 2) (x 1) (x 3) (y 0) (y 2) (y 1)
      (y 3)).trans ?_)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp; ring)
    dsimp only
    rw [delta_flip (x 2) (x 1), delta_flip (y 2) (y 1), regroup]
    rfl

private theorem four_rev (hN : 2 ≤ N) (x y : Fin 4 → Fin N) (b : Bool) :
    (∫ U, star (entry U (x 0) (y 0)) * entry U (x 1) (y 1) *
      star (entry U (x 2) (y 2)) * entry U (x 3) (y 3) ∂haar N) =
      linkTensor (.four b) x y := by
  have h := congrArg (starRingEnd ℂ) (four_eq hN x y b)
  rw [← integral_conj] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      simp only [Complex.star_def, map_mul, Complex.conj_conj])
  have hd (i j : Fin N) : (starRingEnd ℂ) (if i = j then 1 else 0) =
      if i = j then 1 else 0 := by split <;> simp
  cases b <;> simp only [linkTensor, Fintype.sum_bool, coefficient, endTensor, choices,
    Choices.choose, LoopPolynomial.value, matchingValue, delta, map_add, map_mul,
    map_pow, map_inv₀, map_natCast, map_sub, map_one, hd]

/-- The factor of one plaquette in the product at a link: the entry `U_{ij}` or its conjugate if
the plaquette is active, and `1` otherwise. -/
def strand (active forward : Bool) (U : SU N) (i j : Fin N) : ℂ :=
  if active then if forward then entry U i j else star (entry U i j) else 1

/-- The product of the factors of the four plaquettes around a link, for the marks `r` of the
cubes. The bit `orientation` decides which of the transitions between cubes carry `U` and which
the conjugate. -/
def strands (r : Fin 4 → Bool) (orientation : Bool) (x y : Fin 4 → Fin N) (U : SU N) : ℂ :=
  ∏ i : Fin 4, strand (r i != r (i - 1)) (r i == orientation) U (x i) (y i)

private theorem empty_eq (x y : Fin 4 → Fin N) :
    1 = linkTensor .empty x y := by
  simp [linkTensor, coefficient, endTensor, LoopPolynomial.value, Choices.choose, choices,
    matchingValue, delta]

/-- **The integral over a link**, for `N ≥ 2`: the Haar integral of the product of the entries of
`U` for the four plaquettes around the link equals `∑_s c_s T_s(x) T_s(y)`. -/
theorem integral_strands (hN : 2 ≤ N) (r : Fin 4 → Bool) (orientation : Bool)
    (x y : Fin 4 → Fin N) :
    (∫ U, strands r orientation x y U ∂haar N) = linkTensor (pattern r) x y := by
  have hr : r = ![r 0, r 1, r 2, r 3] := by funext i; fin_cases i <;> rfl
  rw [hr]
  generalize r 0 = a, r 1 = b, r 2 = c, r 3 = d
  simp only [strands, Fin.prod_univ_four, show (0 : Fin 4) - 1 = 3 by rfl,
    show (1 : Fin 4) - 1 = 0 by rfl, show (2 : Fin 4) - 1 = 1 by rfl,
    show (3 : Fin 4) - 1 = 2 by rfl, Matrix.cons_val]
  have h₀ := four_eq hN x y false
  have h₁ := four_rev hN x y false
  have ht := (four_eq hN x y true).symm.trans h₀
  simp only [Complex.star_def] at h₀ h₁
  cases a <;> cases b <;> cases c <;> cases d <;> cases orientation <;>
    simp [strand, pattern, pair_eq hN x y, pair_rev hN x y, ← empty_eq, h₀, h₁, ht]

end LGT.DualWeights.Cubical
