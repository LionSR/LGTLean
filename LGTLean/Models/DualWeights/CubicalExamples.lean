/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalLowerBound

/-!
# Cubical surfaces for which the bounds by the area are equalities

Setting: choose a subset `h` of the unit cubes of the torus `(ℤ/L)³` (`Region L`). A plaquette is
*active* if exactly one of the two cubes next to it is chosen; the active plaquettes, oriented
from the chosen to the other cube, form the boundary surface of `h`. Its weight is the integral
`W(h) = ∫ ∏_p tr U_p^{±1} dU` over `SU(N)`-valued link variables with the normalized Haar measure,
the product running over the active plaquettes with their orientations. With `A` active
plaquettes, of which never more than two meet at a link, the general bounds are
`N^{-4A/3} ≤ W(h) ≤ N^{-2A/3}`.

For every even `L` and every `N ≥ 2` this file gives two sets of cubes, periodic with period two:

* `hexagons`: the cubes with at most one odd coordinate. Here `A = 3 L³/2` and
  `W = N^{-2 L³} = N^{-4A/3}`, so the lower bound is attained. At every site the active plaquettes
  form one hexagon around it.
* `isolatedCubes`: the cubes with no odd coordinate, which do not touch. Here `A = 3 L³/4` and
  `W = N^{-L³/2} = N^{-2A/3}`, so the upper bound is attained.

*Idea of the proof.* If at most two active plaquettes meet at every link, the integral over the
links has a single term, and `W` is a power of `N` whose exponent is found by counting at the
eight sites of one period.

## Main definitions

* `LGT.DualWeights.Cubical.hexagons`, `LGT.DualWeights.Cubical.isolatedCubes`

## Main results

* `LGT.DualWeights.Cubical.weight_hexagons`, `LGT.DualWeights.Cubical.weight_isolatedCubes`
-/

open Finset

namespace LGT.DualWeights.Cubical

variable {L N : ℕ} [NeZero L]

private def majority (v : TorusSite 3 2) : Bool :=
  decide ((v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 1 = 0 ∧ v 2 = 0))

private def parity (hL : 2 ∣ L) (v : TorusSite 3 L) : TorusSite 3 2 :=
  fun a ↦ ZMod.castHom hL (ZMod 2) (v a)

private def evenCube (v : TorusSite 3 2) : Bool := decide (v = 0)

/-- The cubes with three even coordinates, one in every block of `2 × 2 × 2` cubes. -/
def isolatedCubes (hL : 2 ∣ L) : Region L := evenCube ∘ parity hL

/-- The cubes with at most one odd coordinate, a set of period two. -/
def hexagons (hL : 2 ∣ L) : Region L := majority ∘ parity hL

omit [NeZero L] in
private theorem parity_sub (hL : 2 ∣ L) (v : TorusSite 3 L) (a : Fin 3) :
    parity hL (v - torusUnit a) = parity hL v - torusUnit a := by
  funext i
  simp only [parity, Pi.sub_apply, map_sub]
  by_cases hi : i = a
  · subst i; simp only [torusUnit, Pi.single_eq_same, map_one]
  · simp only [torusUnit, Pi.single_eq_of_ne hi, map_zero]

omit [NeZero L] in
private theorem atSite_parity (hL : 2 ∣ L) (b : Region 2) (v : TorusSite 3 L) :
    atSite (b ∘ parity hL) v = atSite b (parity hL v) := by
  simp only [atSite, Function.comp_apply, parity_sub]

private def uniform (b : Region 2) (k a : ℕ) :=
  ∀ v, firstLoops (atSite b v) = k ∧ incidence (atSite b v) = a ∧
    ∀ j : Fin 3, singular (pattern (sectors (atSite b v) (j, false))) = 0

private instance (b : Region 2) (k a : ℕ) : Decidable (uniform b k a) := by
  unfold uniform
  infer_instance

private theorem card_sites (L : ℕ) [NeZero L] : Fintype.card (TorusSite 3 L) = L ^ 3 := by
  simp [TorusSite, ZMod.card]

private theorem periodic_counts (hL : 2 ∣ L) {b : Region 2} {k a : ℕ} (hu : uniform b k a) :
    let h := b ∘ parity hL
    4 * area h = L ^ 3 * a ∧ firstPower h = L ^ 3 * k ∧ singularLinks h = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_incidence]
    simp only [atSite_parity, (hu _).2.1, sum_const, card_univ, card_sites, smul_eq_mul]
  · simp only [firstPower, atSite_parity, (hu _).1, sum_const, card_univ, card_sites, smul_eq_mul]
  · exact sum_eq_zero fun e _ ↦ by rw [ringColors, atSite_parity]; exact (hu _).2.2 _

/-- If no four active plaquettes meet at a link, then `W(h) = N^{firstPower h - normalPower h}`,
for `N ≥ 2`. -/
theorem weight_regular (hN : 2 ≤ N) (h : Region L) (hs : singularLinks h = 0) :
    (N : ℂ) ^ normalPower h * weight N (boundary h true) (boundary h false) =
      (N : ℂ) ^ firstPower h := by
  rw [boundary_formula hN, Fintype.sum_eq_single (fun _ ↦ false)]
  · exact channelWeight_first hN h
  intro s hne
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  have hz : coefficient N (pattern (ringColors h e)) (s e) = 0 := by
    have ht : s e = true := by simpa using he
    have he' := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp
      (show ∑ e, singular (pattern (ringColors h e)) = 0 from hs) e (mem_univ _)
    rw [ht]
    cases hh : pattern (ringColors h e) <;> simp [hh, singular, pairs, coefficient] at he' ⊢
  rw [channelWeight, prod_eq_zero (mem_univ e) hz, zero_mul, zero_div]

private theorem regular_exponent (hN : 2 ≤ N) (h : Region L) (hs : singularLinks h = 0)
    {m : ℕ} (he : normalPower h = firstPower h + m) :
    (N : ℂ) ^ m * weight N (boundary h true) (boundary h false) = 1 := by
  have hw := weight_regular hN h hs
  rw [he, pow_add, mul_assoc] at hw
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  exact (mul_left_cancel₀ (pow_ne_zero _ hn)) (hw.trans (mul_one _).symm)

private theorem hexagon_counts (hL : 2 ∣ L) :
    4 * area (hexagons hL) = L ^ 3 * 6 ∧ firstPower (hexagons hL) = L ^ 3 * 7 ∧
      singularLinks (hexagons hL) = 0 :=
  periodic_counts hL (by decide +kernel : uniform majority 7 6)

/-- The surface of `hexagons` has `3 L³ / 2` plaquettes. -/
theorem area_hexagons (hL : 2 ∣ L) : 2 * area (hexagons hL) = 3 * L ^ 3 := by
  have := (hexagon_counts hL).1
  omega

/-- **The lower bound by the area is attained** for every even `L`: the surface of `hexagons`, of
area `A = 3 L³ / 2`, has the weight `N^{-2 L³} = N^{-4A/3}`. -/
theorem weight_hexagons (hN : 2 ≤ N) (hL : 2 ∣ L) :
    (N : ℂ) ^ (2 * L ^ 3) *
      weight N (boundary (hexagons hL) true) (boundary (hexagons hL) false) = 1 := by
  obtain ⟨ha, hp, hs⟩ := hexagon_counts hL
  apply regular_exponent hN _ hs
  have := normalPower_add (hexagons hL)
  rw [card_sites] at this
  omega

/-- The surface of `isolatedCubes` has `3 L³ / 4` plaquettes, its colour sums give `N^{10 L³}`,
and no four plaquettes meet at a link. -/
theorem isolated_counts (hL : 2 ∣ L) :
    4 * area (isolatedCubes hL) = L ^ 3 * 3 ∧ firstPower (isolatedCubes hL) = L ^ 3 * 10 ∧
      singularLinks (isolatedCubes hL) = 0 :=
  periodic_counts hL (by decide +kernel : uniform evenCube 10 3)

/-- **The upper bound by the area is attained** for every even `L`: the surface of
`isolatedCubes`, of area `A = 3 L³ / 4`, has the weight `N^{-L³/2} = N^{-2A/3}`. -/
theorem weight_isolatedCubes (hN : 2 ≤ N) (hL : 2 ∣ L) :
    (N : ℂ) ^ (L ^ 3 / 2) *
      weight N (boundary (isolatedCubes hL) true) (boundary (isolatedCubes hL) false) = 1 := by
  obtain ⟨ha, hp, hs⟩ := isolated_counts hL
  apply regular_exponent hN _ hs
  have := normalPower_add (isolatedCubes hL)
  rw [card_sites] at this
  omega

end LGT.DualWeights.Cubical
