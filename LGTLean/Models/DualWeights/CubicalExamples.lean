/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalLowerBound

/-!
# Periodic families attaining both area exponents

For even extent, choose cubes with at most one odd coordinate. Every vertex of
the interface carries a single hexagon and every link has two strands. Choosing
only the cubes with no odd coordinate gives disjoint cubes and triangles at
all the vertices. Both have area proportional to the lattice volume.
-/

open Finset

namespace LGT.DualWeights.Cubical

variable {L N : ℕ} [NeZero L]

private def majority (v : TorusSite 3 2) : Bool :=
  decide ((v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 1 = 0 ∧ v 2 = 0))

private def parity (hL : 2 ∣ L) (v : TorusSite 3 L) : TorusSite 3 2 :=
  fun a ↦ ZMod.castHom hL (ZMod 2) (v a)

private def evenCube (v : TorusSite 3 2) : Bool := decide (v = 0)

/-- Isolated cubes, one per two-by-two-by-two cell. -/
def isolatedCubes (hL : 2 ∣ L) : Region L := evenCube ∘ parity hL

/-- The period-two region with at most one odd coordinate. -/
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

/-- If no link is singular, the first smoothing is exact. -/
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

/-- Three faces for every two sites. -/
theorem area_hexagons (hL : 2 ∣ L) : 2 * area (hexagons hL) = 3 * L ^ 3 := by
  have := (hexagon_counts hL).1
  omega

/-- **Lower bound equality at every even extent**, with weight `N^(-2 L³)`. -/
theorem weight_hexagons (hN : 2 ≤ N) (hL : 2 ∣ L) :
    (N : ℂ) ^ (2 * L ^ 3) *
      weight N (boundary (hexagons hL) true) (boundary (hexagons hL) false) = 1 := by
  obtain ⟨ha, hp, hs⟩ := hexagon_counts hL
  apply regular_exponent hN _ hs
  have := normalPower_add (hexagons hL)
  rw [card_sites] at this
  omega

/-- Three faces per four sites, and no singular link. -/
theorem isolated_counts (hL : 2 ∣ L) :
    4 * area (isolatedCubes hL) = L ^ 3 * 3 ∧ firstPower (isolatedCubes hL) = L ^ 3 * 10 ∧
      singularLinks (isolatedCubes hL) = 0 :=
  periodic_counts hL (by decide +kernel : uniform evenCube 10 3)

/-- **Upper bound equality at every even extent**, with weight `N^(-L³/2)`. -/
theorem weight_isolatedCubes (hN : 2 ≤ N) (hL : 2 ∣ L) :
    (N : ℂ) ^ (L ^ 3 / 2) *
      weight N (boundary (isolatedCubes hL) true) (boundary (isolatedCubes hL) false) = 1 := by
  obtain ⟨ha, hp, hs⟩ := isolated_counts hL
  apply regular_exponent hN _ hs
  have := normalPower_add (isolatedCubes hL)
  rw [card_sites] at this
  omega

end LGT.DualWeights.Cubical
