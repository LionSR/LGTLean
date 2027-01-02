/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LoopPolynomial
import LGTLean.Models.DualWeights.ResolvedWeight

/-!
# The contraction at a vertex of a cubical surface

Setting: choose a subset `h` of the unit cubes of the torus `(ℤ/L)³` (`Region L`). A plaquette is
*active* if exactly one of the two cubes next to it is chosen; the active plaquettes, oriented
from the chosen to the other cube, form the boundary surface of `h`. Its weight is the integral
`W(h) = ∫ ∏_p tr U_p^{±1} dU` over `SU(N)`-valued link variables with the normalized Haar measure,
the product running over the active plaquettes with their orientations. Integrating the variable
of a link gives a sum of at most two products of Kronecker deltas in the colour indices of the
plaquettes at the link: the *first channel* pairs neighbouring active plaquettes around the chosen
cubes; the second exists only if four active plaquettes meet at the link, and is `N B - A`, with
`A` the first and `B` the other pairing of neighbours. After the integration over all links the
colour indices are summed at every site separately.

The surface near a site is given by the eight cubes there (`Star`). Its six half-links (`Arm`)
have a channel each, and the colour sum is `vertex N x s` for the cubes `x` and the channels `s`.
This file proves that `vertex N x s ≥ 0` for every `N ≥ 2`, and that `vertex N x s = N^k` with
`k = firstLoops x` if all channels are the first.

*Idea of the proof.* The sum is a polynomial in `N - 2`. For each of the `256` sets of cubes and
`64` choices of channels the kernel verifies that its coefficients are nonnegative
(`LGT.LoopPolynomial.check`).

## Main definitions

* `LGT.DualWeights.Cubical.Pattern`, `LGT.DualWeights.Cubical.Star`,
  `LGT.DualWeights.Cubical.vertex`, `LGT.DualWeights.Cubical.firstLoops`

## Main results

* `LGT.DualWeights.Cubical.vertex_nonneg`, `LGT.DualWeights.Cubical.vertex_first`
-/

open Finset LGT.LoopPolynomial
open scoped ComplexOrder

namespace LGT.DualWeights.Cubical

/-- Which of the four plaquettes around a link are active: none, the two with the numbers `i` and
`j`, or all four. In the last case the bit is the mark of the cube with the number `0`, between
the plaquettes `0` and `1`. -/
inductive Pattern
  | empty
  | pair (i j : Fin 4)
  | four (bit : Bool)

/-- The active plaquettes around a link, from the marks `r 0, …, r 3` of the four cubes in cyclic
order. The plaquette `i` lies between the cubes `i - 1` and `i`, modulo four. -/
def pattern (r : Fin 4 → Bool) : Pattern :=
  match r 0, r 1, r 2, r 3 with
  | false, false, false, false | true, true, true, true => .empty
  | true, false, false, false | false, true, true, true => .pair 0 1
  | false, true, false, false | true, false, true, true => .pair 1 2
  | false, false, true, false | true, true, false, true => .pair 2 3
  | false, false, false, true | true, true, true, false => .pair 0 3
  | true, true, false, false | false, false, true, true => .pair 0 2
  | false, true, true, false | true, false, false, true => .pair 1 3
  | true, false, true, false => .four true
  | false, true, false, true => .four false

/-- The pairings of the plaquettes at a link in the first and, if all four are active, in the
second channel. With fewer active plaquettes, trivial pairs `(p 0, p 0)` fill the list. -/
def choices {T : Type} (p : Fin 4 → T) : Pattern → Choices T
  | .empty => ⟨((p 0, p 0), (p 0, p 0)), none⟩
  | .pair i j => ⟨((p i, p j), (p 0, p 0)), none⟩
  | .four true => ⟨((p 0, p 1), (p 2, p 3)), some ((p 0, p 3), (p 1, p 2))⟩
  | .four false => ⟨((p 0, p 3), (p 1, p 2)), some ((p 0, p 1), (p 2, p 3))⟩

/-- A plaquette corner at a site, or a side of a plaquette at a link: the normal axis of the
plaquette and a number in `0, …, 3`. -/
abbrev Slot := Fin 3 × Fin 4

/-- For an axis `a`, positions 0 through 3 refer to the transverse directions
`+u, +v, -u, -v` in that order, with `u < v`. Return the normal and side. -/
def sideSlot : Fin 3 → Fin 4 → Slot :=
  ![![(2, 0), (1, 0), (2, 2), (1, 2)],
    ![(2, 3), (0, 0), (2, 1), (0, 2)],
    ![(1, 3), (0, 3), (1, 1), (0, 1)]]

/-- A half-link at a site: the axis, and `false` if the link starts at the site, `true` if it ends
there. -/
abbrev Arm := Fin 3 × Bool

/-- The corner, at the site of the half-link `a`, of the plaquette with the number `i` around the
link. -/
def cornerSlot (a : Arm) (i : Fin 4) : Slot :=
  ((sideSlot a.1 i).1, (if a.2 then colCorner else rowCorner) (sideSlot a.1 i).2)

/-- The marks of the eight cubes at a site. The entry with the index `∑ b_a 2^a` belongs to the
cube displaced by `-∑ b_a e_a`. -/
abbrev Star := Fin 8 → Bool

/-- The four cubes around a half-link in cyclic order, among the eight cubes at a site. -/
def sectors (x : Star) (a : Arm) : Fin 4 → Bool :=
  x ∘ (if a.2 then
    ![![1, 3, 7, 5], ![2, 3, 7, 6], ![4, 5, 7, 6]]
    else ![![0, 2, 6, 4], ![0, 1, 5, 4], ![0, 1, 3, 2]]) a.1

/-- The pairings of plaquette corners at a site for the two channels of the half-link `a`. -/
def starChoices (x : Star) (a : Arm) : Choices Slot :=
  choices (cornerSlot a) (pattern (sectors x a))

/-- The six half-links in product order. -/
def arms : List Arm := [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]

/-- The test that all colour sums for the cubes `x` are polynomials in `N - 2` with nonnegative
coefficients. -/
def checkStar (x : Star) := check (arms.map (starChoices x)) []

private theorem check_ff : ∀ c d e f g h : Bool,
    checkStar ![false, false, c, d, e, f, g, h] = true := by
  decide +kernel

private theorem check_ft : ∀ c d e f g h : Bool,
    checkStar ![false, true, c, d, e, f, g, h] = true := by
  decide +kernel

private theorem check_tf : ∀ c d e f g h : Bool,
    checkStar ![true, false, c, d, e, f, g, h] = true := by
  decide +kernel

private theorem check_tt : ∀ c d e f g h : Bool,
    checkStar ![true, true, c, d, e, f, g, h] = true := by
  decide +kernel

private theorem check_all : ∀ a b c d e f g h : Bool, checkStar ![a, b, c, d, e, f, g, h] = true
  | false, false => check_ff
  | false, true => check_ft
  | true, false => check_tf
  | true, true => check_tt

/-- All assignments of colors to the eight cubes, including the checkerboard. -/
theorem check_star (x : Star) : checkStar x := by
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
    funext i; fin_cases i <;> rfl
  exact hx ▸ check_all (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

variable {N : ℕ}

/-- The colour sum at a site with the cubes `x`: the sum over the colours of the twelve plaquette
corners of the product over the six half-links of the tensor in the channel `s a`. -/
noncomputable def vertex (N : ℕ) (x : Star) (s : Arm → Bool) : ℂ :=
  ∑ c : Slot → Fin N, ∏ a : Arm, LoopPolynomial.value c ((starChoices x a).choose (s a))

/-- **Positivity at a vertex**: all colour sums are nonnegative, for `N ≥ 2`. -/
theorem vertex_nonneg (hN : 2 ≤ N) (x : Star) (s : Arm → Bool) :
    0 ≤ vertex N x s := by
  have h := sum_nonneg_of_check hN (starChoices x) s arms (by decide) (check_star x)
  simpa only [arms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    vertex, Fintype.prod_prod_type, Fin.prod_univ_three, Fintype.prod_bool, mul_assoc] using h

/-- The exponent of `N` in the colour sum with all channels equal to the first: the number of
closed loops formed by the pairings, where every corner of an inactive plaquette counts as a loop.
-/
def firstLoops (x : Star) : ℕ := nullity (firstEdges (arms.map (starChoices x)))

/-- If all channels are the first, the colour sum is `N^k` with `k = firstLoops x`. -/
theorem vertex_first (hN : 2 ≤ N) (x : Star) :
    vertex N x (fun _ ↦ false) = (N : ℂ) ^ firstLoops x := by
  have h := sum_first hN (arms.map (starChoices x)) (by rw [List.length_map]; decide)
  simpa only [arms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    vertex, Fintype.prod_prod_type, Fin.prod_univ_three, Fintype.prod_bool, mul_assoc,
    firstLoops] using h

theorem vertex_first_pos (hN : 2 ≤ N) (x : Star) :
    0 < vertex N x (fun _ ↦ false) := by
  rw [vertex_first hN]
  exact pow_pos (by exact_mod_cast (show 0 < N by omega)) _

end LGT.DualWeights.Cubical
