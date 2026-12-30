/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LoopColors
import LGTLean.DualWeights.ResolvedWeight

/-!
# Cubical surfaces at a vertex

Eight cube colors determine a graph on the six directed half-links at a vertex.
Each half-link has zero, two or four occupied plaquettes. In the four-strand case
we use the smoothing around the `true` cubes first. This convention agrees at
the two ends of a link.

Each vertex entry counts colorings of the empty cubes with `N²` colors, up
to a positive factor independent of the channels. The kernel checks the change
in loop count upon smoothing the 256 stars. The all-first term is positive.
-/

open Finset LGT.LoopPolynomial
open scoped ComplexOrder

namespace LGT.DualWeights.Cubical

/-- The occupied positions in cyclic order about a link. In the four-strand
case the bit records the color of the sector between positions 0 and 1. -/
inductive Pattern
  | empty
  | pair (i j : Fin 4)
  | four (bit : Bool)

/-- Positions are numbered so that the plaquette at `i` separates sectors
`i - 1` and `i` modulo four. -/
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

/-- Use self-equalities as padding when fewer than four strands are present. -/
def choices {T : Type} (p : Fin 4 → T) : Pattern → Choices T
  | .empty => ⟨((p 0, p 0), (p 0, p 0)), none⟩
  | .pair i j => ⟨((p i, p j), (p 0, p 0)), none⟩
  | .four true => ⟨((p 0, p 1), (p 2, p 3)), some ((p 0, p 3), (p 1, p 2))⟩
  | .four false => ⟨((p 0, p 3), (p 1, p 2)), some ((p 0, p 1), (p 2, p 3))⟩

/-- A plaquette is indexed locally by its missing direction. The second
coordinate is either a side number or a corner number. -/
abbrev Slot := Fin 3 × Fin 4

/-- For an axis `a`, positions 0 through 3 refer to the transverse directions
`+u, +v, -u, -v` in that order, with `u < v`. Return the normal and side. -/
def sideSlot : Fin 3 → Fin 4 → Slot :=
  ![![(2, 0), (1, 0), (2, 2), (1, 2)],
    ![(2, 3), (0, 0), (2, 1), (0, 2)],
    ![(1, 3), (0, 3), (1, 1), (0, 1)]]

/-- A half-link: `false` at the row end, `true` at the column end. -/
abbrev Arm := Fin 3 × Bool

/-- Which corner variables are used by a half-link. -/
def cornerSlot (a : Arm) (i : Fin 4) : Slot :=
  ((sideSlot a.1 i).1, (if a.2 then colCorner else rowCorner) (sideSlot a.1 i).2)

/-- Signs of the three offsets, encoded as a bit mask with bit `a` for `-e_a`. -/
abbrev Star := Fin 8 → Bool

/-- The four incident cubes in cyclic order, with the above offset convention. -/
def sectorIndex (a : Arm) : Fin 4 → Fin 8 :=
  (if a.2 then
    ![![1, 3, 7, 5], ![2, 3, 7, 6], ![4, 5, 7, 6]]
    else ![![0, 2, 6, 4], ![0, 1, 5, 4], ![0, 1, 3, 2]]) a.1

def sectors (x : Star) (a : Arm) : Fin 4 → Bool := x ∘ sectorIndex a

def starChoices (x : Star) (a : Arm) : Choices Slot :=
  choices (cornerSlot a) (pattern (sectors x a))

/-- The six half-links in product order. -/
def arms : List Arm := [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]

/-- Loops in the first smoothing, including the unused slots. -/
def firstLoops (x : Star) : ℕ := nullity (firstEdges (arms.map (starChoices x)))

/-- Adjacent empty cubes have equal colors. The order is the bit mask of
the octants. The edges form the one-skeleton of a cube. -/
def emptyPairs (x : Star) : List (Edge (Fin 8)) :=
  [(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7)].filter
    fun e ↦ !x e.1 && !x e.2

/-- At a four-sheet arm, compare the colors of the *empty* opposite sectors.
The other arms impose only a self-equality. -/
def oppositePair (x : Star) (a : Arm) : Edge (Fin 8) :=
  match pattern (sectors x a) with
  | .four true => (sectorIndex a 1, sectorIndex a 3)
  | .four false => (sectorIndex a 0, sectorIndex a 2)
  | _ => (0, 0)

/-- Number of colorings with the prescribed disagreement edges. Colors
of occupied octants are free and cancel from the ratio. -/
def coloringCount (N : ℕ) (x : Star) (s : Arm → Bool) :=
  colorCount (N ^ 2) (starChoices x) (oppositePair x) s arms (emptyPairs x)

private def switchTest (x : Star) :=
  checkColors (firstLoops x) (nullity (arms.map (oppositePair x) ++ emptyPairs x))
    (arms.map fun a ↦ (starChoices x a, oppositePair x a)) 0 [] (emptyPairs x)

set_option maxHeartbeats 3000000 in
-- Check the loop identity on the 256 stars, branching only at four-strand arms.
private theorem switchTest_all : ∀ a b c d e f g h : Bool,
    switchTest ![a,b,c,d,e,f,g,h] = true := by
  decide +kernel

private theorem switchTest_star (x : Star) : switchTest x := by
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] = x := by
    funext i; fin_cases i <;> rfl
  exact hx ▸ switchTest_all (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

variable {N : ℕ}

/-- Local color contraction, keeping the six channel indices fixed. -/
noncomputable def vertex (N : ℕ) (x : Star) (s : Arm → Bool) : ℂ :=
  ∑ c : Slot → Fin N, ∏ a : Arm, LoopPolynomial.value c ((starChoices x a).choose (s a))

/-- **Exact classical coloring formula.** A marked singular arm prescribes
unequal colors. Every other comparison prescribes equal colors. -/
theorem vertex_coloring (hN : 2 ≤ N) (x : Star) (s : Arm → Bool) :
    vertex N x s * (coloringCount N x (fun _ ↦ false) : ℂ) =
      (N : ℂ) ^ firstLoops x * coloringCount N x s := by
  have h := sum_eq_colorCount hN (starChoices x) (oppositePair x) s arms (emptyPairs x)
    (firstLoops x) (by decide) (switchTest_star x)
  simpa only [arms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    vertex, coloringCount, Fintype.prod_prod_type, Fin.prod_univ_three, Fintype.prod_bool,
    mul_assoc] using h

theorem coloringCount_pos (hN : 2 ≤ N) (x : Star) :
    0 < coloringCount N x (fun _ ↦ false) :=
  colorCount_first_pos (pow_pos (by omega : 0 < N) 2)
    (starChoices x) (oppositePair x) arms (emptyPairs x)

theorem vertex_nonneg (hN : 2 ≤ N) (x : Star) (s : Arm → Bool) :
    0 ≤ vertex N x s := by
  have hp : 0 < (coloringCount N x (fun _ ↦ false) : ℂ) :=
    by exact_mod_cast coloringCount_pos hN x
  rw [(eq_div_iff hp.ne').mpr (vertex_coloring hN x s)]
  positivity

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
