/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.PointPacking

/-!
# Balls about separated links and the lines through them

The distance of two links is the sum of the two cyclic distances of their base points
(`linkGeometry L`). For a link `o` consider the line through its base point in the direction of a
column (`c = false`) or of a row (`c = true`), and let `lineDist c o x` be the cyclic distance of
the base point of `x` from this line. The two distances add up to the distance of `o` and `x`.

Let `I` be a set of links whose base points have distance at least `6 (r + b) p` in both
coordinates, with `b, p ≥ 1`. Then

* the balls of radius `r` about the links of `I` are pairwise disjoint;
* for every `i ∈ I`, each of the two lines through `i`, and every nonempty set `J` of other links of
  `I`, some `j ∈ J` has distance at least `r + b p |J|` from the line.

The second property is the hypothesis of `ManyBody.SpectralFlow.HasTwoTails.avoids`, which bounds
commutators of operators near the line with operators in the balls.

## Main definitions

* `LGT.AbelianDuality.lineDist`: the distance from a line.
* `LGT.AbelianDuality.pitch`: the number `6 (r + b)`.

## Main results

* `LGT.AbelianDuality.SeparatedPoints.disjoint`, `LGT.AbelianDuality.SeparatedPoints.far`: the two
  properties.
-/

open Finset ManyBody.SpectralFlow

noncomputable section

namespace LGT.AbelianDuality

variable {L r b p d : ℕ} [NeZero L] {I : Finset (TorusLink L L)}

/-- The coordinate of the base point that is constant on the line: the first one for a column
(`false`), the second one for a row (`true`). -/
def transverse (c : Bool) (x : TorusLink L L) : ZMod L :=
  if c then x.1.2 else x.1.1

/-- The cyclic distance of the base point of `x` from the column (`c = false`) or the row
(`c = true`) through the base point of `o`. -/
def lineDist (c : Bool) (o x : TorusLink L L) := cycleDist (transverse c o) (transverse c x)

/-- The distances of `x` from the column and from the row through `o` add up to the distance of `o`
and `x`. -/
theorem lineDist_add (o x : TorusLink L L) :
    lineDist false o x + lineDist true o x = (linkGeometry L).dist o x := rfl

/-- The distance from a line is 1-Lipschitz. -/
theorem isDistance_lineDist (c : Bool) (o : TorusLink L L) :
    (linkGeometry L).IsDistance (lineDist c o) := by
  intro x y
  have h := cycleDist_triangle (transverse c o) (transverse c y) (transverse c x)
  rw [cycleDist_comm (transverse c y) (transverse c x)] at h
  rw [← lineDist_add x y]
  change lineDist c o x ≤ lineDist c o y + lineDist c x y at h
  cases c <;> omega

omit [NeZero L] in
/-- Links separated with distance `d` have distance at least `d` from the lines through each
other. -/
theorem SeparatedPoints.lineDist_le (h : SeparatedPoints I d) (c : Bool)
    (i j : I) (hne : i ≠ j) : d ≤ lineDist c i.val j.val := by
  have h1 := h j j.property i i.property (fun he ↦ hne (Subtype.ext he.symm))
  cases c
  · exact (le_min_iff.1 h1).1
  · exact (le_min_iff.1 h1).2

/-- The number `6 (r + b)`. -/
def pitch (r b : ℕ) := 6 * (r + b)

/-- Let `b, p ≥ 1`. If the links of `I` are separated with distance `6 (r + b) p`, the balls of
radius `r` about them are pairwise disjoint. -/
theorem SeparatedPoints.disjoint (h : SeparatedPoints I (pitch r b * p))
    (hp : 1 ≤ p) (hb : 1 ≤ b) (i j : I) (hne : i ≠ j) :
    Disjoint ((linkGeometry L).ball i.val r) ((linkGeometry L).ball j.val r) := by
  have ht := h.lineDist_le false i j hne
  have he : 2 * r < (linkGeometry L).dist i.val j.val := by
    have h1 : pitch r b ≤ pitch r b * p := Nat.le_mul_of_pos_right _ hp
    rw [← lineDist_add]
    unfold pitch at *
    omega
  refine disjoint_left.2 fun x hi hj ↦ he.not_ge ?_
  have h1 := (linkGeometry L).mem_ball.1 hi
  have h2 := (linkGeometry L).mem_ball.1 hj
  have h3 := (linkGeometry L).triangle i.val x j.val
  rw [(linkGeometry L).symm x j.val] at h3
  omega

/-- Let `p ≥ 1`, and let the links of `I` be separated with distance `6 (r + b) p`. For `i ∈ I`,
either direction `c`, and every nonempty set `J` of other links of `I`, there is a `j ∈ J` with
distance at least `r + b p |J|` from the line through `i`. -/
theorem SeparatedPoints.far (h : SeparatedPoints I (pitch r b * p))
    (hp : 1 ≤ p) (c : Bool) (i : I) (J : Finset I) (hi : i ∉ J) (hj : J.Nonempty) :
    ∃ j ∈ J, r + b * (p * J.card) ≤ lineDist c i.val j.val := by
  let d := 3 * (r + b) * p
  have hsep (j k : I) (hne : j ≠ k) : 2 * d ≤ lineDist c j.val k.val := by
    rw [show 2 * d = pitch r b * p by unfold d pitch; ring]
    exact h.lineDist_le c j k hne
  obtain ⟨j, hj', he⟩ :=
    exists_far_coordinate (f := fun z : I ↦ transverse c z.val) hsep hi hj
  change d * J.card ≤ 3 * lineDist c i.val j.val at he
  have h1 : r ≤ r * (p * J.card) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hp (card_pos.2 hj))
  refine ⟨j, hj', ?_⟩
  unfold d at he
  linarith only [he, h1]

end LGT.AbelianDuality

end
