/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.PeriodicCover

/-!
# Three circuit layers for two cyclic coordinates

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. Suppose that
the sites have two cyclic coordinates with values in `ℤ_L`, each of them 1-Lipschitz, such that
sites whose coordinates differ by less than `22 r` have distance at most `t`
(`Coordinates g π (8 r) r t`). Then the set of all sites has an ordered cover for the balls of
radius `r` by three batches of separated blocks of diameter at most `t` (`BlockCover`), with
`3 (gridCount L (8 r)) ^ 2` blocks in total. Each batch becomes one layer of a circuit.

The general construction (`Coordinates.cover`) cuts the cycles into intervals with lengths between
`24 r` and `36 r` in this case. Here lengths between `16 r` and `24 r` suffice, since the first two
batches only have to contain balls of radius `r` and not `3 r`. The exceptional windows for the
three colours have the lengths `4 r`, `4 r` and `8 r`, which add up to `16 r`.

## Main definitions

* `ManyBody.SpectralFlow.Regional.threePads`: the radii of the balls for the three colours.
* `ManyBody.SpectralFlow.Regional.threeShifts`: the positions of the three windows.

## Main results

* `ManyBody.SpectralFlow.Regional.Coordinates.three`: the cover.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

/-- The radius of the balls that the blocks of each colour have to contain: `r` for the first two
colours and `3 r` for the third. -/
def threePads (r : ℕ) (i : Fin 3) := if i = 2 then 3 * r else r

/-- The windows `[0, 4 r)`, `[4 r, 8 r)` and `[8 r, 16 r)` for the three colours. -/
def threeShifts (r : ℕ) : Shifts (Fin 3) r (8 * r) (threePads r) where
  start i := 4 * i.val * r
  end_le i := by fin_cases i <;> norm_num [threePads] <;> omega
  disjoint i j h := by fin_cases i <;> fin_cases j <;> norm_num [threePads] at * <;> omega

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {D : ℝ} {m r t L : ℕ} [NeZero L] {g : Geometry V D m} {π : V → ι → ZMod L}

/-- **Three batches for two cyclic coordinates.** Let the sites have two cyclic coordinates
satisfying `Coordinates g π (8 r) r t` with `r > 0`. Then the set of all sites has an ordered cover
for the balls of radius `r` by three batches with `3 (gridCount L (8 r)) ^ 2` blocks of diameter at
most `t`. The length `L` need not be divisible by `16 r`. -/
theorem Coordinates.three (hcard : Fintype.card ι = 2)
    (hp : Coordinates g π (8 * r) r t) (hr : 0 < r) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) univ 3 (3 * gridCount L (8 * r) ^ 2) := by
  classical
  obtain ⟨T, hs, ht, hc⟩ := hp.batches hr (by omega) (threeShifts r)
    (by rw [Fintype.card_fin, hcard]; decide)
  let J := (univ : Finset (ι → Fin (gridCount L (8 * r))))
  let good := fun x ↦ g.ball x r ⊆ J.biUnion (T 0) ∨ g.ball x r ⊆ J.biUnion (T 1)
  have hprev (S : Finset V) (h : ∀ x, (S ∩ g.ball x r).Nonempty → good x) :
      BlockCover (fun x ↦ g.ball x r) (Small g t) S 2 (J.card + J.card) :=
    BlockCover.two (hs 0) (fun i _ ↦ ht 0 i) (hs 1) (fun i _ ↦ ht 1 i) h
  have he : 3 * gridCount L (8 * r) ^ 2 = (J.card + J.card) + J.card := by
    simp only [J, card_univ, Fintype.card_fun, Fintype.card_fin, hcard]
    omega
  rw [he]
  refine BlockCover.add_colour (hs 2) (fun i _ ↦ ht 2 i) hprev ?_
  intro x _
  obtain ⟨c, h⟩ := hc x
  fin_cases c
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end ManyBody.SpectralFlow.Regional

end
