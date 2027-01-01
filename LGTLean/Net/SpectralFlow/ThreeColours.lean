/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.PeriodicCover

/-!
# A three-layer schedule on a torus

The first two colours only need the original test radius. Choose windows of lengths
4r, 4r and 8r so a period of 16r suffices. Each surviving coordinate interval has
diameter strictly less than 22r, including the remainder of an uneven division.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

/-- The first two batches use the test radius. Only the third needs a triple buffer. -/
def threePads (r : ℕ) (i : Fin 3) := if i = 2 then 3 * r else r

/-- Offsets for the three batches. -/
def threeShifts (r : ℕ) : Shifts (Fin 3) r (8 * r) (threePads r) where
  start i := 4 * i.val * r
  end_le i := by fin_cases i <;> norm_num [threePads] <;> omega
  disjoint i j h := by fin_cases i <;> fin_cases j <;> norm_num [threePads] at * <;> omega

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {D : ℝ} {m r t L : ℕ} [NeZero L] {g : Geometry V D m} {π : V → ι → ZMod L}

/-- **Three layers in two cyclic coordinates.** This applies to arbitrary site fibres
of a torus, and to sides with no divisibility assumption. -/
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
