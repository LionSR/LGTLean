/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CyclicGrid

/-!
# One more layer than the number of cyclic coordinates

Use the same translated grid in every direction. Each coordinate can rule out at most
one colour, even on tori whose side is not divisible by the grid spacing. The shift and
the radius required for each colour can be chosen independently. The coordinate map
need not be injective, so multiple links or spins at one site pose no problem.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V ι κ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ]
  {D : ℝ} {m r t w L : ℕ} [NeZero L] {g : Geometry V D m}

/-- Number of periods per direction. Use one block for small tori. -/
def gridCount (L w : ℕ) : ℕ := max 1 (L / (2 * w))

/-- Intervals of length `2(r + pad c)` packed into one period. -/
structure Shifts (κ : Type) (r w : ℕ) (pad : κ → ℕ) where
  start : κ → ℕ
  end_le : ∀ c, start c + 2 * (r + pad c) ≤ 2 * w
  disjoint : ∀ c d, c ≠ d →
    start c + 2 * (r + pad c) ≤ start d ∨ start d + 2 * (r + pad d) ≤ start c

/-- Each coordinate is nonexpanding. A common bound on the coordinate distances
implies the stated bound on the block diameter. -/
structure Coordinates (g : Geometry V D m) (π : V → ι → ZMod L) (w r t : ℕ) : Prop where
  lower : ∀ x y i, (π x i - π y i).valMinAbs.natAbs ≤ g.dist x y
  upper : ∀ x y, (∀ i, (π x i - π y i).valMinAbs.natAbs + 2 * r < 3 * w) → g.dist x y ≤ t

variable {π : V → ι → ZMod L} {pad : κ → ℕ}

omit [NeZero L] in
private theorem good_colour {k : ℕ} (h : Fintype.card ι < Fintype.card κ)
    (G : Grid L w k) (F : Shifts κ r w pad) (x : ι → ZMod L) :
    ∃ c, ∀ i, ¬G.window (F.start c) (r + pad c) (x i) := by
  by_contra! hn
  choose f hf using hn
  refine (not_le_of_gt h) (Fintype.card_le_of_injective f ?_)
  intro c d he
  by_contra hcd
  have hc := hf c
  rw [he] at hc
  rcases F.disjoint c d hcd with hcd | hdc
  · exact G.window_disjoint hcd (F.end_le d) hc (hf d)
  · exact G.window_disjoint hdc (F.end_le c) (hf d) hc

open scoped Classical in
/-- **Staggered rectangular blocks.** Separate pieces of a single colour by more
than two test radii in some coordinate. One colour contains the required ball at
each centre. Every colour has the same bounded number of blocks. -/
theorem Coordinates.batches (hp : Coordinates g π w r t) (hr : 0 < r) (hw : 2 * r ≤ w)
    (F : Shifts κ r w pad) (hcard : Fintype.card ι < Fintype.card κ) :
    ∃ T : κ → (ι → Fin (gridCount L w)) → Finset V,
      (∀ c, Separated (fun x ↦ g.ball x r) univ (T c)) ∧
      (∀ c i, Small g t (T c i)) ∧
      ∀ x, ∃ c, g.ball x (pad c) ⊆ univ.biUnion (T c) := by
  classical
  have hw' : 0 < w := by omega
  by_cases hk : 2 ≤ L / (2 * w)
  · rw [gridCount, max_eq_right (by omega)]
    let G := Grid.balanced hw' hk
    let a := fun c ↦ F.start c + (r + pad c)
    let T := fun c (j : ι → Fin (L / (2 * w))) ↦
      univ.filter fun y ↦ ∀ i, G.inside r (a c) (j i) (π y i)
    refine ⟨T, ?_, ?_, ?_⟩
    · intro c j _ k _ hjk x
      by_contra! hn
      obtain ⟨y, hy, hyx⟩ := not_disjoint_iff.1 hn.1
      obtain ⟨z, hz, hzx⟩ := not_disjoint_iff.1 hn.2
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hjk
      have hd := (G.separated hi ((mem_filter.1 hy).2 i)
        ((mem_filter.1 hz).2 i)).trans_le (hp.lower y z i)
      rw [g.mem_ball] at hyx hzx
      have := g.symm y x
      have := g.triangle y x z
      omega
    · intro c j x hx y hy
      exact hp.upper x y fun i ↦ G.diameter ((mem_filter.1 hx).2 i) ((mem_filter.1 hy).2 i)
    · intro x
      obtain ⟨c, hc⟩ := good_colour hcard G F (π x)
      choose j hj using fun i ↦ G.covers hr (F.end_le c) (hc i)
      refine ⟨c, fun y hy ↦ mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
      exact fun i ↦ hj i _ ((hp.lower x y i).trans (g.mem_ball.1 hy))
  · rw [gridCount, max_eq_left (by omega)]
    have hL : L < 2 * (2 * w) := (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
    have : Nonempty κ := Fintype.card_pos_iff.1 (Nat.zero_lt_of_lt hcard)
    refine ⟨fun _ _ ↦ univ, ?_, ?_, ?_⟩
    · exact fun _ j _ k _ h ↦ (h (Subsingleton.elim j k)).elim
    · intro c j x _ y _
      refine hp.upper x y fun i ↦ ?_
      have := ZMod.natAbs_valMinAbs_le (π x i - π y i)
      omega
    · obtain ⟨c⟩ := ‹Nonempty κ›
      exact fun _ ↦ ⟨c, fun y _ ↦ mem_biUnion.2 ⟨fun _ ↦ 0, mem_univ _, mem_univ y⟩⟩

/-- Equal shifts, for any number of cyclic coordinates. -/
def uniformShifts (q r : ℕ) : Shifts (Fin q) r (4 * q * r) (fun _ ↦ 3 * r) where
  start i := 8 * i.val * r
  end_le i := by nlinarith [Nat.mul_le_mul_right r i.isLt]
  disjoint i j h := by
    rcases lt_or_gt_of_ne h with h | h
    · left
      nlinarith [Nat.mul_le_mul_right r (show i.val + 1 ≤ j.val from h)]
    · right
      nlinarith [Nat.mul_le_mul_right r (show j.val + 1 ≤ i.val from h)]

/-- **A cover in d + 1 layers for d cyclic coordinates.** -/
theorem Coordinates.cover {q : ℕ} (hcard : Fintype.card ι < q)
    (hp : Coordinates g π (4 * q * r) r t) (hr : 0 < r) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) univ q
      (q * gridCount L (4 * q * r) ^ Fintype.card ι) := by
  classical
  have hq : 1 ≤ q := Nat.zero_lt_of_lt hcard
  obtain ⟨T, hs, ht, hc⟩ := hp.batches hr (by nlinarith) (uniformShifts q r) (by simpa)
  have h := BlockCover.uniform (I := univ) (J := univ) (T := T) (fun c _ ↦ hs c)
    (fun c _ j _ ↦ ht c j) (fun x ↦ by simpa using hc x)
  simpa [Fintype.card_fun] using h

end ManyBody.SpectralFlow.Regional

end
