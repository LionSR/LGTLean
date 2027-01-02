/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CyclicGrid

/-!
# Circuit schedules for systems with cyclic coordinates

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. Suppose that
the sites have `q` cyclic coordinates `π x i ∈ ℤ_L`, each of them 1-Lipschitz, such that sites whose
coordinates all differ by less than `3 w - 2 r` have distance at most `t` (`Coordinates g π w r t`).
Several sites may have the same coordinates, as for the links of a periodic lattice.

Let `0 < 2 r ≤ w`. If `L ≥ 4 w`, cut each cycle into intervals with lengths between `2 w` and `3 w`,
translated by an amount depending on a colour `c`, and shortened by `r` sites at each end. Products
of these intervals define blocks of diameter at most `t`, and no ball of radius `r` meets two blocks
of the same colour. In a single coordinate, a point is near a cut for at most one colour, if the
translations are chosen so that the exceptional windows are disjoint (`Shifts`). Hence with more
than `q` colours, every point has a colour for which it is far from the cuts in all coordinates, and
the ball of the required radius is contained in one block of this colour. For `L < 4 w` the whole
cycle is one block.

With `q' > q` colours and `w = 4 q' r`, the system therefore has an ordered cover with `q'` batches
(`BlockCover`), each of `(gridCount L w) ^ q` blocks. So `q + 1` circuit layers suffice for `q`
cyclic coordinates. The length `L` need not be divisible by the spacing.

## Main definitions

* `ManyBody.SpectralFlow.Regional.gridCount`: the number of intervals in each direction.
* `ManyBody.SpectralFlow.Regional.Shifts`: translations with disjoint windows.
* `ManyBody.SpectralFlow.Regional.Coordinates`: the condition on the coordinates.
* `ManyBody.SpectralFlow.Regional.uniformShifts`: equally spaced translations.

## Main results

* `ManyBody.SpectralFlow.Regional.Coordinates.batches`: the coloured blocks.
* `ManyBody.SpectralFlow.Regional.Coordinates.cover`: the ordered cover.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V ι κ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ]
  {D : ℝ} {m r t w L : ℕ} [NeZero L] {g : Geometry V D m}

/-- The number `max 1 ⌊L / (2 w)⌋` of intervals into which a cycle of length `L` is cut. -/
def gridCount (L w : ℕ) : ℕ := max 1 (L / (2 * w))

/-- Windows `[start c, start c + 2 (r + pad c))`, one for each colour `c`, that are pairwise
disjoint and contained in `[0, 2 w]`. Here `pad c` is the radius of the balls that the blocks of
colour `c` have to contain. -/
structure Shifts (κ : Type) (r w : ℕ) (pad : κ → ℕ) where
  /-- The left end of the window of the colour. -/
  start : κ → ℕ
  /-- Every window ends at or before `2 w`. -/
  end_le : ∀ c, start c + 2 * (r + pad c) ≤ 2 * w
  /-- The windows of two different colours do not overlap. -/
  disjoint : ∀ c d, c ≠ d →
    start c + 2 * (r + pad c) ≤ start d ∨ start d + 2 * (r + pad d) ≤ start c

/-- The functions `x ↦ π x i` with values in `ℤ_L` are 1-Lipschitz, and sites whose coordinates
differ by less than `3 w - 2 r` in every direction have distance at most `t`. -/
structure Coordinates (g : Geometry V D m) (π : V → ι → ZMod L) (w r t : ℕ) : Prop where
  /-- Each coordinate is 1-Lipschitz for the distance on the cycle. -/
  lower : ∀ x y i, (π x i - π y i).valMinAbs.natAbs ≤ g.dist x y
  /-- Sites whose coordinates all differ by less than `3 w - 2 r` have distance at most `t`. -/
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
/-- **Coloured blocks.** Let `0 < 2 r ≤ w`, and let there be more colours than coordinates, with
windows `Shifts κ r w pad`. Then there are blocks `T c i`, where `i` assigns one of `gridCount L w`
intervals to each coordinate, such that no ball of radius `r` meets two blocks of the same colour,
all blocks have diameter at most `t`, and for every `x` there is a colour `c` whose blocks cover the
ball of radius `pad c` about `x`. -/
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

/-- The windows `[8 i r, 8 i r + 8 r)` for `q` colours, with balls of radius `3 r` and
`w = 4 q r`. -/
def uniformShifts (q r : ℕ) : Shifts (Fin q) r (4 * q * r) (fun _ ↦ 3 * r) where
  start i := 8 * i.val * r
  end_le i := by nlinarith [Nat.mul_le_mul_right r i.isLt]
  disjoint i j h := by
    rcases lt_or_gt_of_ne h with h | h
    · left
      nlinarith [Nat.mul_le_mul_right r (show i.val + 1 ≤ j.val from h)]
    · right
      nlinarith [Nat.mul_le_mul_right r (show j.val + 1 ≤ i.val from h)]

/-- **A cover with one batch more than coordinates.** Let `q` be larger than the number of
coordinates, and let the coordinate condition hold with `w = 4 q r`, `r > 0`. Then the set of all
sites has an ordered cover for the balls of radius `r` by `q` batches of
`(gridCount L (4 q r)) ^ |ι|` blocks each, of diameter at most `t`, where `|ι|` is the number of
coordinates. -/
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
