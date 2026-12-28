/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.CoulombCost
import LGTLean.Gauge.Lattices.RectangularTorus

/-!
# Parity cuts on a rectangular torus

Consider an integer potential whose Laplacian is even at every vertex.
The links of odd potential drop form both a cut and a cycle modulo two.
If either winding of this cycle is odd, exactly half the links belong
to the cut. In particular a cut of this kind cannot be confined to a
strip of fixed width on tori growing in both directions.

The proof follows a path of links alternating between the two axes.
After a fixed number of steps, the parity changes by one winding.
The resulting permutation then exchanges the cut and its complement.

The lattice and plaquette conventions are those of
`LGTLean/Gauge/Lattices/RectangularTorus.lean`. The parity statement
is a deduction for this lattice.
-/

open Finset

namespace LGT.RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N]
  {X : Type*} [AddCommGroup X]

/-- Divergence as the sum of the two backwards differences. -/
theorem divergence_apply (l : (ZMod M × ZMod N) × Bool → X) (x : ZMod M) (y : ZMod N) :
    (rectangularTorus M N).divergence l (x, y) =
      (l ((x, y), false) - l ((x - 1, y), false)) +
        (l ((x, y), true) - l ((x, y - 1), true)) := by
  have h₁ (u : ZMod M × ZMod N) : (u.1 + 1, u.2) = (x, y) ↔ u = (x - 1, y) := by
    simp [Prod.ext_iff, eq_sub_iff_add_eq]
  have h₂ (u : ZMod M × ZMod N) : (u.1, u.2 + 1) = (x, y) ↔ u = (x, y - 1) := by
    simp [Prod.ext_iff, eq_sub_iff_add_eq]
  simp only [Lattice.divergence, Fintype.sum_prod_type (α₂ := Bool), Fintype.sum_bool,
    sum_add_distrib, h₁, h₂, sum_ite_eq', mem_univ, ite_true]
  abel

/-- Flux through the two reference seams, in the order right, up.
For equal periods these are the two sums in `LGT.SquareTorus.windings`. -/
def windings : ((ZMod M × ZMod N) × Bool → X) →+ X × X where
  toFun l := (∑ y, l ((0, y), false), ∑ x, l ((x, 0), true))
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

private theorem windings_single (x : ZMod M) (y : ZMod N) (b : Bool) :
    windings (Pi.single ((x, y), b) (1 : ℤ)) =
      (if x = 0 ∧ b = false then 1 else 0, if y = 0 ∧ b = true then 1 else 0) := by
  apply Prod.ext
  · change (∑ j, (Pi.single ((x, y), b) 1 : (ZMod M × ZMod N) × Bool → ℤ) ((0, j), false)) = _
    rw [sum_eq_single y]
    · cases b <;> simp [Pi.single_apply, eq_comm]
    · intro j _ hj
      simp [hj]
    · simp
  · change (∑ i, (Pi.single ((x, y), b) 1 : (ZMod M × ZMod N) × Bool → ℤ) ((i, 0), true)) = _
    rw [sum_eq_single x]
    · cases b <;> simp [Pi.single_apply, eq_comm]
    · intro i _ hi
      simp [hi]
    · simp

/-- Plaquette shifts conserve both seam fluxes. -/
theorem windings_plaquette (v : ZMod M × ZMod N) :
    windings (rectangularPlaquette v).flow = 0 := by
  obtain ⟨x, y⟩ := v
  simp only [rectangularPlaquette, Lattice.Path.flow, map_zero, map_add, map_neg, windings_single]
  ext <;> simp

variable (φ : ZMod M × ZMod N → ℤ)

/-- Modulo two, the difference between the potentials one step up
and one step to the right of a vertex. -/
def corner (x : ZMod M) (y : ZMod N) : ZMod 2 :=
  ((φ (x, y + 1) - φ (x + 1, y) : ℤ) : ZMod 2)

/-- Modulo two the Laplace equation makes the corner differences
constant along diagonals. -/
theorem corner_step
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v)) (x : ZMod M) (y : ZMod N) :
    corner φ (x + 1) y = corner φ x (y - 1) := by
  obtain ⟨k, hk⟩ := hd (x + 1, y)
  rw [divergence_apply] at hk
  simp only [Lattice.intGradient, add_sub_cancel_right,
    sub_add_cancel] at hk
  rw [corner, corner, sub_add_cancel, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_eq_zero_iff_even]
  exact ⟨2 * φ (x + 1, y) - φ (x + 1 + 1, y) - φ (x, y) - k, by omega⟩

/-- Conversely, diagonal invariance of the corner differences implies
that the Laplacian vanishes modulo two. -/
theorem even_of_corner_step (hc : ∀ x y, corner φ (x + 1) y = corner φ x (y - 1)) :
    ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v) := by
  rintro ⟨x, y⟩
  have he := hc (x - 1) y
  rw [corner, corner, sub_add_cancel, sub_add_cancel, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_eq_zero_iff_even] at he
  obtain ⟨k, hk⟩ := he
  rw [divergence_apply]
  simp only [Lattice.intGradient, sub_add_cancel]
  exact ⟨2 * φ (x, y) - φ (x + 1, y) - φ (x - 1, y) - k, by omega⟩

private theorem corner_shift
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v)) (x : ZMod M) (y : ZMod N) (n : ℕ) :
    corner φ (x + n) y = corner φ x (y - n) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, corner_step φ hd, ih,
      sub_sub, add_comm (1 : ZMod N)]

private def step : Equiv.Perm ((ZMod M × ZMod N) × Bool) where
  toFun
    | ((x, y), false) => ((x + 1, y - 1), true)
    | ((x, y), true) => ((x, y), false)
  invFun
    | ((x, y), false) => ((x, y), true)
    | ((x, y), true) => ((x - 1, y + 1), false)
  left_inv := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp
  right_inv := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp

private def anchor : (ZMod M × ZMod N) × Bool → ZMod M × ZMod N
  | ((x, y), false) => (x + 1, y)
  | ((x, y), true) => (x, y)

private def drop (e : (ZMod M × ZMod N) × Bool) : ZMod 2 :=
  ((rectangularTorus M N).intGradient φ e : ℤ)

private theorem drop_step
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v)) (e : (ZMod M × ZMod N) × Bool) :
    drop φ (step e) = drop φ e + corner φ (anchor e).1 (anchor e).2 := by
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · change drop φ ((x + 1, y - 1), true) = _ + corner φ (x + 1) y
    rw [corner_step φ hd]
    simp only [drop, Lattice.intGradient, corner, sub_add_cancel, Int.cast_sub]
    rw [show (φ (x, y) : ZMod 2) - ↑(φ (x + 1, y - 1)) =
      -(↑(φ (x + 1, y - 1)) - ↑(φ (x, y))) by abel,
      ZMod.neg_eq_self_mod_two]
    abel
  · change drop φ ((x, y), false) = _ + corner φ x y
    simp only [drop, Lattice.intGradient, corner, Int.cast_sub]
    abel

private theorem drop_pow
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v)) (n : ℕ) (e : (ZMod M × ZMod N) × Bool) :
    drop φ ((step ^ n) e) = drop φ e +
      ∑ i ∈ range n, corner φ ((anchor e).1 + i) (anchor e).2 := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    have h (i : ℕ) : corner φ ((anchor (step e)).1 + i) (anchor (step e)).2 =
        corner φ ((anchor e).1 + ↑(i + 1)) (anchor e).2 := by
      obtain ⟨⟨x, y⟩, _ | _⟩ := e
      · change corner φ (x + 1 + i) (y - 1) = corner φ (x + 1 + ↑(i + 1)) y
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, corner_step φ hd]
      · change corner φ (x + 1 + i) y = corner φ (x + ↑(i + 1)) y
        rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ZMod M)]
    rw [pow_succ, Equiv.Perm.mul_apply, ih, drop_step φ hd, Finset.sum_range_succ']
    simp only [h, Nat.cast_zero, add_zero]
    abel

/-- The first `L` residues give a full period. -/
theorem sum_range_residues {L : ℕ} [NeZero L] (f : ZMod L → ZMod 2) :
    ∑ i ∈ range L, f i = ∑ t, f t := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (i : ZMod (n + 1)))]
    exact sum_congr rfl fun i _ ↦ congrArg f (ZMod.natCast_zmod_val (n := n + 1) i)

/-- The horizontal winding modulo two as a sum of `N` consecutive
corner differences along a row. -/
theorem sum_corner_horizontal
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v)) (x : ZMod M) (y : ZMod N) :
    ∑ i ∈ range N, corner φ (x + i) y =
      ((windings ((rectangularTorus M N).intGradient φ)).1 : ZMod 2) := by
  simp_rw [corner_shift φ hd]
  rw [sum_range_residues (fun j ↦ corner φ x (y - j)),
    show (∑ j, corner φ x (y - j)) = ∑ j, corner φ x j from
      Equiv.sum_comp (Equiv.subLeft y) (corner φ x)]
  have he (j : ZMod N) : corner φ x j = corner φ 0 (j - x.val) := by
    simpa using corner_shift φ hd 0 j x.val
  simp_rw [he]
  rw [show (∑ j, corner φ 0 (j - x.val)) = ∑ j, corner φ 0 j from
    Equiv.sum_comp (Equiv.subRight (x.val : ZMod N)) (corner φ 0)]
  change _ = ((∑ j : ZMod N, (φ (0, j) - φ (0 + 1, j)) : ℤ) : ZMod 2)
  simp only [corner, ← Int.cast_sum, sum_sub_distrib]
  rw [show (∑ j : ZMod N, φ (0, j + 1)) = ∑ j : ZMod N, φ (0, j) from
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ φ (0, j))]

/-- The vertical winding modulo two as a sum of `M` consecutive
corner differences along a row. -/
theorem sum_corner_vertical
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v)) (x : ZMod M) (y : ZMod N) :
    ∑ i ∈ range M, corner φ (x + i) y =
      ((windings ((rectangularTorus M N).intGradient φ)).2 : ZMod 2) := by
  rw [sum_range_residues (fun i ↦ corner φ (x + i) y),
    show (∑ i, corner φ (x + i) y) = ∑ i, corner φ i y from
      Equiv.sum_comp (Equiv.addLeft x) (fun i ↦ corner φ i y)]
  have he (i : ZMod M) : corner φ i y = corner φ (i - y.val) 0 := by
    simpa using corner_shift φ hd (i - y.val) y y.val
  simp_rw [he]
  rw [show (∑ i, corner φ (i - y.val) 0) = ∑ i, corner φ i 0 from
    Equiv.sum_comp (Equiv.subRight (y.val : ZMod M)) (fun i ↦ corner φ i 0)]
  change _ = ((∑ i : ZMod M, (φ (i, 0) - φ (i, 0 + 1)) : ℤ) : ZMod 2)
  simp only [corner, ← Int.cast_sum, sum_sub_distrib]
  rw [show (∑ i : ZMod M, φ (i + 1, 0)) = ∑ i : ZMod M, φ (i, 0) from
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun i ↦ φ (i, 0))]
  rw [← neg_sub, Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- A nonzero winding modulo two makes the set of links with odd
potential drop equinumerous with its complement. The permutation
is a fixed number of alternating steps along the two axes. -/
theorem exists_parity_exchange
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v))
    (ho : ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient φ) ≠ a + a) :
    ∃ r : Equiv.Perm ((ZMod M × ZMod N) × Bool),
      ∀ e, r e ∈ (rectangularTorus M N).parityCut φ ↔
        e ∉ (rectangularTorus M N).parityCut φ := by
  let c := windings ((rectangularTorus M N).intGradient φ)
  have hc : ¬ Even c.1 ∨ ¬ Even c.2 := by
    by_contra! h
    obtain ⟨i, hi⟩ := h.1
    obtain ⟨j, hj⟩ := h.2
    exact ho (i, j) (Prod.ext hi hj)
  have hex : ∃ n : ℕ, ∀ e : (ZMod M × ZMod N) × Bool, drop φ ((step ^ n) e) ≠ drop φ e := by
    rcases hc with h | h
    · refine ⟨N, fun e ↦ ?_⟩
      rw [drop_pow φ hd, sum_corner_horizontal φ hd]
      exact fun he ↦ h (ZMod.intCast_eq_zero_iff_even.mp (add_left_cancel (he.trans
        (add_zero _).symm)))
    · refine ⟨M, fun e ↦ ?_⟩
      rw [drop_pow φ hd, sum_corner_vertical φ hd]
      exact fun he ↦ h (ZMod.intCast_eq_zero_iff_even.mp (add_left_cancel (he.trans
        (add_zero _).symm)))
  have he (e) : e ∈ (rectangularTorus M N).parityCut φ ↔ drop φ e ≠ 0 := by
    rw [Lattice.parityCut, mem_filter, and_iff_right (mem_univ _), drop, ne_eq, ne_eq,
      ZMod.intCast_eq_zero_iff_even, Lattice.intGradient]
    simp only [Int.even_iff]
    omega
  obtain ⟨n, hn⟩ := hex
  refine ⟨step ^ n, fun e ↦ ?_⟩
  rw [he, he]
  exact (show ∀ x y : ZMod 2, x ≠ y → (x ≠ 0 ↔ ¬y ≠ 0) by decide) _ _ (hn e)

/-- An even integer Laplacian and a winding which is odd in at least
one direction force exactly `M * N` of the `2 * M * N` links to carry
an odd gradient. The two periods may be different. -/
theorem card_parityCut
    (hd : ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v))
    (ho : ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient φ) ≠ a + a) :
    ((rectangularTorus M N).parityCut φ).card = M * N := by
  obtain ⟨r, hr⟩ := exists_parity_exchange φ hd ho
  let D := (rectangularTorus M N).parityCut φ
  let f := fun e ↦ if e ∈ D then (1 : ℕ) else 0
  have hf : ∑ e, f e = D.card := by simp [f]
  have h (e) : f (r e) + f e = 1 := by
    have hh : r e ∈ D ↔ e ∉ D := hr e
    by_cases he : e ∈ D <;> simp [f, hh, he]
  have hs := sum_congr (s₁ := univ) rfl (fun e _ ↦ h e)
  rw [sum_add_distrib, Equiv.sum_comp r, hf, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ZMod.card, ZMod.card] at hs
  change D.card = M * N
  rw [← Nat.mul_two] at hs
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hs

end LGT.RectangularTorus
