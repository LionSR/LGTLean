/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Sparse

/-!
# Choosing links that are separated in both coordinates

The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in the row
`z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of the base
point of `e` from that column and that row. A set `I` of links is called separated with distance `d`
(`SeparatedPoints I d`) if for any two different links of `I` both cyclic distances of their base
points are at least `d`.

* If a set `S` of links has at least `8 d n L` elements, `d > 0`, then it contains `n` links
  separated with distance `d`. One chooses them one after another: each chosen link excludes at most
  `8 d L` others.
* Let `f i ∈ ℤ_L` be points with pairwise distances at least `2 d`. For every point `f i` and every
  nonempty set `J` of other indices, some `j ∈ J` satisfies `d |J| ≤ 3 dist (f i) (f j)`. So the
  largest distance grows linearly in `|J|`.

## Main definitions

* `LGT.AbelianDuality.SeparatedPoints`: separation in both coordinates.

## Main results

* `LGT.AbelianDuality.exists_far_coordinate`: the second statement.
* `LGT.AbelianDuality.exists_separated_points`: the first statement.
-/

open Finset ManyBody.SpectralFlow

noncomputable section

namespace LGT.AbelianDuality

variable {L d n : ℕ} [NeZero L] {ι : Type*} {I : Finset (TorusLink L L)}

omit [NeZero L] in
private theorem shifted_injective {f : ι → ZMod L}
    (h : ∀ i j, i ≠ j → 2 * d ≤ cycleDist (f i) (f j)) (hd : 2 * d ≤ L) :
    Function.Injective (fun z : ι × Fin d ↦ f z.1 + (z.2.val : ZMod L)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  change f i + (a.val : ZMod L) = f j + b.val at he
  have ha := cycleDist_add_nat (f i) (i := a.val) (by omega)
  have hb := cycleDist_add_nat (f j) (i := b.val) (by omega)
  have hij : i = j := by
    by_contra hne
    have ht := cycleDist_triangle (f i) (f i + (a.val : ZMod L)) (f j)
    rw [cycleDist_comm (f i) (f i + _), ha, he, hb] at ht
    have := h i j hne
    omega
  subst j
  rw [he, hb] at ha
  exact Prod.ext rfl (Fin.ext ha.symm)

/-- Let the points `f i` of the cycle `ℤ_L` have pairwise distances at least `2 d`. If `J` is a
nonempty set of indices with `i ∉ J`, there is a `j ∈ J` such that the distance of `f i` and `f j`
is at least `d |J| / 3`. -/
theorem exists_far_coordinate {f : ι → ZMod L} {i : ι} {J : Finset ι}
    (h : ∀ i j, i ≠ j → 2 * d ≤ cycleDist (f i) (f j))
    (hi : i ∉ J) (hj : J.Nonempty) :
    ∃ j ∈ J, d * J.card ≤ 3 * cycleDist (f i) (f j) := by
  obtain ⟨j, hj, hj'⟩ := exists_max_image J (fun z ↦ cycleDist (f i) (f z)) hj
  let R := cycleDist (f i) (f j)
  have hd : 2 * d ≤ R := h i j (fun he ↦ hi (he ▸ hj))
  have hL : 2 * d ≤ L := hd.trans ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self L 2))
  let B := univ.filter fun y ↦ cycleDist (f i) y < R + d
  have h1 : (J ×ˢ (univ : Finset (Fin d))).card ≤ B.card := by
    refine card_le_card_of_injOn _ ?_ (shifted_injective h hL).injOn
    rintro ⟨k, a⟩ hk
    have ht := cycleDist_triangle (f i) (f k) (f k + a.val)
    rw [cycleDist_comm (f k), cycleDist_add_nat _ (by omega)] at ht
    refine mem_filter.2 ⟨mem_univ _, ht.trans_lt ?_⟩
    exact Nat.add_lt_add_of_le_of_lt (hj' k (mem_product.1 hk).1) a.isLt
  rw [card_product, card_univ, Fintype.card_fin, mul_comm] at h1
  refine ⟨j, hj, h1.trans ((card_cycleDist_lt_le _ _).trans ?_)⟩
  change _ ≤ 3 * R
  omega

omit [NeZero L] in
/-- The smaller of the two cyclic distances of the base points of two links is symmetric. -/
theorem clearance_comm (x y : TorusLink L L) : clearance x.1 y = clearance y.1 x := by
  rw [clearance, clearance, cycleDist_comm, cycleDist_comm x.1.2]

private theorem strip_union (x : TorusLink L L) (d : ℕ) :
    (univ.filter fun y ↦ clearance x.1 y < d).card ≤ 8 * d * L := by
  let S := fun z : ZMod L ↦ univ.filter fun t ↦ cycleDist z t < d
  have he : (univ.filter fun y ↦ clearance x.1 y < d) ⊆
      ((S x.1.1 ×ˢ univ) ×ˢ univ) ∪ ((univ ×ˢ S x.1.2) ×ˢ univ) := by
    intro y hy
    simpa [S, clearance, cycleDist_comm] using hy
  refine (card_le_card he).trans ((card_union_le _ _).trans ?_)
  simp only [card_product, card_univ, ZMod.card, Fintype.card_bool]
  have hc (z : ZMod L) : (S z).card ≤ 2 * d := (card_cycleDist_lt_le z d).trans (Nat.sub_le ..)
  exact (Nat.add_le_add (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right L (hc _)))
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left L (hc _)))).trans_eq (by ring)

/-- For any two different links of `I`, the base points have distance at least `d` in both
coordinates. -/
def SeparatedPoints (I : Finset (TorusLink L L)) (d : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → d ≤ clearance i.1 j

/-- If `d > 0` and `S` has at least `8 d n L` elements, then `S` contains a set of exactly `n` links
separated with distance `d` in both coordinates. -/
theorem exists_separated_points (S : Finset (TorusLink L L)) (hd : 0 < d)
    (hn : n * (8 * d * L) ≤ S.card) :
    ∃ I ⊆ S, I.card = n ∧ SeparatedPoints I d := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp [SeparatedPoints]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨I, hI, hc, he⟩ := ih (by omega)
    let B := fun x : TorusLink L L ↦ univ.filter fun y ↦ clearance x.1 y < d
    have hb : (I.biUnion B).card < S.card := by
      refine (card_biUnion_le_card_mul I B _ (fun i _ ↦ strip_union i d)).trans_lt ?_
      rw [hc]
      have := NeZero.pos L
      have : 0 < 8 * d * L := by positivity
      omega
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hb
    have hfar (i) (hi : i ∈ I) : d ≤ clearance i.1 x :=
      le_of_not_gt fun h ↦ hx' (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    have hxi : x ∉ I := by
      intro h
      simpa [clearance, cycleDist_self] using hd.trans_le (hfar x h)
    refine ⟨insert x I, insert_subset hx hI, by rw [card_insert_of_notMem hxi, hc], ?_⟩
    intro i hi j hj hne
    rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hj with rfl | hj'
    · exact False.elim (hne rfl)
    · rw [clearance_comm]; exact hfar j hj'
    · exact hfar i hi'
    · exact he i hi' j hj' hne

end LGT.AbelianDuality

end
