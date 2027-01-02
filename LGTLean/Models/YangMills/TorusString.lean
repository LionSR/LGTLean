/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.StraightString
import LGTLean.Models.YangMills.ColourConfig
import Mathlib.Algebra.CharP.Basic

/-!
# A segment along an axis of the torus is a straight string

On the torus `(ℤ/L)^D` the links `(x₀ + k μ̂, μ)`, `k < r`, form a segment of length `r` in the
direction `μ` (`LGT.torusString`). For `r < L` it is a path without self-intersections. For
`2 r < L` it is a straight string (`LGT.isStraightString_torus`) in the sense of `IsStraightString`
(`Gauge/Lattices/StraightString.lean`): there are disjoint sets of links, the slices, such that

* the links of the segment lie in different slices, and these are fewer than half of all slices;
* for a conserved flow, a function on the links with values in a commutative group whose product
  over the links leaving a vertex equals that over the links entering it, the product over a slice
  is the same for all slices;
* a conserved flow that is trivial off the slices of the segment is trivial.

Here the slice `j ∈ ℤ/L` consists of the links in the direction `μ` that start in the hyperplane
`x_μ = j`. Conservation of the flow between two neighbouring hyperplanes gives the second property.

## Main definitions

* `LGT.torusString`, `LGT.torusStringVertex`: the links and the vertices of the segment.

## Main results

* `LGT.isStringPath_torus`, `LGT.isStraightString_torus`.
-/

open Finset

namespace LGT

variable {L D : ℕ}

/-- The links of the segment of length `r` that starts at `x₀` in the direction `μ`. -/
def torusString (x₀ : Fin D → ZMod L) (μ : Fin D) (r : ℕ) (k : Fin r) :
    (Fin D → ZMod L) × Fin D := (x₀ + Pi.single μ (k : ZMod L), μ)

/-- The vertices `x₀ + k μ̂`, `0 ≤ k ≤ r`, of the segment. -/
def torusStringVertex (x₀ : Fin D → ZMod L) (μ : Fin D) (r : ℕ) (k : Fin (r + 1)) :
    Fin D → ZMod L := x₀ + Pi.single μ (k : ZMod L)

/-- **The segment is a path without self-intersections**, if it is shorter than the period. -/
theorem isStringPath_torus (x₀ : Fin D → ZMod L) (μ : Fin D) {r : ℕ} (hr : r < L) :
    YangMills.MatterSites.IsStringPath (hypercubicTorus L D) (torusString x₀ μ r)
      (torusStringVertex x₀ μ r) where
  injective k l h := by
    have h1 := congrFun h μ
    simp only [torusStringVertex, Pi.add_apply, Pi.single_eq_same, add_right_inj] at h1
    exact Fin.ext (CharP.natCast_injOn_Iio (ZMod _) _ (Set.mem_Iio.2 (by omega))
      (Set.mem_Iio.2 (by omega)) h1)
  src _ := rfl
  dst k := by
    change x₀ + Pi.single μ (k : ZMod L) + Pi.single μ 1 = x₀ + Pi.single μ ((k.succ : ℕ) : ZMod L)
    rw [add_assoc, ← Pi.single_add, Fin.val_succ]
    push_cast
    rfl

section Flow

variable {Q : Type*} [CommGroup Q] [NeZero L] {f : (Fin D → ZMod L) × Fin D → Q}

/-- For a conserved flow the product over the links that leave the vertices of a set `S` equals the
product over the links that enter vertices of `S`. -/
theorem IsConservedFlow.prod_eq (hf : IsConservedFlow (hypercubicTorus L D) f)
    (S : Finset (Fin D → ZMod L)) : ∏ e with e.1 ∈ S, f e =
      ∏ e with (hypercubicTorus L D).dst e ∈ S, f e := by
  have h1 : ∀ g : (Fin D → ZMod L) × Fin D → Fin D → ZMod L,
      ∏ e with g e ∈ S, f e = ∏ v ∈ S, ∏ e with g e = v, f e := fun g ↦ by
    rw [← prod_fiberwise_of_maps_to (g := g) (t := S) fun e he ↦ (mem_filter.1 he).2]
    refine prod_congr rfl fun v hv ↦ prod_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
  rw [h1 Prod.fst, h1 (hypercubicTorus L D).dst]
  exact prod_congr rfl fun v _ ↦ hf v

/-- For a conserved flow the products over the links in the direction `μ` that start in the
hyperplanes `x_μ = j + 1` and `x_μ = j` are equal. -/
theorem IsConservedFlow.slice_succ (hf : IsConservedFlow (hypercubicTorus L D) f) (μ : Fin D)
    (j : ZMod L) : ∏ e with e.2 = μ ∧ e.1 μ = j + 1, f e = ∏ e with e.2 = μ ∧ e.1 μ = j, f e := by
  have h1 := hf.prod_eq (univ.filter fun v ↦ v μ = j + 1)
  rw [← prod_filter_mul_prod_filter_not _ fun e : (Fin D → ZMod L) × Fin D ↦ e.2 = μ,
    ← prod_filter_mul_prod_filter_not (univ.filter _) fun e : (Fin D → ZMod L) × Fin D ↦ e.2 = μ,
    filter_filter, filter_filter, filter_filter, filter_filter] at h1
  have h2 : (univ.filter fun e : (Fin D → ZMod L) × Fin D ↦
      e.1 ∈ univ.filter (fun v : Fin D → ZMod L ↦ v μ = j + 1) ∧ ¬e.2 = μ) =
      univ.filter fun e ↦ (hypercubicTorus L D).dst e ∈
        univ.filter (fun v : Fin D → ZMod L ↦ v μ = j + 1) ∧ ¬e.2 = μ := by
    refine filter_congr fun e _ ↦ and_congr_left fun he ↦ ?_
    simp [Pi.single_eq_of_ne (Ne.symm he)]
  rw [h2] at h1
  have h3 := mul_right_cancel h1
  convert h3 using 2
  · ext e; simp [and_comm]
  · ext e
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨by simp [h], rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨rfl, by simpa using h⟩

end Flow

/-- **A segment along an axis that is shorter than half of the period is a straight string**, for
`2 r < L` and flows with values in any commutative group `Q`; the slices are the links in the
direction `μ`, numbered by the coordinate `x_μ` of their initial vertex. -/
theorem isStraightString_torus (Q : Type*) [CommGroup Q] [NeZero L] (x₀ : Fin D → ZMod L)
    (μ : Fin D) {r : ℕ} (hr : 2 * r < L) :
    IsStraightString Q (hypercubicTorus L D) (torusString x₀ μ r)
      (fun e ↦ if e.2 = μ then some (e.1 μ) else none) fun k ↦ x₀ μ + (k : ZMod L) := by
  have hslice : ∀ (e : (Fin D → ZMod L) × Fin D) (j : ZMod L),
      (if e.2 = μ then some (e.1 μ) else none) = some j ↔ e.2 = μ ∧ e.1 μ = j := fun e j ↦ by
    split_ifs with h <;> simp [h]
  have hinj : Function.Injective fun k : Fin r ↦ x₀ μ + (k : ZMod L) := fun k l h ↦
    Fin.ext (CharP.natCast_injOn_Iio (ZMod _) _ (Set.mem_Iio.2 (by omega))
      (Set.mem_Iio.2 (by omega)) (add_left_cancel h))
  refine ⟨hinj, fun k ↦ ?_, fun f hf j j' ↦ ?_, ?_, fun f hf hsupp ↦ ?_⟩
  · simp [torusString]
  · simp only [hslice]
    have key : ∀ (n : ℕ), ∏ e with e.2 = μ ∧ e.1 μ = (n : ZMod L), f e =
        ∏ e with e.2 = μ ∧ e.1 μ = 0, f e := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [← ih, ← hf.slice_succ μ n]; push_cast; rfl
    rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val j', key, key]
  · rwa [ZMod.card]
  · -- the flow is constant along the lines in the direction `μ`
    have h1 : ∀ e : (Fin D → ZMod L) × Fin D, e.2 ≠ μ → f e = 1 := fun e he ↦ by
      by_contra h0
      obtain ⟨k, hk⟩ := hsupp e h0
      exact he ((hslice _ _).1 hk).1
    have h2 : ∀ v : Fin D → ZMod L, f (v + Pi.single μ 1, μ) = f (v, μ) := fun v ↦ by
      have h3 := hf (v + Pi.single μ 1)
      rw [prod_eq_single_of_mem (v + Pi.single μ 1, μ) (by simp) fun e he hne ↦ h1 e fun h ↦
        hne (Prod.ext (by simpa using he) h),
        prod_eq_single_of_mem (v, μ) (by simp) fun e he hne ↦ h1 e fun h ↦ hne (Prod.ext (by
          have h4 := (mem_filter.1 he).2
          change e.1 + Pi.single e.2 1 = _ at h4
          rw [h] at h4
          exact add_right_cancel h4) h)] at h3
      exact h3
    have h3 : ∀ (n : ℕ) (v : Fin D → ZMod L), f (v + Pi.single μ (n : ZMod L), μ) = f (v, μ) := by
      intro n v
      induction n with
      | zero => simp
      | succ n ih =>
        refine Eq.trans ?_ ((h2 _).trans ih)
        rw [add_assoc, ← Pi.single_add]
        push_cast
        rfl
    -- a slice without the string
    obtain ⟨j, hj⟩ : ∃ j : ZMod L, ∀ k : Fin r, x₀ μ + (k : ZMod L) ≠ j := by
      by_contra! h
      have h4 := Fintype.card_le_of_surjective (fun k : Fin r ↦ x₀ μ + (k : ZMod L)) h
      rw [ZMod.card, Fintype.card_fin] at h4
      omega
    funext e
    by_cases he : e.2 = μ
    · obtain ⟨v, ν⟩ := e
      obtain rfl : ν = μ := he
      rw [← h3 (j - v ν).val v, ZMod.natCast_zmod_val]
      by_contra h0
      obtain ⟨k, hk⟩ := hsupp _ h0
      have h4 := ((hslice _ _).1 hk).2
      simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel] at h4
      exact hj k h4.symm
    · exact h1 e he

end LGT
