/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairCompression

/-!
# The number of directed edges with given colours

Let `f : I → C` be a colouring of a finite linearly ordered set and `n a` the number of vertices of
colour `a` (`ManyBody.vertexCount`). The number of directed edges from a vertex of colour `a` to a
different vertex of colour `b` is `n a (n b - δ_{a b})` (`ManyBody.pairCount`).

For the quotient of a matrix on the directed edges in `LGTLean/Net/PairCompression.lean` this gives
the sizes of its classes. It also gives the numbers of directed edges represented by a class
(`ManyBody.cellWeight`), which are the weights in the formula for the traces of polynomials of the
full matrix.

## Main results

* `ManyBody.card_colors`: the number of directed edges with given colours.
* `ManyBody.PairMarkers.card_cell`: the size of a class.
* `ManyBody.PairMarkers.weight_at`, `ManyBody.PairMarkers.weight_else`: the weights of the classes.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I] [Fintype I] [DecidableEq C]

/-- The number of vertices with the colour `a`. -/
def vertexCount (f : I → C) (a : C) : ℕ := #{i | f i = a}

/-- The number `n a (n b - δ_{a b})` of ordered pairs of distinct vertices with the colours
`k = (a, b)`, if there are `n a` vertices of every colour `a`. -/
def pairCount (n : C → ℕ) (k : C × C) : ℕ :=
  n k.1 * (n k.2 - if k.1 = k.2 then 1 else 0)

open ArrowPair

/-- The number of directed edges whose initial and end point have the colours `k = (a, b)` is
`n a (n b - δ_{a b})`, where `n a` is the number of vertices of colour `a`. -/
theorem card_colors (f : I → C) (k : C × C) :
    #{p | colors f p = k} = pairCount (vertexCount f) k := by
  obtain ⟨a, b⟩ := k
  let s := univ.filter (fun x ↦ f x = a)
  let t := univ.filter (fun x ↦ f x = b)
  have he : #{p | colors f p = (a, b)} = #(s.sigma fun x ↦ t.erase x) := by
    refine card_bij (fun p _ ↦ ⟨src p, dst p⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (mem_filter.mp hp).2
      simp [s, t, h₁, h₂, (src_ne_dst p).symm]
    · intro p _ q _ e
      exact ArrowPair.ext (congrArg Sigma.fst e) (congrArg (fun p ↦ p.2) e)
    · rintro ⟨x, y⟩ h
      simp only [s, t, mem_sigma, mem_erase, mem_filter, mem_univ, true_and] at h
      exact ⟨directed x y h.2.1.symm, by simp [colors, h.1, h.2.2], by simp⟩
  rw [he, card_sigma]
  have hc (x) (hx : x ∈ s) : #(t.erase x) = #t - if a = b then 1 else 0 := by
    have e : x ∈ t ↔ a = b := by simp [t, (mem_filter.mp hx).2]
    split
    next h => exact card_erase_of_mem (e.mpr h)
    next h => rw [erase_eq_of_notMem (mt e.mp h), Nat.sub_zero]
  rw [sum_congr rfl hc, sum_const, smul_eq_mul]
  rfl

namespace PairMarkers

variable {f : I → C} (u : PairMarkers f)

/-- The size of a class of directed edges, in terms of the numbers of vertices with given refined
colours. -/
theorem card_cell (k : u.Cell) :
    #{p | u.cell p = k} = pairCount (vertexCount u.label) k.val := by
  have he (p) : u.cell p = k ↔ colors u.label p = k.val := Subtype.ext_iff
  simp only [he, card_colors]

/-- The class of the representative of `p` represents all directed edges whose ends have the same
colours as those of `p`. -/
theorem weight_at (p : ArrowPair I) :
    cellWeight u.cell u.rep (u.cell (u.rep p)) =
      pairCount (vertexCount f) (colors f p) := by
  have he (q) : u.cell (u.rep q) = u.cell (u.rep p) ↔ colors f q = colors f p := by
    refine ⟨fun e ↦ ?_, fun e ↦ congrArg _ (u.same _ _ e)⟩
    rw [← u.colors_rep q, u.fixed p (u.rep q) (congrArg Subtype.val e), u.colors_rep]
  simp only [cellWeight, he, card_colors]

/-- A class that contains no representative has the weight zero. -/
theorem weight_else (k : u.Cell) (hk : ∀ p, u.cell (u.rep p) ≠ k) :
    cellWeight u.cell u.rep k = 0 := by simp [cellWeight, hk]

end PairMarkers

end ManyBody

end
