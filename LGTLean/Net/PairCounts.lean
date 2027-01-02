/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairCompression

/-!
# Sizes of ordered pair cells from vertex counts

An ordered pair of colours gives the product of the two counts, minus
the coincident endpoints. This also computes the weights needed for
polynomial traces. This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I] [Fintype I] [DecidableEq C]

/-- A histogram of the labels of individual vertices. -/
def vertexCount (f : I → C) (a : C) : ℕ := #{i | f i = a}

/-- Number of ordered pairs of *distinct* vertices of type `k`. -/
def pairCount (n : C → ℕ) (k : C × C) : ℕ :=
  n k.1 * (n k.2 - if k.1 = k.2 then 1 else 0)

open ArrowPair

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

theorem card_cell (k : u.Cell) :
    #{p | u.cell p = k} = pairCount (vertexCount u.label) k.val := by
  have he (p) : u.cell p = k ↔ colors u.label p = k.val := Subtype.ext_iff
  simp only [he, card_colors]

theorem weight_at (p : ArrowPair I) :
    cellWeight u.cell u.rep (u.cell (u.rep p)) =
      pairCount (vertexCount f) (colors f p) := by
  have he (q) : u.cell (u.rep q) = u.cell (u.rep p) ↔ colors f q = colors f p := by
    refine ⟨fun e ↦ ?_, fun e ↦ congrArg _ (u.same _ _ e)⟩
    rw [← u.colors_rep q, u.fixed p (u.rep q) (congrArg Subtype.val e), u.colors_rep]
  simp only [cellWeight, he, card_colors]

theorem weight_else (k : u.Cell) (hk : ∀ p, u.cell (u.rep p) ≠ k) :
    cellWeight u.cell u.rep k = 0 := by simp [cellWeight, hk]

end PairMarkers

end ManyBody

end
