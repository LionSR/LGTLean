/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

/-!
# Summing over the pairs that contain one point

This reindexing works for any finite linear order and belongs in QICLean.
-/

open Finset

namespace ManyBody

/-- Sum over incident pairs by selecting the other endpoint. -/
theorem sum_incident_pairs {I M : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid M]
    (μ : I) (f : I → M) :
    ∑ q ∈ univ.filter (fun q : {p : I × I // p.1 < p.2} ↦ μ = q.val.1 ∨ μ = q.val.2),
      f (if μ = q.val.1 then q.val.2 else q.val.1) = ∑ ν ∈ univ.erase μ, f ν := by
  refine sum_bij' (fun (q : {p : I × I // p.1 < p.2}) _ ↦ if μ = q.val.1 then q.val.2 else q.val.1)
    (fun ν hν ↦ if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.1 h)
      (ne_of_mem_erase hν)⟩) (fun q hq ↦ ?_) (fun ν hν ↦ ?_) (fun q hq ↦ ?_)
    (fun ν hν ↦ ?_)
    (fun _ _ ↦ rfl)
  · have h2 := q.property
    split_ifs with h
    · simpa [h] using h2.ne'
    · simpa using Ne.symm h
  · split_ifs <;> simp
  · obtain ⟨⟨x, y⟩, hxy⟩ := q
    simp only [mem_filter, mem_univ, true_and] at hq
    dsimp only at hxy hq ⊢
    by_cases h : μ = x
    · subst h
      simp [hxy]
    · obtain rfl : μ = y := hq.resolve_left h
      simp [h, hxy.not_gt]
  · have h2 := ne_of_mem_erase hν
    by_cases h : μ < ν
    · simp [h]
    · simp [h, h2.symm]

end ManyBody
