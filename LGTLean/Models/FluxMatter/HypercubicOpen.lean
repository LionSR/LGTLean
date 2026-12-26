/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Models.FluxMatter.StrongCouplingGap

/-!
# The links at a vertex of the open hypercubic lattice

The number of links at a vertex of the open hypercubic lattice, one of the constants of the theorems
on `U(1)` gauge theory with fermions at strong coupling.
-/

open Finset

namespace LGT

/-- **Every vertex of the open hypercubic lattice is an end of at most `2d` links.** -/
theorem card_star_hypercubicOpen_le {L d : ℕ} [inst : DecidableEq (Fin d → Fin L)]
    (v : Fin d → Fin L) :
    (@FluxMatter.star _ _ _ inst (hypercubicOpen L d) v).card ≤ 2 * d := by
  rw [FluxMatter.star, filter_or]
  refine (card_union_le _ _).trans ((add_le_add (b := d) (d := d) ?_ ?_).trans_eq
    (two_mul d).symm)
  · refine (card_le_card_of_injOn (fun e ↦ e.1.2) (t := univ) (fun _ _ ↦ mem_coe.2 (mem_univ _))
      fun e he e' he' h ↦ ?_).trans_eq (by simp)
    have h1 : e.1.1 = v := (mem_filter.1 (mem_coe.1 he)).2
    have h2 : e'.1.1 = v := (mem_filter.1 (mem_coe.1 he')).2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
  · refine (card_le_card_of_injOn (fun e ↦ e.1.2) (t := univ) (fun _ _ ↦ mem_coe.2 (mem_univ _))
      fun e he e' he' h ↦ ?_).trans_eq (by simp)
    have h1 : hypercubicOpenStep e.1.1 e.1.2 e.2 = v := (mem_filter.1 (mem_coe.1 he)).2
    have h2 : hypercubicOpenStep e'.1.1 e'.1.2 e'.2 = v := (mem_filter.1 (mem_coe.1 he')).2
    obtain ⟨⟨x, μ⟩, hx⟩ := e
    obtain ⟨⟨x', μ'⟩, hx'⟩ := e'
    obtain rfl : μ = μ' := h
    exact Subtype.ext (Prod.ext (hypercubicOpenStep_injective (h1.trans h2.symm)) rfl)

end LGT
