/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Ring.Defs

/-!
# Canonical anticommutation relations

The algebraic canonical anticommutation relations (CAR) of a family of annihilation operators `c`
and creation operators `cdag` in any ring (`LGT.IsCAR`).

This file mentions no gauge theory; it belongs in QICLean.
-/

namespace LGT

/-- **The canonical anticommutation relations** of a family of annihilation operators `c a` and
creation operators `cdag a` in a ring. -/
structure IsCAR {n 𝒜 : Type*} [DecidableEq n] [Ring 𝒜] (c cdag : n → 𝒜) : Prop where
  c_c : ∀ a b, c a * c b + c b * c a = 0
  cdag_cdag : ∀ a b, cdag a * cdag b + cdag b * cdag a = 0
  c_cdag : ∀ a b, c a * cdag b + cdag b * c a = if a = b then 1 else 0

theorem IsCAR.symm {n 𝒜 : Type*} [DecidableEq n] [Ring 𝒜] {c cdag : n → 𝒜}
    (h : IsCAR c cdag) : IsCAR cdag c where
  c_c := h.cdag_cdag
  cdag_cdag := h.c_c
  c_cdag a b := by
    rw [add_comm, h.c_cdag b a]
    by_cases hab : a = b <;> simp [hab, eq_comm]

end LGT
