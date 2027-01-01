/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TwoForests

/-!
# Propagation on a torus with one break per row

For a permutation `σ`, omit the horizontal step at `(σ y, y)` in
row `y`, and use vertical steps at precisely those positions with
one exception. The transposed pattern on the dual has the same
connectivity.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- Missing one link never breaks propagation around an entire cyclic row. -/
theorem cyclic_iff (P : ZMod L → Prop) (a : ZMod L)
    (h : ∀ x, x ≠ a → (P x ↔ P (x + 1))) (u v : ZMod L) : P u ↔ P v := by
  have hl (n : ℕ) : P (a - (n : ZMod L)) ↔ P a := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases he : a - ((n + 1 : ℕ) : ZMod L) = a
      · rw [he]
      rw [h _ he, Nat.cast_succ, ← sub_sub, sub_add_cancel]
      exact ih
  have hu (u : ZMod L) : P u ↔ P a := by
    simpa using hl (a - u).val
  exact (hu u).trans (hu v).symm

theorem cyclic_iff' (P : ZMod L → Prop) (a : ZMod L)
    (h : ∀ x, x ≠ a → (P (x - 1) ↔ P x)) (u v : ZMod L) : P u ↔ P v := by
  refine cyclic_iff P (a - 1) (fun x hx ↦ ?_) u v
  simpa using h (x + 1) (fun he ↦ hx (eq_sub_of_add_eq he))

variable (σ : Equiv.Perm (ZMod L)) (t : ZMod L) (P : ZMod L × ZMod L → Prop)

theorem primal_grid (hp : P (σ t, t))
    (hh : ∀ x y, x ≠ σ y → (P (x, y) ↔ P (x + 1, y)))
    (hv : ∀ y, y ≠ t → (P (σ y, y) ↔ P (σ y, y + 1))) :
    ∀ v, P v := by
  have h (y) := cyclic_iff (fun x ↦ P (x, y)) (σ y) (fun x ↦ hh x y)
  have k := cyclic_iff (fun y ↦ P (σ y, y)) t
    (fun y hy ↦ (hv y hy).trans (h (y + 1) _ _))
  exact fun ⟨x, y⟩ ↦ (h y _ x).1 ((k t y).1 hp)

theorem dual_grid (hp : P (σ t, t))
    (hh : ∀ x y, x ≠ σ y → (P (x, y - 1) ↔ P (x, y)))
    (hv : ∀ y, y ≠ t → (P (σ y - 1, y) ↔ P (σ y, y))) :
    ∀ v, P v := by
  have h (x) := cyclic_iff' (fun y ↦ P (x, y)) (σ.symm x)
    (fun y hy ↦ hh x y (fun he ↦ hy (by rw [he, Equiv.symm_apply_apply])))
  have h1 (x) (hx : x ≠ σ t) : P (x - 1, t) ↔ P (x, t) := by
    obtain ⟨y, rfl⟩ := σ.surjective x
    exact (h _ t y).trans ((hv y (fun he ↦ hx (congrArg σ he))).trans (h _ y t))
  have k := cyclic_iff' (fun x ↦ P (x, t)) (σ t) h1
  exact fun ⟨x, y⟩ ↦ (h x t y).1 ((k _ x).1 hp)

end LGT.SquareTorus

end
