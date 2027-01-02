/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TwoForests

/-!
# Connectedness of the torus after removing one step from each row

Let `P` be a property of the residues modulo `L ≥ 1`. If `P x ↔ P (x + 1)` for all `x` but one,
then `P` holds everywhere or nowhere: the cycle minus one link is connected
(`LGT.SquareTorus.cyclic_iff`). On the `L × L` torus let `σ` be a permutation of `ZMod L` and `t` a
residue. Use all horizontal steps from `(x, y)` to `(x + 1, y)` with `x ≠ σ y`, so that one step is
missing in each row, and in addition the vertical steps from `(σ y, y)` to `(σ y, y + 1)` for
`y ≠ t`. These steps connect the torus (`LGT.SquareTorus.primal_grid`): each row is connected, and
the vertical steps join the rows in a cycle with one step missing. The same holds for the crossing
steps on the faces of the torus, where the steps are vertical in general and horizontal at the
positions `(σ y, y)` (`LGT.SquareTorus.dual_grid`). Connectedness is stated as the propagation of
an arbitrary property.

## Main results

* `LGT.SquareTorus.cyclic_iff` — a cycle minus one link is connected.
* `LGT.SquareTorus.primal_grid`, `LGT.SquareTorus.dual_grid` — the torus and its dual.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- If `P x ↔ P (x + 1)` for all residues `x ≠ a` modulo `L`, then `P` holds at one residue if and
only if it holds at any other. -/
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

/-- If `P (x - 1) ↔ P x` for all residues `x ≠ a` modulo `L`, then `P` holds at one residue if and
only if it holds at any other. -/
theorem cyclic_iff' (P : ZMod L → Prop) (a : ZMod L)
    (h : ∀ x, x ≠ a → (P (x - 1) ↔ P x)) (u v : ZMod L) : P u ↔ P v := by
  refine cyclic_iff P (a - 1) (fun x hx ↦ ?_) u v
  simpa using h (x + 1) (fun he ↦ hx (eq_sub_of_add_eq he))

variable (σ : Equiv.Perm (ZMod L)) (t : ZMod L) (P : ZMod L × ZMod L → Prop)

/-- Let `P` hold at `(σ t, t)`, let it be preserved in both directions by the horizontal steps from
`(x, y)` to `(x + 1, y)` with `x ≠ σ y`, and by the vertical steps from `(σ y, y)` to
`(σ y, y + 1)` with `y ≠ t`. Then `P` holds at every vertex. -/
theorem primal_grid (hp : P (σ t, t))
    (hh : ∀ x y, x ≠ σ y → (P (x, y) ↔ P (x + 1, y)))
    (hv : ∀ y, y ≠ t → (P (σ y, y) ↔ P (σ y, y + 1))) :
    ∀ v, P v := by
  have h (y) := cyclic_iff (fun x ↦ P (x, y)) (σ y) (fun x ↦ hh x y)
  have k := cyclic_iff (fun y ↦ P (σ y, y)) t
    (fun y hy ↦ (hv y hy).trans (h (y + 1) _ _))
  exact fun ⟨x, y⟩ ↦ (h y _ x).1 ((k t y).1 hp)

/-- Let `P` hold at `(σ t, t)`, let it be preserved in both directions by the vertical steps from
`(x, y - 1)` to `(x, y)` with `x ≠ σ y`, and by the horizontal steps from `(σ y - 1, y)` to
`(σ y, y)` with `y ≠ t`. Then `P` holds at every vertex. These steps cross the links of the steps
in `primal_grid`. -/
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
