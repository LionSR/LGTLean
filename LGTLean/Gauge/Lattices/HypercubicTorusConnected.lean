/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import Mathlib.Algebra.BigOperators.Pi

/-!
# The hypercubic torus is connected

The lattice `LGT.hypercubicTorus L d` has the vertices `(ℤ_L)^d` and the links `(x, μ)` from `x` to
`x + e_μ`. For `L ≥ 1` any two vertices `x`, `y` are joined by a path: for each direction `μ` in
turn it makes `(y_μ - x_μ) mod L` steps in the positive direction `μ`.

## Main results

* `LGT.hypercubicTorus_connected` — two vertices of the hypercubic torus are joined by a path.
-/

namespace LGT

variable {L d : ℕ}

/-- **The hypercubic torus is connected**: for `L ≥ 1` any two vertices are joined by a path. -/
theorem hypercubicTorus_connected [NeZero L] (x y : Fin d → ZMod L) :
    Nonempty ((hypercubicTorus L d).Path x y) := by
  -- Steps along one direction.
  have hline : ∀ (v : Fin d → ZMod L) (μ : Fin d) (k : ℕ),
      Nonempty ((hypercubicTorus L d).Path v (v + Pi.single μ (k : ZMod L))) := by
    intro v μ k
    induction k with
    | zero => exact ⟨(Lattice.Path.nil v).cast rfl (by simp)⟩
    | succ k ih =>
      obtain ⟨p⟩ := ih
      exact ⟨p.append ((Lattice.Path.forward (Λ := hypercubicTorus L d)
        (v + Pi.single μ (k : ZMod L), μ) (.nil _)).cast rfl
          (by simp [add_assoc, ← Pi.single_add]))⟩
  have hsum : ∀ s : Finset (Fin d), Nonempty ((hypercubicTorus L d).Path x
      (x + ∑ μ ∈ s, Pi.single μ (y μ - x μ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨(Lattice.Path.nil x).cast rfl (by simp)⟩
    | insert μ s hμ ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨r⟩ := hline (x + ∑ μ ∈ s, Pi.single μ (y μ - x μ)) μ (y μ - x μ).val
      exact ⟨p.append (r.cast rfl (by
        rw [ZMod.natCast_zmod_val, Finset.sum_insert hμ, add_assoc, add_comm (∑ _ ∈ s, _)]))⟩
  obtain ⟨p⟩ := hsum Finset.univ
  refine ⟨p.cast rfl ?_⟩
  rw [Finset.univ_sum_single (fun μ ↦ y μ - x μ)]
  exact add_sub_cancel x y

end LGT
