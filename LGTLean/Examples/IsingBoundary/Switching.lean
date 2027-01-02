/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Pairing

/-!
# Switching in pairs of edge sets with a fixed symmetric difference

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`). On
a graph with edges `e` from `src e` to `dst e` and edge weights `t e`, the boundary `bdry X` of an
edge set `X` is its set of vertices of odd degree, and
`loopSum src dst t a = ∑_{bdry X = a} ∏_{e ∈ X} t e`.

For an edge set `D` let `pairWeight D a` be the sum of `∏_{e ∈ X} t e * ∏_{e ∈ Y} t e` over the
pairs of edge sets with `X ∆ Y = D` and `bdry X = a`. Replacing `X` and `Y` by their symmetric
differences with a subset of `D` does not change the product of the weights and adds the boundary of
this subset to `a`. Hence `pairWeight D (a + b) = pairWeight D a` if `b` is the boundary of a subset
of `D` (`CanSwitch src dst D b`). Summing over all `D` with boundary `b` gives
`loopSum a * loopSum (a + b)`.

## Main definitions

* `LGT.Ising.Boundary.toggle`: the symmetric difference with a fixed set, as a permutation.
* `LGT.Ising.Boundary.pairWeight`: the weight of the pairs with symmetric difference `D`.

## Main results

* `LGT.Ising.Boundary.CanSwitch.invariant`: invariance of `pairWeight` under switching.
* `LGT.Ising.Boundary.sum_pairWeight`: the decomposition of a product of two loop sums.
-/

open Finset
open scoped symmDiff

noncomputable section

namespace LGT.Ising.Boundary

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {t : E → ℝ} {D : Finset E}

local notation "𝕊" => V → ZMod 2

/-- The symmetric difference with a fixed set `D`, as a permutation of the finite sets. -/
def toggle (D : Finset E) : Equiv.Perm (Finset E) :=
  ⟨fun X ↦ X ∆ D, fun X ↦ X ∆ D, symmDiff_symmDiff_cancel_right D,
    symmDiff_symmDiff_cancel_right D⟩

omit [Fintype E] in
@[simp] theorem toggle_apply (D X : Finset E) : toggle D X = X ∆ D := rfl

/-- The total weight `∏_{e ∈ X} t e * ∏_{e ∈ X ∆ D} t e` of the pairs of edge sets with symmetric
difference `D` whose first member `X` has boundary `a`. -/
def pairWeight (src dst : E → V) (t : E → ℝ) (D : Finset E) (a : 𝕊) : ℝ :=
  ∑ X : Finset E with bdry src dst X = a, (∏ e ∈ X, t e) * ∏ e ∈ X ∆ D, t e

theorem pairWeight_nonneg (ht : ∀ e, 0 ≤ t e) (D : Finset E) (a : 𝕊) :
    0 ≤ pairWeight src dst t D a :=
  sum_nonneg fun _ _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ ht e)
    (prod_nonneg fun e _ ↦ ht e)

/-- If `b` is the boundary of a subset of `D`, then `pairWeight D (a + b) = pairWeight D a`. The
edge weights may have any sign. -/
theorem CanSwitch.invariant {b : 𝕊} (hb : CanSwitch src dst D b) (a : 𝕊) :
    pairWeight src dst t D (a + b) = pairWeight src dst t D a := by
  obtain ⟨Y, hY, rfl⟩ := hb
  symm
  simp only [pairWeight, sum_filter]
  refine Fintype.sum_equiv (toggle Y) _ _ fun X ↦ ?_
  have h : Y ⊆ X ∆ (X ∆ D) := by rwa [symmDiff_symmDiff_cancel_left]
  rw [toggle_apply, bdry_symmDiff, symmDiff_assoc X Y D, symmDiff_comm Y D,
    ← symmDiff_assoc, prod_symmDiff_mul h]
  simp only [add_left_inj]

/-- The sum of `pairWeight D a` over the edge sets `D` with boundary `b` is the product
`loopSum a * loopSum (a + b)`. -/
theorem sum_pairWeight (a b : 𝕊) :
    (∑ D : Finset E with bdry src dst D = b, pairWeight src dst t D a) =
      loopSum src dst t a * loopSum src dst t (a + b) := by
  symm
  unfold loopSum pairWeight
  rw [sum_mul, sum_comm (s := {D : Finset E | bdry src dst D = b})]
  refine sum_congr rfl fun X hX ↦ ?_
  rw [mul_sum, sum_filter, sum_filter]
  symm
  refine Fintype.sum_equiv (toggle X) _ _ fun D ↦ ?_
  rw [toggle_apply, symmDiff_comm D X, bdry_symmDiff, (mem_filter.mp hX).2]
  simp only [add_right_inj]

end LGT.Ising.Boundary
