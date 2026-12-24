/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.RectangleIntegration
import LGTLean.Net.OverlapMixing

/-!
# Two regions of the square lattice overlapping in a rectangle

Let `w` be a positive class function on a finite gauge group `G`, the Boltzmann factor of a
plaquette in two space-time dimensions. Two rectangles of the square lattice, side by side, overlap
in a rectangle of `(m + 1) × (n + 1)` plaquettes. The links outside their union, `z`, are frozen;
among them are the bottom links `c` and the top links `d` of the overlap. The links inside the
overlap are integrated in both regions. The left side `L` of the overlap belongs to the first region
only, and is a function of the links `x` of that region outside the second one; the right side `R`
is a function of the links `y` of the second region outside the first one. The plaquettes outside
the overlap give the factors `a(z, x)` and `b(z, y)`.

Then the heat bath of the first region followed by that of the second one is the heat bath of their
union up to an operator of norm at most `C ρ^{(m+1)(n+1) - 1}`, with `C` and `ρ < 1` depending on
`w` only (`exists_forall_norm_condProj_rectangle_le`). The bound holds at every coupling, for every
finite gauge group, and is uniform in the shape of the two regions and in the frozen links: the
factors `a`, `b` and the functions `L`, `R`, `c`, `d` are arbitrary.

The theorem is stated for this decomposition of the links and not yet for a region of
`LGT.Lattice`.

## Main statements

* `LGT.RectangleMixing.exists_forall_norm_condProj_rectangle_le`
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.RectangleMixing

open ConvolutionPower ConditionalProjection OverlapMixing RectangleIntegration

universe u

variable {G : Type*} [Group G]

/-- The links inside a rectangle of `(m + 1) × (n + 1)` plaquettes: `n` horizontal links in each of
the `m + 1` columns, and `m` vertical lines of `n + 1` links. -/
def InnerLinks (G : Type*) (m n : ℕ) : Type _ :=
  (Fin (m + 1) → Fin n → G) × (Fin m → Fin (n + 1) → G)

instance [Fintype G] (m n : ℕ) : Fintype (InnerLinks G m n) :=
  inferInstanceAs (Fintype ((Fin (m + 1) → Fin n → G) × (Fin m → Fin (n + 1) → G)))

instance [DecidableEq G] (m n : ℕ) : DecidableEq (InnerLinks G m n) :=
  inferInstanceAs (DecidableEq ((Fin (m + 1) → Fin n → G) × (Fin m → Fin (n + 1) → G)))

/-- The weight of the plaquettes of a rectangle as a function of the links inside it. -/
def rectangleWeight (w : G → ℝ) {m n : ℕ} (c d : Fin (m + 1) → G) (L R : Fin (n + 1) → G)
    (s : InnerLinks G m n) : ℝ :=
  ∏ i, ∏ j, w (plaquette c d L R s.1 s.2 i j)

/-- **The two-region estimate in two space-time dimensions, at every coupling.** There are `C` and
`ρ < 1` depending on the positive class function `w` only, such that for two regions overlapping in
a rectangle of `(m + 1) × (n + 1)` plaquettes, averaging over the first and then over the second is
averaging over their union up to an operator of norm at most `C ρ^{(m+1)(n+1) - 1}`. The bound is
uniform in the frozen links `z`, in the rest of both regions and in the size of the rectangle. -/
theorem exists_forall_norm_condProj_rectangle_le [Fintype G] [DecidableEq G] {w : G → ℝ}
    (hw : ∀ g, 0 < w g) (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (m n : ℕ) (X Y Z : Type u) [Fintype X] [Fintype Y]
      [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (a : Z × X → ℝ) (b : Z × Y → ℝ)
      (c d : Z → Fin (m + 1) → G) (L : Z × X → Fin (n + 1) → G) (R : Z × Y → Fin (n + 1) → G),
      (∀ x, 0 < a x) → (∀ y, 0 < b y) →
        let W := overlapWeight (S := InnerLinks G m n) a b fun x y ↦
          rectangleWeight w (c x.1) (d x.1) (L x) (R y)
        ‖condProj W outsideLeft * condProj W outsideRight - condProj W Prod.fst‖ ≤
          C * ρ ^ ((m + 1) * (n + 1) - 1) := by
  obtain ⟨C, ρ, hC, hρ, hρ1, h⟩ := exists_forall_norm_condProj_overlap_le hw
  refine ⟨C, ρ, hC, hρ, hρ1, fun m n X Y Z _ _ _ _ _ _ a b c d L R ha hb ↦ ?_⟩
  have hN : (m + 1) * (n + 1) - 1 + 1 = (n + 1) * (m + 1) := by
    rw [Nat.sub_add_cancel (Nat.mul_pos m.succ_pos n.succ_pos), Nat.mul_comm]
  refine h ((m + 1) * (n + 1) - 1) (InnerLinks G m n) X Y Z a b _
    ((Fintype.card G : ℝ) ^ (n * (m + 1) + (n + 1) * m))
    (fun x y ↦ boundaryHolonomy (c x.1) (d x.1) (L x) (R y)) ha hb
    (fun _ _ _ ↦ prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ hw _) (by positivity) fun z x y ↦ ?_
  rw [hN]
  exact sum_rectangle_eq_convPow hclass m n (c z) (d z) (L (z, x)) (R (z, y))

end LGT.RectangleMixing
