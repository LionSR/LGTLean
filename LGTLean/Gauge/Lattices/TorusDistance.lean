/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Net.SpectralFlow.Geometry
import Mathlib.Data.ZMod.ValMinAbs

/-!
# The `ℓ¹` distance on the periodic square lattice

The distance of two residues `a`, `b` modulo `M` is the smallest absolute value of an integer
congruent to `a - b` (`LGT.AbelianDuality.cycleDist`). The sum over the two coordinates is the `ℓ¹`
distance on the torus `ZMod M × ZMod N` (`LGT.AbelianDuality.torusDist`). On the `L × L` torus each
vertex has two links that start there, and the distance of two links is that of their starting
points. It is zero also for the two links at the same vertex, hence only a pseudometric. A ball of
radius `r` has at most `8 (1 + r)²` links, and this growth bound together with the axioms of a
distance is the structure `ManyBody.SpectralFlow.Geometry`, with the constant `8` and the dimension
`2` (`LGT.AbelianDuality.linkGeometry`).

## Main definitions

* `LGT.AbelianDuality.cycleDist` — the distance on a cycle.
* `LGT.AbelianDuality.torusDist` — the `ℓ¹` distance on a torus.
* `LGT.AbelianDuality.linkGeometry` — the distance of links with its growth bound.

## Main results

* `LGT.AbelianDuality.cycleDist_triangle` — the triangle inequality on a cycle.
* `LGT.AbelianDuality.cycleDist_half` — the distance `⌊M / 2⌋` is attained.
-/

open Finset ManyBody.SpectralFlow

noncomputable section

namespace LGT.AbelianDuality

variable {M N : ℕ}

/-- The distance of two residues on the cycle of length `M`: the smallest absolute value of an
integer congruent to `a - b`. -/
def cycleDist (a b : ZMod M) : ℕ := (a - b).valMinAbs.natAbs

theorem cycleDist_self (a : ZMod M) : cycleDist a a = 0 := by simp [cycleDist]

theorem cycleDist_comm (a b : ZMod M) : cycleDist a b = cycleDist b a := by
  rw [cycleDist, ← neg_sub, ZMod.natAbs_valMinAbs_neg, cycleDist]

variable [NeZero M] [NeZero N]

omit [NeZero M] [NeZero N] in
/-- The triangle inequality on the cycle. -/
theorem cycleDist_triangle (a b c : ZMod M) : cycleDist a c ≤ cycleDist a b + cycleDist b c := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

omit [NeZero N] in
/-- Consecutive residues have distance at most one. -/
theorem cycleDist_add_one_le (a : ZMod M) : cycleDist (a + 1) a ≤ 1 := by
  rw [cycleDist, add_sub_cancel_left]
  rcases Nat.lt_or_ge M 2 with h | h
  · have h1 : M = 1 := by have := NeZero.pos M; omega
    subst h1
    simp [Subsingleton.elim (1 : ZMod 1) 0]
  · have h1 := ZMod.valMinAbs_natCast_of_le_half (n := M) (a := 1) (by omega)
    rw [Nat.cast_one] at h1
    rw [h1]
    rfl

omit [NeZero M] [NeZero N] in
/-- Two residues that differ by `⌊M / 2⌋` have this distance. -/
theorem cycleDist_half (a : ZMod M) : cycleDist a (a + (M / 2 : ℕ)) = M / 2 := by
  rw [cycleDist_comm, cycleDist, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half le_rfl]
  rfl

/-- The `ℓ¹` distance of two points of the torus `ZMod M × ZMod N`. -/
def torusDist (p q : ZMod M × ZMod N) : ℕ := cycleDist p.1 q.1 + cycleDist p.2 q.2

variable {L : ℕ} [NeZero L]

private theorem card_torus_ball_le (x : TorusLink L L) (r : ℕ) :
    ((univ.filter fun y : TorusLink L L ↦ torusDist x.1 y.1 ≤ r).card : ℝ) ≤
      8 * (1 + r) ^ 2 := by
  let I := Icc (-(r : ℤ)) r
  let F := fun y : TorusLink L L ↦
    (((x.1.1 - y.1.1).valMinAbs, (x.1.2 - y.1.2).valMinAbs), y.2)
  have hi : Function.Injective F := by
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [F]
  have hm : ∀ y ∈ univ.filter (fun y : TorusLink L L ↦ torusDist x.1 y.1 ≤ r),
      F y ∈ (I ×ˢ I) ×ˢ (univ : Finset Bool) := by
    intro y hy
    have h := (mem_filter.1 hy).2
    simp only [torusDist, cycleDist] at h
    simp only [F, I, mem_product, mem_Icc, mem_univ, and_true]
    omega
  have hI : I.card = 2 * r + 1 := by unfold I; rw [Int.card_Icc]; omega
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card_of_injOn F hm hi.injOn)
  refine h.trans ?_
  rw [card_product, card_product, hI, card_univ, Fintype.card_bool]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- The distance of two links of the `L × L` torus, defined as the `ℓ¹` distance of their starting
points. A ball of radius `r` has at most `8 (1 + r)²` links. -/
def linkGeometry (L : ℕ) [NeZero L] : Geometry (TorusLink L L) 8 2 where
  dist x y := torusDist x.1 y.1
  refl x := by simp [torusDist, cycleDist_self]
  symm x y := by
    rw [torusDist, torusDist, cycleDist_comm x.1.1, cycleDist_comm x.1.2]
  triangle x y z := by
    unfold torusDist
    have := cycleDist_triangle x.1.1 y.1.1 z.1.1
    have := cycleDist_triangle x.1.2 y.1.2 z.1.2
    omega
  growth := card_torus_ball_le

end LGT.AbelianDuality

end
