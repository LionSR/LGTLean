/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Geometry
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Distances on the periodic square lattice

The one-norm on the base torus gives a pseudometric on oriented links. Each ball
counts at most two link orientations per point. These are the same distances for
spectral estimates and for the circuit geometry.
-/

open Finset ManyBody.SpectralFlow

noncomputable section

namespace LGT.AbelianDuality

/-- The links of the torus. -/
abbrev TorusLink (M N : ℕ) : Type := (ZMod M × ZMod N) × Bool

variable {M N : ℕ}

/-- The distance of two residues on the cycle. -/
def cycleDist (a b : ZMod M) : ℕ := (a - b).valMinAbs.natAbs

theorem cycleDist_self (a : ZMod M) : cycleDist a a = 0 := by simp [cycleDist]

theorem cycleDist_comm (a b : ZMod M) : cycleDist a b = cycleDist b a := by
  rw [cycleDist, ← neg_sub, ZMod.natAbs_valMinAbs_neg, cycleDist]

variable [NeZero M] [NeZero N]

omit [NeZero M] [NeZero N] in
theorem cycleDist_triangle (a b c : ZMod M) : cycleDist a c ≤ cycleDist a b + cycleDist b c := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

omit [NeZero N] in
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
theorem cycleDist_half (a : ZMod M) : cycleDist a (a + (M / 2 : ℕ)) = M / 2 := by
  rw [cycleDist_comm, cycleDist, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half le_rfl]
  rfl

/-- The distance of two plaquettes of the torus. -/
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

/-- The existing torus distance, on link base points. -/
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
