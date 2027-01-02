/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicCells
import LGTLean.Gauge.Lattices.TorusDistance

/-!
# The distance of two links of the torus `(ℤ/L)^d`

The distance of two links is the largest distance of the coordinates of their base points on the
cycle `ℤ/L`. A ball of radius `r` has at most `d 2 ^ d (1 + r) ^ d` links
(`LGT.Hypercubic.linkGeometry`).

* `LGT.Hypercubic.linkDist_plaquette_le`: the links of a plaquette have a distance of at most one
  from a link at its base point;
* `LGT.Hypercubic.linkDist_vertex_le`: so do the links at a vertex.
-/

open Finset

noncomputable section

namespace LGT.Hypercubic

open AbelianDuality ManyBody.SpectralFlow

variable {L d : ℕ}

/-- The distance of the base points of two links. -/
def linkDist (x y : Link L d) : ℕ := univ.sup fun i ↦ cycleDist (x.1 i) (y.1 i)

theorem linkDist_le_iff {x y : Link L d} {r : ℕ} :
    linkDist x y ≤ r ↔ ∀ i, cycleDist (x.1 i) (y.1 i) ≤ r := by
  simp [linkDist, Finset.sup_le_iff]

variable [NeZero L]

private theorem card_ball_le (x : Link L d) (r : ℕ) :
    ((univ.filter fun y : Link L d ↦ linkDist x y ≤ r).card : ℝ) ≤ d * 2 ^ d * (1 + r) ^ d := by
  let I := Icc (-(r : ℤ)) r
  let F : Link L d → (Fin d → ℤ) × Fin d := fun y ↦ (fun i ↦ (x.1 i - y.1 i).valMinAbs, y.2)
  have hi : Function.Injective F := by
    rintro ⟨a, c⟩ ⟨b, c'⟩ h
    simp only [F, Prod.mk.injEq] at h
    refine Prod.ext (funext fun i ↦ ?_) h.2
    have h1 := ZMod.injective_valMinAbs (congrFun h.1 i)
    simpa using h1
  have hm : ∀ y ∈ univ.filter (fun y : Link L d ↦ linkDist x y ≤ r),
      F y ∈ Fintype.piFinset (fun _ : Fin d ↦ I) ×ˢ (univ : Finset (Fin d)) := by
    intro y hy
    have h := linkDist_le_iff.1 (mem_filter.1 hy).2
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, mem_univ _⟩
    have h1 := h i
    simp only [cycleDist] at h1
    simp only [F, I, mem_Icc]
    omega
  have hI : I.card = 2 * r + 1 := by unfold I; rw [Int.card_Icc]; omega
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card_of_injOn F hm hi.injOn)
  refine h.trans ?_
  rw [card_product, Fintype.card_piFinset, prod_const, hI, card_univ, Fintype.card_fin]
  push_cast
  rw [mul_comm, mul_assoc, ← mul_pow]
  gcongr
  linarith

/-- **The links of the torus with their distance.** -/
def linkGeometry (L d : ℕ) [NeZero L] : Geometry (Link L d) (d * 2 ^ d) d where
  dist := linkDist
  refl x := by simp [linkDist, cycleDist_self]
  symm x y := by simp only [linkDist, cycleDist_comm]
  triangle x y z := linkDist_le_iff.2 fun i ↦ (cycleDist_triangle (x.1 i) (y.1 i) (z.1 i)).trans
    (Nat.add_le_add (linkDist_le_iff.1 le_rfl i) (linkDist_le_iff.1 le_rfl i))
  growth := card_ball_le

/-- A step changes the coordinates by at most one. -/
theorem cycleDist_add_single_le (x : Fin d → ZMod L) (μ i : Fin d) :
    cycleDist (x i) ((x + Pi.single μ 1 : Fin d → ZMod L) i) ≤ 1 := by
  rw [Pi.add_apply, cycleDist_comm]
  by_cases h : i = μ
  · subst h
    rw [Pi.single_eq_same]
    exact cycleDist_add_one_le _
  · rw [Pi.single_eq_of_ne h, add_zero, cycleDist_self]
    exact zero_le_one

omit [NeZero L] in
theorem linkDist_self_base (x : Fin d → ZMod L) (ρ μ : Fin d) :
    linkDist (x, ρ) (x, μ) ≤ 1 :=
  linkDist_le_iff.2 fun i ↦ by simp [cycleDist_self]

/-- A link at the next vertex. -/
theorem linkDist_step_le (x : Fin d → ZMod L) (ρ μ ν : Fin d) :
    linkDist (x, ρ) (x + Pi.single μ 1, ν) ≤ 1 :=
  linkDist_le_iff.2 fun i ↦ cycleDist_add_single_le x μ i

/-- **The links at a vertex.** -/
theorem linkDist_vertex_le (x : Fin d → ZMod L) (ρ : Fin d) (e : Link L d)
    (h : (hypercubicTorus L d).src e = x ∨ (hypercubicTorus L d).dst e = x) :
    linkDist (x, ρ) e ≤ 1 := by
  rcases h with h | h
  · change e.1 = x at h
    exact linkDist_le_iff.2 fun i ↦ by simp [h, cycleDist_self]
  · change e.1 + Pi.single e.2 1 = x at h
    refine linkDist_le_iff.2 fun i ↦ ?_
    rw [← h, cycleDist_comm]
    exact cycleDist_add_single_le e.1 e.2 i

/-- **The holonomy of a plaquette** depends on the links near its base point only. -/
theorem holonomy_congr_of_linkDist {G : Type*} [Group G] (x : Fin d → ZMod L) (ρ μ ν : Fin d)
    {g g' : Link L d → G} (h : ∀ e, linkDist (x, ρ) e ≤ 1 → g e = g' e) :
    (hypercubicPlaquette x μ ν).holonomy g = (hypercubicPlaquette x μ ν).holonomy g' := by
  rw [holonomy_hypercubicPlaquette, holonomy_hypercubicPlaquette, h _ (linkDist_self_base x ρ μ),
    h _ (linkDist_step_le x ρ μ ν), h _ (linkDist_step_le x ρ ν μ), h _ (linkDist_self_base x ρ ν)]

end LGT.Hypercubic

end
