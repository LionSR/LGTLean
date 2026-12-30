/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrientedBox
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Cycles and surfaces in a box of the cubic lattice

Modulo-two specialization (`A = ZMod 2`) of `LGTLean/Net/OrientedBox.lean`. Every chain type
unfolds directly to `LGT.OrientedBox` and the three box-homology theorems (`exists_boundary_eq`,
`exists_volume_eq`, `exists_volume_interior`) are derived directly from `LGT.OrientedBox` via
`a - b = a + b` in `ZMod 2`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace Box

/-- The coefficients. -/
local notation "𝔽" => ZMod 2

/-- A chain of links: the coefficients of the links in the three directions. -/
abbrev Links := OrientedBox.Links 𝔽

/-- A chain of plaquettes: `yz` has the normal direction `x`, and so on. -/
abbrev Plaquettes := OrientedBox.Plaquettes 𝔽

private theorem sub_eq_add_zmod2 (u v : 𝔽) : u - v = u + v := by
  revert u v; decide

/-- The boundary of a chain of plaquettes. -/
def boundary (S : Plaquettes) : Links where
  x i j l := S.xy i j l + S.xy i (j - 1) l + S.xz i j l + S.xz i j (l - 1)
  y i j l := S.xy i j l + S.xy (i - 1) j l + S.yz i j l + S.yz i j (l - 1)
  z i j l := S.xz i j l + S.xz (i - 1) j l + S.yz i j l + S.yz i (j - 1) l

theorem boundary_eq_oriented (S : Plaquettes) : boundary S = OrientedBox.boundary S := by
  refine OrientedBox.Links.ext ?_ ?_ ?_ <;> funext i j l <;>
    simp only [boundary, OrientedBox.boundary, sub_eq_add_zmod2] <;> ring

/-- The surface of a chain of cubes. -/
def surface (V : ℤ → ℤ → ℤ → 𝔽) : Plaquettes where
  yz i j l := V i j l + V (i - 1) j l
  xz i j l := V i j l + V i (j - 1) l
  xy i j l := V i j l + V i j (l - 1)

theorem surface_eq_oriented (V : ℤ → ℤ → ℤ → 𝔽) : surface V = OrientedBox.surface V := by
  refine OrientedBox.Plaquettes.ext ?_ ?_ ?_ <;> funext i j l <;>
    simp only [surface, OrientedBox.surface, sub_eq_add_zmod2] <;> ring

/-- A chain of links is a cycle if its boundary vanishes at every vertex. -/
def IsCycle (Γ : Links) : Prop := ∀ i j l,
  Γ.x i j l + Γ.x (i - 1) j l + Γ.y i j l + Γ.y i (j - 1) l + Γ.z i j l + Γ.z i j (l - 1) = 0

theorem isCycle_iff_oriented (Γ : Links) : IsCycle Γ ↔ OrientedBox.IsCycle Γ := by
  refine forall₃_congr fun i j l ↦ ?_
  simp only [sub_eq_add_zmod2]
  constructor <;> intro h <;> simpa only [add_assoc] using h

variable (B : Region)

/-- The chain only has links of the box. -/
abbrev Links.On (B : Region) (Γ : Links) : Prop := OrientedBox.Links.On B Γ

/-- The chain only has plaquettes of the box. -/
abbrev Plaquettes.On (B : Region) (S : Plaquettes) : Prop := OrientedBox.Plaquettes.On B S

/-- The chain only has cubes of the box. -/
abbrev CubesOn (B : Region) (V : ℤ → ℤ → ℤ → 𝔽) : Prop := OrientedBox.CubesOn B V

theorem two_eq_zero' (u : 𝔽) : u + u = 0 := by revert u; decide

/-- The sum of the values above `l`. -/
abbrev above (f : ℤ → 𝔽) (n l : ℤ) : 𝔽 := OrientedBox.above f n l

/-- The differences of the sums above are the values. -/
theorem above_add_above {f : ℤ → 𝔽} {n l : ℤ} (hf : ∀ t, n < t → f t = 0) :
    above f n l + above f n (l - 1) = f l := by
  rw [add_comm, ← sub_eq_add_zmod2]
  exact OrientedBox.above_sub_above hf

theorem above_ne_zero {f : ℤ → 𝔽} {n l : ℤ} (h : above f n l ≠ 0) :
    ∃ t, l < t ∧ t ≤ n ∧ f t ≠ 0 :=
  OrientedBox.above_ne_zero h

/-- A function that is constant from step to step above `n₀` and vanishes far above is zero. -/
theorem eq_zero_of_steps {f : ℤ → 𝔽} {n₀ n : ℤ} (hf : ∀ t, n < t → f t = 0)
    (h : ∀ t, n₀ < t → f t + f (t - 1) = 0) : ∀ t, n₀ ≤ t → f t = 0 :=
  OrientedBox.eq_zero_of_steps hf fun t ht ↦ by
    have h1 := h t ht
    rw [← sub_eq_add_zmod2] at h1
    exact sub_eq_zero.1 h1

/-- The sum of two chains of plaquettes. -/
def Plaquettes.add (S S' : Plaquettes) : Plaquettes := ⟨S.yz + S'.yz, S.xz + S'.xz, S.xy + S'.xy⟩

theorem Plaquettes.On.add {B : Region} {S S' : Plaquettes} (h : S.On B) (h' : S'.On B) :
    (S.add S').On B := by
  refine ⟨fun i j l g ↦ ?_, fun i j l g ↦ ?_, fun i j l g ↦ ?_⟩
  · by_cases h1 : S.yz i j l = 0
    · exact h'.yz i j l fun h2 ↦ g (by simp [Plaquettes.add, h1, h2])
    · exact h.yz i j l h1
  · by_cases h1 : S.xz i j l = 0
    · exact h'.xz i j l fun h2 ↦ g (by simp [Plaquettes.add, h1, h2])
    · exact h.xz i j l h1
  · by_cases h1 : S.xy i j l = 0
    · exact h'.xy i j l fun h2 ↦ g (by simp [Plaquettes.add, h1, h2])
    · exact h.xy i j l h1

/-- The boundary of a surface is a cycle. -/
theorem isCycle_boundary (S : Plaquettes) : IsCycle (boundary S) := by
  rw [isCycle_iff_oriented, boundary_eq_oriented]
  exact OrientedBox.isCycle_boundary S

/-- The surface of a volume is closed. -/
theorem boundary_surface (V : ℤ → ℤ → ℤ → 𝔽) (i j l : ℤ) : (boundary (surface V)).x i j l = 0 ∧
    (boundary (surface V)).y i j l = 0 ∧ (boundary (surface V)).z i j l = 0 := by
  rw [boundary_eq_oriented, surface_eq_oriented]
  exact OrientedBox.boundary_surface V i j l

variable {B}

theorem ne_zero_of_add {u v : 𝔽} (h : u + v ≠ 0) : u ≠ 0 ∨ v ≠ 0 := by revert u v; decide

/-- The boundary of a chain in a box is in the box. -/
theorem Plaquettes.On.boundary {S : Plaquettes} (h : S.On B) : (Box.boundary S).On B := by
  rw [boundary_eq_oriented]
  exact OrientedBox.Plaquettes.On.boundary h

/-- **A cycle in a box is the boundary of a surface in the same box.** -/
theorem exists_boundary_eq {Γ : Links} (hΓ : Γ.On B) (hc : IsCycle Γ) :
    ∃ S : Plaquettes, S.On B ∧ boundary S = Γ := by
  obtain ⟨S, hS, hbd⟩ := OrientedBox.exists_boundary_eq hΓ ((isCycle_iff_oriented Γ).1 hc)
  exact ⟨S, hS, (boundary_eq_oriented S).trans hbd⟩

/-- **A closed surface in a box is the boundary of a volume in the same box.** -/
theorem exists_volume_eq {S : Plaquettes} (hS : S.On B) (hc : boundary S = ⟨0, 0, 0⟩) :
    ∃ V : ℤ → ℤ → ℤ → 𝔽, CubesOn B V ∧ surface V = S := by
  rw [boundary_eq_oriented] at hc
  obtain ⟨V, hV, hsf⟩ := OrientedBox.exists_volume_eq hS hc
  exact ⟨V, hV, (surface_eq_oriented V).trans hsf⟩

/-- The sum of the values above `n` up to `l`. -/
abbrev upTo (f : ℤ → 𝔽) (n l : ℤ) : 𝔽 := OrientedBox.upTo f n l

theorem upTo_self (f : ℤ → 𝔽) (n : ℤ) : upTo f n n = 0 :=
  OrientedBox.upTo_self f n

theorem upTo_add_upTo {f : ℤ → 𝔽} {n l : ℤ} (h : n < l) :
    upTo f n l + upTo f n (l - 1) = f l := by
  rw [← sub_eq_add_zmod2]
  exact OrientedBox.upTo_sub_upTo h

/-- A function that is constant from step to step and vanishes in the beginning is zero. -/
theorem eq_zero_of_steps_up {f : ℤ → 𝔽} {n m : ℤ} (h0 : f n = 0)
    (h : ∀ t, n < t → t ≤ m → f t + f (t - 1) = 0) (t : ℤ) (ht : n ≤ t) : t ≤ m → f t = 0 :=
  OrientedBox.eq_zero_of_steps_up h0 (fun t ht hm ↦ by
    have h1 := h t ht hm
    rw [← sub_eq_add_zmod2] at h1
    exact sub_eq_zero.1 h1) t ht

/-- **A surface with its boundary in the surface of the box** can be changed by a volume such that
it is in the surface of the box. -/
theorem exists_volume_interior {S : Plaquettes}
    (hx : ∀ i j l, B.a ≤ i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c < l ∧ l < B.c' →
      (boundary S).x i j l = 0)
    (hy : ∀ i j l, B.a < i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c < l ∧ l < B.c' →
      (boundary S).y i j l = 0)
    (hz : ∀ i j l, B.a < i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
      (boundary S).z i j l = 0) :
    ∃ V : ℤ → ℤ → ℤ → 𝔽, CubesOn B V ∧
      (∀ i j l, B.a < i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
        S.yz i j l = (surface V).yz i j l) ∧
      (∀ i j l, B.a ≤ i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
        S.xz i j l = (surface V).xz i j l) ∧
      ∀ i j l, B.a ≤ i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c < l ∧ l < B.c' →
        S.xy i j l = (surface V).xy i j l := by
  simp_rw [boundary_eq_oriented] at hx hy hz
  obtain ⟨V, hV, hyz, hxz, hxy⟩ := OrientedBox.exists_volume_interior hx hy hz
  refine ⟨V, hV, ?_, ?_, ?_⟩ <;> simp_rw [surface_eq_oriented]
  exacts [hyz, hxz, hxy]

end Box

end LGT

end
