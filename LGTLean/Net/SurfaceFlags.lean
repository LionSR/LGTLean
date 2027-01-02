/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SeparatingSurface

/-!
# Lines in time at a surface

Let `ab p t` mean that the cell at the point `p` and the time slab `t` is above a surface or on it,
and `mem p t` that it is on it (`LGT.Surface.Layers`). A line in time is in the cells of a few
points `A`, any two of which are near. In each slab it is *below* (`LGT.Surface.IsB`) if one of its
cells is not above, *on* the surface (`LGT.Surface.IsS`) if all of its cells are on it, and above in
the other cases. It gets a flag for each half of each slab, `LGT.Surface.lo` and `LGT.Surface.up`:
true below and false above. If it is on the surface for some slabs in a row, the flag changes in the
middle of the last of these slabs, if at all.

* `LGT.Surface.Layers.flag_of_isB`, `LGT.Surface.Layers.flag_of_not`: the flags away from the
  surface.
* `LGT.Surface.Layers.up_eq_lo`: the flag does not change between two slabs, if the line is not on
  the surface in the second one.
* `LGT.Surface.Layers.flag_eq`, `LGT.Surface.Layers.up_eq_up`: the flags of a link and of its ends,
  away from the surface, and when the link leaves the surface.
-/

namespace LGT.Surface

variable {P : Type*}

/-- **Above and on a surface.** The cells on it are above, a cell above with a neighbour that is not
above is on it, and no cell at the time `0` is above. -/
structure Layers (near : P → P → Prop) (ab mem : P → ℕ → Prop) : Prop where
  above : ∀ p t, mem p t → ab p t
  mem_of : ∀ p q t u, near p q → t ≤ u + 1 → u ≤ t + 1 → ab p t → ¬ ab q u → mem p t
  start : ∀ p, ¬ ab p 0

variable (ab mem : P → ℕ → Prop) (A : Set P)

/-- The line is below the surface in the slab `t`. -/
def IsB (t : ℕ) : Prop := ∃ p ∈ A, ¬ ab p t

/-- The line is on the surface in the slab `t`. -/
def IsS (t : ℕ) : Prop := ∀ p ∈ A, mem p t

open scoped Classical in
/-- The flag in the first half of the slab `t`, if `b` is the one before. -/
noncomputable def loOf (t : ℕ) (b : Bool) : Bool :=
  if IsB ab A t then true else if IsS mem A t then b else false

open scoped Classical in
/-- The flag in the second half of the slab `t`, if `b` is the one in the first half. -/
noncomputable def upOf (t : ℕ) (b : Bool) : Bool :=
  if IsB ab A t then true else if IsS mem A t then loOf ab mem A (t + 1) b else false

/-- **The flag in the second half** of a slab. -/
noncomputable def up : ℕ → Bool
  | 0 => upOf ab mem A 0 (loOf ab mem A 0 true)
  | t + 1 => upOf ab mem A (t + 1) (loOf ab mem A (t + 1) (up t))

/-- **The flag in the first half** of a slab. -/
noncomputable def lo : ℕ → Bool
  | 0 => loOf ab mem A 0 true
  | t + 1 => loOf ab mem A (t + 1) (up ab mem A t)

variable {ab mem A} {near : P → P → Prop}

theorem up_eq (t : ℕ) : up ab mem A t = upOf ab mem A t (lo ab mem A t) := by
  cases t <;> rfl

namespace Layers

variable (H : Layers near ab mem)
include H

/-- Below the surface both flags are true. -/
theorem flag_of_isB {t : ℕ} (h : IsB ab A t) : lo ab mem A t = true ∧ up ab mem A t = true := by
  refine ⟨?_, by rw [up_eq, upOf, ite_eq_left h]⟩
  cases t <;> rw [lo, loOf, ite_eq_left h]

/-- Above the surface both flags are false. -/
theorem flag_of_not {t : ℕ} (h : ¬ IsB ab A t) (h' : ¬ IsS mem A t) :
    lo ab mem A t = false ∧ up ab mem A t = false := by
  refine ⟨?_, by rw [up_eq, upOf, ite_eq_right h, ite_eq_right h']⟩
  cases t <;> rw [lo, loOf, ite_eq_right h, ite_eq_right h']

/-- A line is not below and on the surface. -/
theorem not_isB {t : ℕ} (h : IsS mem A t) : ¬ IsB ab A t :=
  fun ⟨p, hp, h1⟩ ↦ h1 (H.above p t (h p hp))

/-- A line that is not on the surface and not below has a cell that is above and not on it. -/
theorem exists_above {t : ℕ} (h : ¬ IsB ab A t) (h' : ¬ IsS mem A t) :
    ∃ p ∈ A, ab p t ∧ ¬ mem p t := by
  unfold IsS at h'
  push Not at h'
  obtain ⟨p, hp, h1⟩ := h'
  exact ⟨p, hp, by_contra fun h2 ↦ h ⟨p, hp, h2⟩, h1⟩

/-- **Two lines with near cells**: in the same slab or in neighbouring ones it is not possible that
one is below and a cell of the other is above and not on the surface. -/
theorem not_isB_of {B : Set P} {p : P} (hp : ∀ q ∈ B, near p q) {t u : ℕ} (h1 : t ≤ u + 1)
    (h2 : u ≤ t + 1) (h3 : ab p t) (h4 : ¬ mem p t) : ¬ IsB ab B u :=
  fun ⟨q, hq, h5⟩ ↦ h4 (H.mem_of p q t u (hp q hq) h1 h2 h3 h5)

/-- **No change between two slabs**, if the line is not on the surface in the second one. -/
theorem up_eq_lo (hA : ∀ p ∈ A, ∀ q ∈ A, near p q) {t : ℕ} (h : ¬ IsS mem A (t + 1)) :
    up ab mem A t = lo ab mem A (t + 1) := by
  by_cases hB : IsB ab A (t + 1)
  · rw [(H.flag_of_isB hB).1, up_eq, upOf]
    by_cases h1 : IsB ab A t
    · rw [ite_eq_left h1]
    · by_cases h2 : IsS mem A t
      · rw [ite_eq_right h1, ite_eq_left h2, loOf, ite_eq_left hB]
      · obtain ⟨p, hp, h3, h4⟩ := H.exists_above h1 h2
        exact absurd hB (H.not_isB_of (hA p hp) (by omega) (by omega) h3 h4)
  · rw [(H.flag_of_not hB h).1, up_eq, upOf]
    obtain ⟨p, hp, h3, h4⟩ := H.exists_above hB h
    rw [ite_eq_right (H.not_isB_of (hA p hp) (by omega) (by omega) h3 h4)]
    by_cases h2 : IsS mem A t
    · rw [ite_eq_left h2, loOf, ite_eq_right hB, ite_eq_right h]
    · rw [ite_eq_right h2]

/-- **A link and a vertex at its end** have the same flags away from the surface. -/
theorem flag_eq {B : Set P} (hAB : A ⊆ B) (hB : ∀ p ∈ B, ∀ q ∈ B, near p q) {t : ℕ}
    (h : ¬ IsS mem A t) :
    lo ab mem B t = lo ab mem A t ∧ up ab mem B t = up ab mem A t := by
  by_cases h1 : IsB ab A t
  · obtain ⟨p, hp, h2⟩ := h1
    have h3 := H.flag_of_isB (A := B) ⟨p, hAB hp, h2⟩
    have h4 := H.flag_of_isB (A := A) ⟨p, hp, h2⟩
    exact ⟨h3.1.trans h4.1.symm, h3.2.trans h4.2.symm⟩
  · obtain ⟨p, hp, h3, h4⟩ := H.exists_above h1 h
    have h5 := H.flag_of_not (A := B) (H.not_isB_of (hB p (hAB hp)) (by omega) (by omega) h3 h4)
      fun h6 ↦ h4 (h6 p (hAB hp))
    have h6 := H.flag_of_not h1 h
    exact ⟨h5.1.trans h6.1.symm, h5.2.trans h6.2.symm⟩

/-- **When a link leaves the surface**, its ends have the same flag in the half slab before. -/
theorem up_eq_up {B : Set P} (hAB : A ⊆ B) (hB : ∀ p ∈ B, ∀ q ∈ B, near p q) {t : ℕ}
    (h' : ¬ IsS mem A (t + 1)) : up ab mem B t = up ab mem A t := by
  have hA : ∀ p ∈ A, ∀ q ∈ A, near p q := fun p hp q hq ↦ hB p (hAB hp) q (hAB hq)
  rw [H.up_eq_lo hA h', ← (H.flag_eq hAB hB h').1]
  by_cases h1 : IsS mem B (t + 1)
  · exact absurd (fun p hp ↦ h1 p (hAB hp)) h'
  · exact H.up_eq_lo hB h1

end Layers

/-! ### The layers of a surface -/

variable {n : ℕ} {good : P × Fin (n + 1) → Prop}

/-- Above the surface, for all times; after the last one everything is above. -/
def AboveAt (near : P → P → Prop) (good : P × Fin (n + 1) → Prop) (p : P) (t : ℕ) : Prop :=
  ∀ h : t < n + 1, Above near good (p, ⟨t, h⟩)

/-- On the surface, for all times. -/
def MemAt (near : P → P → Prop) (good : P × Fin (n + 1) → Prop) (p : P) (t : ℕ) : Prop :=
  ∃ h : t < n + 1, Mem near good (p, ⟨t, h⟩)

/-- **The surface of good cells has these layers**, if no cell at the last time is below. -/
theorem layers (hn : ∀ p, ¬ Below near good (p, Fin.last n)) :
    Layers near (AboveAt near good) (MemAt near good) where
  above _ _ := fun ⟨_, h1⟩ _ ↦ h1.1
  mem_of p q t u hpq h1 h2 h3 h4 := by
    unfold AboveAt at h4
    push Not at h4
    obtain ⟨hu, h5⟩ := h4
    have ht : t < n + 1 := by
      by_contra ht
      have h6 : (⟨u, hu⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [h6] at h5
      exact h5 (.start q (hn q))
    exact ⟨ht, mem_of_adj (h3 ht) ⟨hpq, h1, h2⟩ h5⟩
  start p h := (h (Nat.succ_pos n)).not_below (.start p)

end LGT.Surface
