/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.Defs
import LGTLean.Net.SpinFlipSum
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Sublattice scars of the `U(1)` quantum link model as states of a spin model

On a torus with even dimensions the plaquettes form two sublattices. A *sublattice scar* is an
eigenvector of the kinetic operator `O_kin` for which every plaquette of one sublattice, the active
one, is flippable, and no plaquette of the other sublattice is
(`LGT.QuantumLink.sublatticeScars`). Source: Sau, Stornati, Banerjee and Sen,
arXiv:2311.06773v1, lines 411–416.

Every link lies on exactly one active plaquette. A configuration in which all active plaquettes are
flippable is therefore a function on the active plaquettes, the orientation of the circulation
(`LGT.QuantumLink.linkConfig`), and an inactive plaquette is flippable in it if and only if its
four neighbours have the same orientation
(`LGT.QuantumLink.isFlippable_linkConfig_of_inactive`). In terms of the wave function
`Finset (active plaquettes) → ℂ`, the argument being the set of counterclockwise plaquettes, the
sublattice scars with `O_kin = z` are the functions `φ` with `Σ_a σˣ_a φ = -z φ` that vanish on
the configurations constant on the neighbours of an inactive plaquette
(`LGT.QuantumLink.mem_sublatticeScars_iff`, `LGT.QuantumLink.scarEquiv`).

The results hold for all even dimensions, including the ladders of width two, on which an
inactive plaquette has three different neighbours.

## Main definitions

* `LGT.QuantumLink.sublattice` — the two sublattices of plaquettes.
* `LGT.QuantumLink.sublatticeScars` — the sublattice scars with a given eigenvalue of `O_kin`.
* `LGT.QuantumLink.linkConfig` — the link configuration of an orientation of the active
  plaquettes.
* `LGT.QuantumLink.scarEquiv` — the sublattice scars as functions of the orientations.

## Main results

* `LGT.QuantumLink.mem_sublatticeScars_iff`.
* `LGT.QuantumLink.chargeConj_eq_of_mem_sublatticeScars` — **the charge conjugation is
  `(-1)^{Lx Ly / 4}` on every sublattice scar with `O_kin = 0`**, singlet or not. This proves the
  observation of arXiv:2311.06773v1, lines 606–608. On the scars with `O_kin = ±2` it is
  `-(-1)^{Lx Ly / 4}` (`LGT.QuantumLink.chargeConj_eq_of_mem_sublatticeScars_two`).
* `LGT.QuantumLink.gauss_eq_zero_of_mem_sublatticeScars`,
  `LGT.QuantumLink.winding_eq_zero_of_mem_sublatticeScars` — the sublattice scars satisfy the Gauss
  law without charges and have winding numbers zero, so that restricting to that sector, as the
  source does, changes nothing.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

variable {M N : ℕ}

/-! ### The two sublattices -/

/-- The parity of the sum of the coordinates of a vertex. -/
def color (r : ZMod M × ZMod N) : ZMod 2 :=
  ZMod.cast r.1 + ZMod.cast r.2

/-- **The sublattice of plaquettes** whose lower left corner has the parity `c`. Source:
arXiv:2311.06773v1, lines 280–282. -/
def sublattice (M N : ℕ) (c : ZMod 2) : Set (ZMod M × ZMod N) :=
  {r | color r = c}

/-- **The sublattice scars** with `O_kin = z` and active sublattice `c`: the eigenvectors of the
kinetic operator with `O_pot,□ ψ = ψ` for the plaquettes of the sublattice `c` and
`O_pot,□ ψ = 0` for the others. Source: arXiv:2311.06773v1, lines 411–416. -/
def sublatticeScars (M N : ℕ) [NeZero M] [NeZero N] (c : ZMod 2) (z : ℂ) :
    Submodule ℂ (State M N) :=
  Module.End.eigenspace (kinetic M N) z ⊓
    (⨅ r ∈ sublattice M N c, Module.End.eigenspace (potPlaquette r) 1) ⊓
      ⨅ r ∈ (sublattice M N c)ᶜ, LinearMap.ker (potPlaquette r)

theorem mem_sublatticeScars [NeZero M] [NeZero N] {c : ZMod 2} {z : ℂ} {ψ : State M N} :
    ψ ∈ sublatticeScars M N c z ↔ kinetic M N ψ = z • ψ ∧
      (∀ r ∈ sublattice M N c, potPlaquette r ψ = ψ) ∧
        ∀ r ∉ sublattice M N c, potPlaquette r ψ = 0 := by
  simp [sublatticeScars, Submodule.mem_iInf, and_assoc]

/-- **The active plaquettes.** -/
abbrev Active (M N : ℕ) (c : ZMod 2) : Type :=
  {r : ZMod M × ZMod N // color r = c}

/-- **The plaquettes next to the plaquette `r`**, among the active ones. -/
def neighbours [NeZero M] [NeZero N] (c : ZMod 2) (r : ZMod M × ZMod N) :
    Finset (Active M N c) :=
  univ.filter fun a ↦ a.val = (r.1 + 1, r.2) ∨ a.val = (r.1 - 1, r.2) ∨ a.val = (r.1, r.2 + 1) ∨
    a.val = (r.1, r.2 - 1)

section Even

variable [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)]

omit hN in
theorem color_add_one_left (x : ZMod M) (y : ZMod N) : color (x + 1, y) = color (x, y) + 1 := by
  simp only [color, ZMod.cast_add hM.out, ZMod.cast_one hM.out]
  ring

omit hM in
theorem color_add_one_right (x : ZMod M) (y : ZMod N) : color (x, y + 1) = color (x, y) + 1 := by
  simp only [color, ZMod.cast_add hN.out, ZMod.cast_one hN.out]
  ring

omit hN in
theorem color_sub_one_left (x : ZMod M) (y : ZMod N) : color (x - 1, y) = color (x, y) + 1 := by
  have h := color_add_one_left (x - 1) y
  rw [sub_add_cancel] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit hM in
theorem color_sub_one_right (x : ZMod M) (y : ZMod N) : color (x, y - 1) = color (x, y) + 1 := by
  have h := color_add_one_right x (y - 1)
  rw [sub_add_cancel] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit hM hN in
theorem add_one_eq_iff_ne {a c : ZMod 2} : a + 1 = c ↔ a ≠ c := by
  revert a c
  decide

/-! ### Orientations of the active plaquettes -/

omit hM hN in
/-- The set of active plaquettes as a set of plaquettes: the plaquette `r` is active and lies in
`σ`. -/
def IsUp {c : ZMod 2} (σ : Finset (Active M N c)) (r : ZMod M × ZMod N) : Prop :=
  ∃ h : color r = c, (⟨r, h⟩ : Active M N c) ∈ σ

instance {c : ZMod 2} (σ : Finset (Active M N c)) (r : ZMod M × ZMod N) :
    Decidable (IsUp σ r) :=
  inferInstanceAs (Decidable (∃ _, _))

omit hM hN in
theorem isUp_iff {c : ZMod 2} {σ : Finset (Active M N c)} (a : Active M N c) :
    IsUp σ a.val ↔ a ∈ σ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨a.property, h⟩⟩

omit hM hN in
/-- **The link configuration of an orientation of the active plaquettes**: the electric field
circulates counterclockwise around the active plaquettes in `σ` and clockwise around the other
active plaquettes. The link `(r, false)` is the lower side of the plaquette `r` and the upper side
of the plaquette below it; the link `(r, true)` is the left side of the plaquette `r` and the right
side of the plaquette to the left of it. -/
def linkConfig {c : ZMod 2} (σ : Finset (Active M N c)) : Link M N → Bool
  | (r, false) => if color r = c then IsUp σ r else ¬IsUp σ (r.1, r.2 - 1)
  | (r, true) => if color r = c then ¬IsUp σ r else IsUp σ (r.1 - 1, r.2)

section Sides

variable {c : ZMod 2} (σ : Finset (Active M N c)) (x : ZMod M) (y : ZMod N)

omit hM hN in
theorem linkConfig_bottom (h : color (x, y) = c) :
    linkConfig σ ((x, y), false) = decide (IsUp σ (x, y)) := by
  simp [linkConfig, h]

omit hM hN in
theorem linkConfig_left (h : color (x, y) = c) :
    linkConfig σ ((x, y), true) = !decide (IsUp σ (x, y)) := by
  simp [linkConfig, h]

omit hM in
theorem linkConfig_top (h : color (x, y) = c) :
    linkConfig σ ((x, y + 1), false) = !decide (IsUp σ (x, y)) := by
  have h1 : color (x, y + 1) ≠ c := by
    rw [color_add_one_right, h]
    simp
  simp [linkConfig, h1]

omit hN in
theorem linkConfig_right (h : color (x, y) = c) :
    linkConfig σ ((x + 1, y), true) = decide (IsUp σ (x, y)) := by
  have h1 : color (x + 1, y) ≠ c := by
    rw [color_add_one_left, h]
    simp
  simp [linkConfig, h1]

end Sides

/-- The electric field of `linkConfig σ` circulates counterclockwise around the active plaquettes
in `σ`. -/
theorem isCounterclockwise_linkConfig {c : ZMod 2} (σ : Finset (Active M N c))
    (a : Active M N c) : IsCounterclockwise a.val (linkConfig σ) ↔ a ∈ σ := by
  obtain ⟨⟨x, y⟩, h⟩ := a
  rw [IsCounterclockwise, linkConfig_bottom σ x y h, linkConfig_right σ x y h,
    linkConfig_top σ x y h, linkConfig_left σ x y h, ← isUp_iff (⟨(x, y), h⟩ : Active M N c)]
  simp

/-- The electric field of `linkConfig σ` circulates clockwise around the other active
plaquettes. -/
theorem isClockwise_linkConfig {c : ZMod 2} (σ : Finset (Active M N c)) (a : Active M N c) :
    IsClockwise a.val (linkConfig σ) ↔ a ∉ σ := by
  obtain ⟨⟨x, y⟩, h⟩ := a
  rw [IsClockwise, linkConfig_bottom σ x y h, linkConfig_right σ x y h,
    linkConfig_top σ x y h, linkConfig_left σ x y h, ← isUp_iff (⟨(x, y), h⟩ : Active M N c)]
  simp

/-- All active plaquettes are flippable in `linkConfig σ`. -/
theorem isFlippable_linkConfig {c : ZMod 2} (σ : Finset (Active M N c)) (a : Active M N c) :
    IsFlippable a.val (linkConfig σ) := by
  rw [IsFlippable, isCounterclockwise_linkConfig, isClockwise_linkConfig]
  exact em _

theorem linkConfig_injective {c : ZMod 2} :
    Function.Injective (linkConfig : Finset (Active M N c) → Link M N → Bool) := fun σ τ h ↦ by
  ext a
  rw [← isCounterclockwise_linkConfig σ, h, isCounterclockwise_linkConfig]

/-- **Two configurations in which all active plaquettes are flippable agree if they have the same
counterclockwise active plaquettes**, because every link is a side of an active plaquette. -/
theorem eq_linkConfig [NeZero M] [NeZero N] {c : ZMod 2} {s : Link M N → Bool}
    (hs : ∀ a : Active M N c, IsFlippable a.val s) :
    s = linkConfig (univ.filter fun a : Active M N c ↦ IsCounterclockwise a.val s) := by
  set σ := univ.filter fun a : Active M N c ↦ IsCounterclockwise a.val s with hσ
  have key (x : ZMod M) (y : ZMod N) (h : color (x, y) = c) :
      s ((x, y), false) = decide (IsUp σ (x, y)) ∧ s ((x + 1, y), true) = decide (IsUp σ (x, y)) ∧
        s ((x, y + 1), false) = !decide (IsUp σ (x, y)) ∧
          s ((x, y), true) = !decide (IsUp σ (x, y)) := by
    have h1 : IsUp σ (x, y) ↔ IsCounterclockwise (x, y) s := by
      rw [isUp_iff (⟨(x, y), h⟩ : Active M N c), hσ]
      simp
    rcases hs ⟨(x, y), h⟩ with h2 | h2
    · have h3 : IsUp σ (x, y) := h1.mpr h2
      simpa [h3, IsCounterclockwise] using h2
    · have h3 : ¬IsUp σ (x, y) := fun h ↦ (h1.mp h).not_isClockwise h2
      simpa [h3, IsClockwise] using h2
  funext ⟨⟨x, y⟩, d⟩
  by_cases h : color (x, y) = c
  · cases d
    · rw [linkConfig_bottom _ _ _ h, (key x y h).1]
    · rw [linkConfig_left _ _ _ h, (key x y h).2.2.2]
  · cases d
    · have h1 : color (x, y - 1) = c := by rw [color_sub_one_right, add_one_eq_iff_ne]; exact h
      have h2 := (key x (y - 1) h1).2.2.1
      have h3 := linkConfig_top σ x (y - 1) h1
      rw [sub_add_cancel] at h2 h3
      rw [h2, h3]
    · have h1 : color (x - 1, y) = c := by rw [color_sub_one_left, add_one_eq_iff_ne]; exact h
      have h2 := (key (x - 1) y h1).2.1
      have h3 := linkConfig_right σ (x - 1) y h1
      rw [sub_add_cancel] at h2 h3
      rw [h2, h3]

/-- **Reversing all links reverses all orientations.** -/
theorem not_linkConfig [NeZero M] [NeZero N] {c : ZMod 2} (σ : Finset (Active M N c)) :
    (fun e ↦ !linkConfig σ e) = linkConfig σᶜ := by
  have h (a : Active M N c) : IsClockwise a.val (fun e ↦ !linkConfig σ e) ↔ a ∈ σ := by
    rw [← isCounterclockwise_linkConfig]
    simp [IsClockwise, IsCounterclockwise]
  have h' (a : Active M N c) : IsCounterclockwise a.val (fun e ↦ !linkConfig σ e) ↔ a ∉ σ := by
    rw [← isClockwise_linkConfig]
    simp [IsClockwise, IsCounterclockwise]
  rw [eq_linkConfig (c := c) (s := fun e ↦ !linkConfig σ e) fun a ↦ by
    rw [IsFlippable, h, h']; exact (em _).symm]
  congr 1
  ext a
  simp [h']

/-- **An inactive plaquette is flippable if and only if its neighbours have the same
orientation.** -/
theorem isFlippable_linkConfig_of_inactive [NeZero M] [NeZero N] {c : ZMod 2}
    (σ : Finset (Active M N c)) {r : ZMod M × ZMod N} (hr : color r ≠ c) :
    IsFlippable r (linkConfig σ) ↔ Disjoint (neighbours c r) σ ∨ neighbours c r ⊆ σ := by
  obtain ⟨x, y⟩ := r
  have hd : color (x, y - 1) = c := by rw [color_sub_one_right, add_one_eq_iff_ne]; exact hr
  have hl : color (x - 1, y) = c := by rw [color_sub_one_left, add_one_eq_iff_ne]; exact hr
  have hu : color (x, y + 1) = c := by rw [color_add_one_right, add_one_eq_iff_ne]; exact hr
  have hri : color (x + 1, y) = c := by rw [color_add_one_left, add_one_eq_iff_ne]; exact hr
  have h1 : linkConfig σ ((x, y), false) = !decide (IsUp σ (x, y - 1)) := by
    simpa using linkConfig_top σ x (y - 1) hd
  have h2 : linkConfig σ ((x, y), true) = decide (IsUp σ (x - 1, y)) := by
    simpa using linkConfig_right σ (x - 1) y hl
  have h3 := linkConfig_bottom σ x (y + 1) hu
  have h4 := linkConfig_left σ (x + 1) y hri
  have hmem (P : ZMod M × ZMod N → Prop) :
      (∀ a ∈ neighbours c (x, y), P a.val) ↔
        P (x + 1, y) ∧ P (x - 1, y) ∧ P (x, y + 1) ∧ P (x, y - 1) := by
    constructor
    · intro h
      exact ⟨h ⟨_, hri⟩ (by simp [neighbours]), h ⟨_, hl⟩ (by simp [neighbours]),
        h ⟨_, hu⟩ (by simp [neighbours]), h ⟨_, hd⟩ (by simp [neighbours])⟩
    · rintro ⟨p1, p2, p3, p4⟩ ⟨a, ha⟩ h
      simp only [neighbours, mem_filter, mem_univ, true_and] at h
      rcases h with rfl | rfl | rfl | rfl <;> assumption
  have h5 := hmem fun r ↦ ¬IsUp σ r
  have h6 := hmem fun r ↦ IsUp σ r
  simp only [isUp_iff] at h5 h6
  rw [← disjoint_left] at h5
  rw [← subset_iff] at h6
  rw [h5, h6, IsFlippable, IsCounterclockwise, IsClockwise, h1, h2,
    h3, h4]
  by_cases p1 : IsUp σ (x + 1, y) <;> by_cases p2 : IsUp σ (x - 1, y) <;>
    by_cases p3 : IsUp σ (x, y + 1) <;> by_cases p4 : IsUp σ (x, y - 1) <;>
    simp only [p1, p2, p3, p4] <;> decide

/-- **Reversing the links of an active plaquette reverses its orientation.** -/
theorem flip_linkConfig {c : ZMod 2} (σ : Finset (Active M N c)) (a : Active M N c) :
    flip a.val (linkConfig σ) = linkConfig (symmDiff σ {a}) := by
  have hup (r : ZMod M × ZMod N) (h : r ≠ a.val) : IsUp (symmDiff σ {a}) r ↔ IsUp σ r := by
    by_cases hr : color r = c
    · rw [isUp_iff (⟨r, hr⟩ : Active M N c), isUp_iff (⟨r, hr⟩ : Active M N c), mem_symmDiff,
        mem_singleton, Subtype.ext_iff]
      simp [h]
    · simp [IsUp, hr]
  have hup' : IsUp (symmDiff σ {a}) a.val ↔ ¬IsUp σ a.val := by
    rw [isUp_iff, isUp_iff, mem_symmDiff]
    simp
  obtain ⟨⟨u, v⟩, ha⟩ := a
  dsimp only at hup hup' ⊢
  funext ⟨⟨x, y⟩, d⟩
  by_cases h : color (x, y) = c
  · have h1 : (x, y) ≠ (u + 1, v) := fun h' ↦ by
      rw [h', color_add_one_left, ha] at h
      simp at h
    have h2 : (x, y) ≠ (u, v + 1) := fun h' ↦ by
      rw [h', color_add_one_right, ha] at h
      simp at h
    by_cases h3 : (x, y) = (u, v)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      cases d
      · rw [linkConfig_bottom _ _ _ h, flip, linkConfig_bottom _ _ _ h]
        simp [hup']
      · rw [linkConfig_left _ _ _ h, flip, linkConfig_left _ _ _ h]
        simp [hup']
    · cases d
      · rw [linkConfig_bottom _ _ _ h, flip, linkConfig_bottom _ _ _ h, ite_eq_right]
        · simp [hup _ h3]
        · simp only [Prod.mk.injEq (x, y), h1, h2, h3]
          simp
      · rw [linkConfig_left _ _ _ h, flip, linkConfig_left _ _ _ h, ite_eq_right]
        · simp [hup _ h3]
        · simp only [Prod.mk.injEq (x, y), h1, h2, h3]
          simp
  · have h1 : (x, y) ≠ (u, v) := fun h' ↦ h (h' ▸ ha)
    cases d
    · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by ring⟩
      have h2 : color (x, y) = c := by
        have h4 := add_one_eq_iff_ne.mpr h
        rwa [color_add_one_right, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h4
      by_cases h3 : (x, y) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        rw [linkConfig_top _ _ _ h2, flip, linkConfig_top _ _ _ h2]
        simp [hup']
      · rw [linkConfig_top _ _ _ h2, flip, linkConfig_top _ _ _ h2, ite_eq_right]
        · simp [hup _ h3]
        · simp only [Prod.mk.injEq (x, y + 1), h1]
          simpa using h3
    · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by ring⟩
      have h2 : color (x, y) = c := by
        have h4 := add_one_eq_iff_ne.mpr h
        rwa [color_add_one_left, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h4
      by_cases h3 : (x, y) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        rw [linkConfig_right _ _ _ h2, flip, linkConfig_right _ _ _ h2]
        simp [hup']
      · rw [linkConfig_right _ _ _ h2, flip, linkConfig_right _ _ _ h2, ite_eq_right]
        · simp [hup _ h3]
        · simp only [Prod.mk.injEq (x + 1, y), h1]
          simpa using h3

end Even

/-! ### The reduction to the spin model -/

section Reduction

variable [NeZero M] [NeZero N]

/-- **The cells of the spin model**: for every inactive plaquette the set of its neighbours. -/
def cells (M N : ℕ) [NeZero M] [NeZero N] (c : ZMod 2) :
    {r : ZMod M × ZMod N // color r ≠ c} → Finset (Active M N c) :=
  fun r ↦ neighbours c r.val

/-- **The sublattice scars of the spin model**: the functions `φ` of the orientations of the active
plaquettes with `Σ_a σˣ_a φ = -z φ` that vanish on the configurations constant on the neighbours of
an inactive plaquette. -/
def spinScars (M N : ℕ) [NeZero M] [NeZero N] (c : ZMod 2) (z : ℂ) :
    Submodule ℂ (Finset (Active M N c) → ℂ) where
  carrier := {φ | flipSum φ = (-z) • φ ∧ VanishesOnConstant (cells M N c) φ}
  zero_mem' := ⟨by simp, fun _ _ _ ↦ rfl⟩
  add_mem' h h' := ⟨by rw [map_add, h.1, h'.1, smul_add], fun b σ hσ ↦ by
    rw [Pi.add_apply, h.2 b σ hσ, h'.2 b σ hσ, add_zero]⟩
  smul_mem' a φ h := ⟨by rw [map_smul, h.1, smul_comm], fun b σ hσ ↦ by
    rw [Pi.smul_apply, h.2 b σ hσ, smul_zero]⟩

theorem mem_spinScars {c : ZMod 2} {z : ℂ} {φ : Finset (Active M N c) → ℂ} :
    φ ∈ spinScars M N c z ↔ flipSum φ = (-z) • φ ∧ VanishesOnConstant (cells M N c) φ :=
  Iff.rfl

variable [Fact (2 ∣ M)] [Fact (2 ∣ N)]

omit [NeZero N] [Fact (2 ∣ N)] in
/-- A positive even number is larger than one. -/
theorem one_lt_of_even : 1 < M :=
  lt_of_lt_of_le one_lt_two (Nat.le_of_dvd (NeZero.pos M) Fact.out)

private theorem potPlaquette_apply' (r : ZMod M × ZMod N) (ψ : State M N) (s : Link M N → Bool) :
    potPlaquette r ψ s = if IsFlippable r s then ψ s else 0 :=
  haveI : Fact (1 < M) := ⟨one_lt_of_even⟩
  haveI : Fact (1 < N) := ⟨one_lt_of_even⟩
  potPlaquette_apply r ψ s

private theorem kinetic_apply' (ψ : State M N) (s : Link M N → Bool) :
    kinetic M N ψ s = -∑ r, if IsFlippable r s then ψ (flip r s) else 0 :=
  haveI : Fact (1 < M) := ⟨one_lt_of_even⟩
  haveI : Fact (1 < N) := ⟨one_lt_of_even⟩
  kinetic_apply ψ s

/-- **Sublattice scars are states of the spin model.** A state is a sublattice scar if and only if
it is supported on the configurations in which the active plaquettes are flippable and, as a
function of their orientations, is an eigenvector of the sum of the spin flips that vanishes on the
configurations constant on the neighbours of an inactive plaquette. -/
theorem mem_sublatticeScars_iff {c : ZMod 2} {z : ℂ} {ψ : State M N} :
    ψ ∈ sublatticeScars M N c z ↔
      (∀ s, ψ s ≠ 0 → ∀ a : Active M N c, IsFlippable a.val s) ∧
        (fun σ ↦ ψ (linkConfig σ)) ∈ spinScars M N c z := by
  -- the kinetic operator on a state that vanishes where an inactive plaquette is flippable
  have hkin (h0 : ∀ r, color r ≠ c → ∀ s, IsFlippable r s → ψ s = 0) (σ : Finset (Active M N c)) :
      kinetic M N ψ (linkConfig σ) = -flipSum (fun σ ↦ ψ (linkConfig σ)) σ := by
    rw [kinetic_apply', flipSum_apply,
      ← Fintype.sum_subtype_add_sum_subtype (fun r ↦ color r = c),
      Fintype.sum_eq_zero (α := {r : ZMod M × ZMod N // ¬color r = c}) _ fun r ↦ ?_, add_zero]
    · refine congrArg _ (Fintype.sum_congr _ _ fun a ↦ ?_)
      rw [ite_eq_left (isFlippable_linkConfig σ a), flip_linkConfig]
    · split_ifs with h
      · exact h0 r.val r.property _ (isFlippable_flip.mpr h)
      · rfl
  rw [mem_sublatticeScars, mem_spinScars]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h0 (r : ZMod M × ZMod N) (hr : color r ≠ c) (s : Link M N → Bool)
        (hs : IsFlippable r s) : ψ s = 0 := by
      have h := DFunLike.congr_fun (h3 r hr) s
      rwa [potPlaquette_apply', ite_eq_left hs] at h
    refine ⟨fun s hs a ↦ ?_, ?_, fun b σ hσ ↦ ?_⟩
    · by_contra hf
      have h := DFunLike.congr_fun (h2 a.val a.property) s
      rw [potPlaquette_apply', ite_eq_right hf] at h
      exact hs h.symm
    · funext σ
      have h := DFunLike.congr_fun h1 (linkConfig σ)
      rw [hkin h0, Finsupp.smul_apply, smul_eq_mul] at h
      rw [Pi.smul_apply, smul_eq_mul]
      linear_combination -h
    · exact h0 b.val b.property _ ((isFlippable_linkConfig_of_inactive σ b.property).mpr hσ)
  · rintro ⟨h1, h2, h3⟩
    have h0 (r : ZMod M × ZMod N) (hr : color r ≠ c) (s : Link M N → Bool)
        (hs : IsFlippable r s) : ψ s = 0 := by
      by_contra h
      rw [eq_linkConfig (h1 s h)] at hs h
      exact h (h3 ⟨r, hr⟩ _ ((isFlippable_linkConfig_of_inactive _ hr).mp hs))
    refine ⟨Finsupp.ext fun s ↦ ?_, fun r hr ↦ Finsupp.ext fun s ↦ ?_,
      fun r hr ↦ Finsupp.ext fun s ↦ ?_⟩
    · by_cases hs : ∀ a : Active M N c, IsFlippable a.val s
      · rw [eq_linkConfig hs, hkin h0, h2, Finsupp.smul_apply]
        simp
      · have h4 : ψ s = 0 := by
          by_contra h
          exact hs (h1 s h)
        rw [Finsupp.smul_apply, h4, smul_zero, kinetic_apply', neg_eq_zero]
        refine sum_eq_zero fun r _ ↦ ?_
        split_ifs with hr
        · by_contra h
          have hc : color r = c := by
            by_contra hc
            exact h (h0 r hc _ (isFlippable_flip.mpr hr))
          refine hs fun a ↦ ?_
          have h5 := flip_linkConfig (univ.filter fun a : Active M N c ↦
            IsCounterclockwise a.val (flip r s)) ⟨r, hc⟩
          rw [← eq_linkConfig (h1 _ h), flip_flip] at h5
          rw [h5]
          exact isFlippable_linkConfig _ _
        · rfl
    · rw [potPlaquette_apply']
      split_ifs with hf
      · rfl
      · by_contra h
        exact hf (h1 s (Ne.symm h) ⟨r, hr⟩)
    · rw [potPlaquette_apply', Finsupp.zero_apply]
      split_ifs with hf
      · exact h0 r hr s hf
      · rfl

/-- **The sublattice scars as functions of the orientations of the active plaquettes.** -/
def scarEquiv (M N : ℕ) [NeZero M] [NeZero N] [Fact (2 ∣ M)] [Fact (2 ∣ N)] (c : ZMod 2) (z : ℂ) :
    sublatticeScars M N c z ≃ₗ[ℂ] spinScars M N c z where
  toFun ψ := ⟨fun σ ↦ ψ.val (linkConfig σ), (mem_sublatticeScars_iff.mp ψ.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨Finsupp.mapDomain linkConfig (Finsupp.equivFunOnFinite.symm φ.val), by
    rw [mem_sublatticeScars_iff]
    constructor
    · intro s hs a
      by_cases h : s ∈ Set.range (linkConfig : Finset (Active M N c) → Link M N → Bool)
      · obtain ⟨σ, rfl⟩ := h
        exact isFlippable_linkConfig σ a
      · exact absurd (Finsupp.mapDomain_of_notMem_range _ _ h) hs
    · simp only [Finsupp.mapDomain_apply_of_injective linkConfig_injective,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      exact φ.property⟩
  left_inv ψ := by
    refine Subtype.ext (Finsupp.ext fun s ↦ ?_)
    by_cases h : ∀ a : Active M N c, IsFlippable a.val s
    · rw [eq_linkConfig h, Finsupp.mapDomain_apply_of_injective linkConfig_injective]
      rfl
    · rw [Finsupp.mapDomain_of_notMem_range]
      · by_contra h1
        exact h ((mem_sublatticeScars_iff.mp ψ.property).1 s (Ne.symm h1))
      · rintro ⟨σ, rfl⟩
        exact h (isFlippable_linkConfig σ)
  right_inv φ := by
    refine Subtype.ext (funext fun σ ↦ ?_)
    exact Finsupp.mapDomain_apply_of_injective linkConfig_injective _ _

/-! ### The charge conjugation -/

omit [NeZero N] [Fact (2 ∣ N)] in
/-- **Half of the plaquettes are active.** -/
theorem two_mul_card_active [NeZero N] (c : ZMod 2) :
    2 * Fintype.card (Active M N c) = M * N := by
  have h1 : Fintype.card (Active M N c) =
      Fintype.card {r : ZMod M × ZMod N // ¬color r = c} := by
    refine Fintype.card_congr ((Equiv.addRight ((1, 0) : ZMod M × ZMod N)).subtypeEquiv ?_)
    rintro ⟨x, y⟩
    have h := color_add_one_left x y
    rw [Equiv.coe_addRight]
    change _ ↔ ¬color ((x, y) + (1, 0)) = c
    rw [Prod.mk_add_mk, add_zero, h, add_one_eq_iff_ne, not_not]
  have h2 := Fintype.card_subtype_compl fun r : ZMod M × ZMod N ↦ color r = c
  have h3 := Fintype.card_subtype_le fun r : ZMod M × ZMod N ↦ color r = c
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at h2 h3
  change _ = _ - Fintype.card (Active M N c) at h2
  change Fintype.card (Active M N c) ≤ _ at h3
  omega

/-- **The eigenvalues of `O_kin` on the sublattice scars are the integers `2k - M N / 2`**, and on
the sublattice scars with this eigenvalue the charge conjugation is the scalar `(-1)^k`. -/
theorem chargeConj_eq_of_mem_sublatticeScars_aux {c : ZMod 2} {k : ℕ} {ψ : State M N}
    (h : ψ ∈ sublatticeScars M N c (2 * k - Fintype.card (Active M N c))) :
    chargeConj ψ = (-1 : ℂ) ^ k • ψ := by
  obtain ⟨h1, h2, -⟩ := mem_sublatticeScars_iff.mp h
  rw [neg_sub] at h2
  have h3 := flipAll_eq_of_flipSum_eq h2
  refine Finsupp.ext fun s ↦ ?_
  rw [chargeConj_apply, Finsupp.smul_apply]
  by_cases hs : ∀ a : Active M N c, IsFlippable a.val s
  · rw [eq_linkConfig hs, not_linkConfig]
    exact congrFun h3 _
  · have h4 : ψ s = 0 := by
      by_contra h
      exact hs (h1 s h)
    have h5 : ψ (fun e ↦ !s e) = 0 := by
      by_contra h
      refine hs fun a ↦ ?_
      have h6 := h1 _ h a
      simpa [IsFlippable, IsClockwise, IsCounterclockwise, or_comm] using h6
    rw [h4, h5, smul_zero]

/-- The eigenvalues of `O_kin` on the sublattice scars are the integers `2k - M N / 2` with
`k ≤ M N / 2`. -/
theorem exists_eq_of_mem_sublatticeScars {c : ZMod 2} {z : ℂ} {ψ : State M N}
    (h : ψ ∈ sublatticeScars M N c z) (h0 : ψ ≠ 0) :
    ∃ k ≤ Fintype.card (Active M N c), z = 2 * k - Fintype.card (Active M N c) := by
  have h1 : (scarEquiv M N c z ⟨ψ, h⟩).val ≠ 0 := fun h2 ↦ h0 <| by
    have h3 : scarEquiv M N c z ⟨ψ, h⟩ = 0 := Subtype.ext h2
    exact congrArg Subtype.val ((scarEquiv M N c z).map_eq_zero_iff.mp h3)
  obtain ⟨k, hk, h2⟩ := exists_eq_of_flipSum_eq (scarEquiv M N c z ⟨ψ, h⟩).property.1 h1
  exact ⟨k, hk, by linear_combination -h2⟩

/-- The number of active plaquettes is twice `M N / 4`. -/
theorem card_active_eq (c : ZMod 2) : Fintype.card (Active M N c) = 2 * (M * N / 4) := by
  obtain ⟨m, hm⟩ : 2 ∣ M := Fact.out
  obtain ⟨n, hn⟩ : 2 ∣ N := Fact.out
  have h : M * N = 4 * (m * n) := by rw [hm, hn]; ring
  have h1 := two_mul_card_active (M := M) (N := N) c
  omega

/-- **The charge conjugation of the sublattice scars with `O_kin = 0`.** On every sublattice scar
with `O_kin = 0`, on every torus with even dimensions, the charge conjugation has the eigenvalue
`(-1)^{Lx Ly / 4}`. For the scars that are products of short singlets this is stated with its proof
in arXiv:2311.06773v1, lines 526–531; for the other scars it is an observation there on small
lattices, lines 606–608, "though we do not have an analytic proof in this case". -/
theorem chargeConj_eq_of_mem_sublatticeScars {c : ZMod 2} {ψ : State M N}
    (h : ψ ∈ sublatticeScars M N c 0) : chargeConj ψ = (-1 : ℂ) ^ (M * N / 4) • ψ := by
  refine chargeConj_eq_of_mem_sublatticeScars_aux (c := c) ?_
  rw [card_active_eq]
  convert h
  push_cast
  ring

/-- **The charge conjugation of the sublattice scars with `O_kin = ±2`** is `-(-1)^{Lx Ly / 4}`.
Source: arXiv:2311.06773v1, lines 749–751, where the values `-1` for `Ly = 4` and `1` for the
`6 × 6` lattice are reported. -/
theorem chargeConj_eq_of_mem_sublatticeScars_two {c : ZMod 2} {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    {ψ : State M N} (h : ψ ∈ sublatticeScars M N c (2 * ε)) :
    chargeConj ψ = (-(-1 : ℂ) ^ (M * N / 4)) • ψ := by
  rcases hε with rfl | rfl
  · rw [show (-(-1 : ℂ) ^ (M * N / 4)) = (-1) ^ (M * N / 4 + 1) by ring]
    refine chargeConj_eq_of_mem_sublatticeScars_aux (c := c) ?_
    rw [card_active_eq]
    convert h
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, M * N / 4 = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      have h1 := two_mul_card_active (M := M) (N := N) c
      have h2 := card_active_eq (M := M) (N := N) c
      have h3 := Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
      omega
    rw [hk, show (-(-1 : ℂ) ^ (k + 1)) = (-1) ^ k by ring]
    refine chargeConj_eq_of_mem_sublatticeScars_aux (c := c) ?_
    rw [card_active_eq, hk]
    convert h
    push_cast
    ring

/-! ### The Gauss law and the winding numbers -/

/-- **The sublattice scars satisfy the Gauss law without charges.** This holds for every state in
which the plaquettes of one sublattice are flippable. Source of the Gauss law:
arXiv:2311.06773v1, `eq:GL` and lines 255–257. -/
theorem gauss_eq_zero_of_mem_sublatticeScars {c : ZMod 2} {z : ℂ} {ψ : State M N}
    (h : ψ ∈ sublatticeScars M N c z) (r : ZMod M × ZMod N) : gauss r ψ = 0 := by
  obtain ⟨h1, -⟩ := mem_sublatticeScars_iff.mp h
  refine Finsupp.ext fun s ↦ ?_
  simp only [gauss, Fintype.sum_bool, LinearMap.add_apply, LinearMap.sub_apply,
    Finsupp.add_apply, Finsupp.sub_apply, electricField_apply, Finsupp.zero_apply]
  by_cases hs : ψ s = 0
  · simp [hs]
  · rw [eq_linkConfig (h1 s hs)]
    generalize univ.filter (fun a : Active M N c ↦ IsCounterclockwise a.val s) = σ
    obtain ⟨x, y⟩ := r
    obtain ⟨x, rfl⟩ : ∃ u, x = u + 1 := ⟨x - 1, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ u, y = u + 1 := ⟨y - 1, by ring⟩
    simp only [rectDown_add_one, rectLeft_add_one, ite_true, Bool.false_eq_true, ite_false]
    by_cases hc : color (x, y) = c
    · have h2 : color (x + 1, y + 1) = c := by
        rw [color_add_one_left, color_add_one_right, add_assoc, CharTwo.add_self_eq_zero, add_zero,
          hc]
      rw [linkConfig_bottom _ _ _ h2, linkConfig_left _ _ _ h2, linkConfig_top _ _ _ hc,
        linkConfig_right _ _ _ hc]
      by_cases p : IsUp σ (x, y) <;> by_cases q : IsUp σ (x + 1, y + 1) <;> simp [p, q]
    · have h2 : color (x + 1, y) = c := by rwa [color_add_one_left, add_one_eq_iff_ne]
      have h3 : color (x, y + 1) = c := by rwa [color_add_one_right, add_one_eq_iff_ne]
      rw [linkConfig_top _ _ _ h2, linkConfig_left _ _ _ h2, linkConfig_bottom _ _ _ h3,
        linkConfig_right _ _ _ h3]
      by_cases p : IsUp σ (x + 1, y) <;> by_cases q : IsUp σ (x, y + 1) <;> simp [p, q]

/-- **The winding numbers of the sublattice scars are zero.** Source of the winding numbers:
arXiv:2311.06773v1, lines 233–237. -/
theorem winding_eq_zero_of_mem_sublatticeScars {c : ZMod 2} {z : ℂ} {ψ : State M N}
    (h : ψ ∈ sublatticeScars M N c z) (μ : Bool) : winding μ ψ = 0 := by
  obtain ⟨h1, -⟩ := mem_sublatticeScars_iff.mp h
  -- a function with opposite values at the two sides of every active plaquette has sum zero
  have key (f : ZMod M × ZMod N → ℂ) (w : ZMod M × ZMod N)
      (hw : ∀ r, color (r + w) = color r + 1) (hf : ∀ r, color r = c → f (r + w) = -f r) :
      ∑ r, f r = 0 := by
    rw [← sum_filter_add_sum_filter_not univ (fun r ↦ color r = c), sum_filter, sum_filter,
      ← Equiv.sum_comp (Equiv.addRight w) fun r ↦ if ¬color r = c then f r else 0,
      ← sum_add_distrib]
    refine sum_eq_zero fun r _ ↦ ?_
    have h2 : color (r + w) = c ↔ ¬color r = c := by rw [hw, add_one_eq_iff_ne]
    by_cases hr : color r = c
    · simp [h2, hr, hf r hr]
    · simp [h2, hr]
  refine Finsupp.ext fun s ↦ ?_
  simp only [winding, LinearMap.smul_apply, LinearMap.sum_apply, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, electricField_apply, Finsupp.zero_apply]
  by_cases hs : ψ s = 0
  · simp [hs]
  · rw [eq_linkConfig (h1 s hs), ← sum_mul]
    generalize univ.filter (fun a : Active M N c ↦ IsCounterclockwise a.val s) = σ
    cases μ
    · rw [key _ (0, 1)
        (by rintro ⟨x, y⟩; rw [Prod.mk_add_mk, add_zero]; exact color_add_one_right x y)]
      · simp
      · rintro ⟨x, y⟩ hr
        rw [Prod.mk_add_mk, add_zero, linkConfig_top _ _ _ hr, linkConfig_bottom _ _ _ hr]
        by_cases p : IsUp σ (x, y) <;> simp [p] <;> ring
    · rw [key _ (1, 0)
        (by rintro ⟨x, y⟩; rw [Prod.mk_add_mk, add_zero]; exact color_add_one_left x y)]
      · simp
      · rintro ⟨x, y⟩ hr
        rw [Prod.mk_add_mk, add_zero, linkConfig_right _ _ _ hr, linkConfig_left _ _ _ hr]
        by_cases p : IsUp σ (x, y) <;> simp [p] <;> ring

end Reduction

end QuantumLink

end LGT

end
