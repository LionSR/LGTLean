/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Divergence

/-!
# An integral Coulomb field on a cube

With unit positive charges in the left half and unit negative charges in the right
half of an even cube, the electric flux through every central link is half the side
length. For an odd cube the middle layer is neutral. The orientation is that of
arXiv:1503.02312v2, lines 749–752, on the box of arXiv:1804.02082, lines 150–188.
The field in this file solves the discrete Poisson equation for this
charge pattern.
-/

open Finset

namespace LGT.CompactQED

variable {L d : ℕ} (μ : Fin d)

/-- The horizontal field rises by one at every layer on the left and falls by
one at every layer on the right. -/
def slabField (e : HypercubicOpenLink L d) : ℤ :=
  if e.val.2 = μ then
    (min ((e.val.1 μ).val + 1) (L - ((e.val.1 μ).val + 1)) : ℕ) else 0

/-- The potential is minus the partial sum of the fluxes along a row. -/
def slabPotential (x : Fin d → Fin L) : ℤ :=
  -∑ j ∈ range (x μ).val, ((min (j + 1) (L - (j + 1)) : ℕ) : ℤ)

/-- The slab field is an integer gradient on the full cube. -/
theorem slabField_eq_gradient (e : HypercubicOpenLink L d) :
    slabField μ e = slabPotential μ ((hypercubicOpen L d).src e) -
      slabPotential μ ((hypercubicOpen L d).dst e) := by
  rcases e with ⟨⟨x, i⟩, h⟩
  by_cases hi : i = μ
  · subst i
    simp [slabField, slabPotential, Finset.sum_range_succ]
  · simp [slabField, slabPotential, hi, Ne.symm hi]

theorem sum_slabField_src (x : Fin d → Fin L) :
    (∑ e, if (hypercubicOpen L d).src e = x then slabField μ e else 0) =
      ((min ((x μ).val + 1) (L - ((x μ).val + 1)) : ℕ) : ℤ) := by
  by_cases h : (x μ).val + 1 < L
  · let e : HypercubicOpenLink L d := ⟨(x, μ), h⟩
    rw [Finset.sum_eq_single_of_mem e (mem_univ _)]
    · simp [slabField, e]
    · rintro ⟨⟨y, i⟩, hi⟩ _ hne
      by_cases hy : y = x
      · have : i ≠ μ := fun h' ↦ hne (Subtype.ext (Prod.ext hy h'))
        simp [slabField, this]
      · simp [hy]
  · rw [Finset.sum_eq_zero]
    · omega
    · rintro ⟨⟨y, i⟩, hi⟩ _
      by_cases hy : y = x
      · have : i ≠ μ := by
          intro h'
          subst i y
          exact h hi
        simp [slabField, this]
      · simp [hy]

theorem sum_slabField_dst (x : Fin d → Fin L) :
    (∑ e, if (hypercubicOpen L d).dst e = x then slabField μ e else 0) =
      ((min (x μ).val (L - (x μ).val) : ℕ) : ℤ) := by
  by_cases h : 0 < (x μ).val
  · let y : Fin d → Fin L := Function.update x μ ⟨(x μ).val - 1, by omega⟩
    have hy : (y μ).val = (x μ).val - 1 := by simp [y]
    have hyL : (y μ).val + 1 < L := by omega
    let e : HypercubicOpenLink L d := ⟨(y, μ), hyL⟩
    have he : hypercubicOpenStep y μ hyL = x := by
      funext i
      by_cases hi : i = μ
      · subst i
        apply Fin.ext
        rw [hypercubicOpenStep_self]
        omega
      · simp [hi, y]
    rw [Finset.sum_eq_single_of_mem e (mem_univ _)]
    · simp [e, he, slabField, show (y μ).val + 1 = (x μ).val by omega]
    · rintro ⟨⟨z, i⟩, hi⟩ _ hne
      change (z i).val + 1 < L at hi
      by_cases h' : i = μ
      · subst i
        have hne' : hypercubicOpenStep z μ hi ≠ x := fun hz ↦
          hne (Subtype.ext (Prod.ext (hypercubicOpenStep_injective (hz.trans he.symm)) rfl))
        simp [hne']
      · simp [slabField, h']
  · rw [Finset.sum_eq_zero]
    · omega
    · rintro ⟨⟨y, i⟩, hi⟩ _
      change (y i).val + 1 < L at hi
      by_cases h' : i = μ
      · subst i
        have hne : hypercubicOpenStep y μ hi ≠ x := by
          intro hx
          have he := congrArg (fun z : Fin d → Fin L ↦ (z μ).val) hx
          simp only [hypercubicOpenStep_self] at he
          omega
        simp [hne]
      · simp [slabField, h']

/-- The magnitude of every static charge is at most one. -/
theorem abs_divergence_slabField_le (x : Fin d → Fin L) :
    |(hypercubicOpen L d).divergence (slabField μ) x| ≤ 1 := by
  rw [Lattice.divergence, sum_slabField_src, sum_slabField_dst]
  rw [abs_le]
  constructor <;> omega

/-- On an even cube the two halves have opposite unit charges. -/
theorem divergence_slabField_even (m : ℕ) (x : Fin d → Fin (2 * m)) :
    (hypercubicOpen (2 * m) d).divergence (slabField μ) x =
      if (x μ).val < m then 1 else -1 := by
  rw [Lattice.divergence, sum_slabField_src, sum_slabField_dst]
  split <;> omega

end LGT.CompactQED
