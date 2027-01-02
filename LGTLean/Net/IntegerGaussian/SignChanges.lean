/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Duality
import LGTLean.Net.IsingExponential

/-!
# Changes of sign for a pair of height fields

Write the two fields as half the sum and half the difference of two
new fields. Their signs can be changed independently without leaving
the integer lattice. At the sites pinned to zero in the second copy
tie the two signs together. This is the duplicate-variable method of
Ginibre, as in `LGTLean.Net.Ginibre`, applied here to unbounded heights.
-/

open Finset LGT.Ising

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*}

/-- A configuration of two height fields. -/
abbrev Copies (ι : Type*) := (ι → ℤ) × (ι → ℤ)

/-- The sum and the difference, indexed by `false` and `true`. -/
def sumDiff (p : Copies ι) (i : ι) (b : Bool) : ℝ :=
  if b then embed p.1 i - embed p.2 i else embed p.1 i + embed p.2 i

/-- Pin the second copy at all sites of `D`. -/
def Pinned (D : Finset ι) (y : ι → ℤ) : Prop := ∀ i ∈ D, y i = 0

variable [DecidableEq ι]

/-- At a pin both fields use the same sign. -/
def signIndex (D : Finset ι) (i : ι) (b : Bool) : ι × Bool :=
  (i, if i ∈ D then false else b)

def changeSigns (D : Finset ι) (σ : ι × Bool → ℤˣ) (p : Copies ι) : Copies ι :=
  (fun i ↦ (σ (i, false) : ℤ) *
    if σ (i, false) = σ (signIndex D i true) then p.1 i else p.2 i,
   fun i ↦ (σ (i, false) : ℤ) *
    if σ (i, false) = σ (signIndex D i true) then p.2 i else p.1 i)

theorem changeSigns_involutive (D : Finset ι) (σ : ι × Bool → ℤˣ) :
    Function.Involutive (changeSigns D σ) := by
  intro p
  apply Prod.ext <;> funext i <;>
    rcases Int.units_eq_one_or (σ (i, false)) with h | h <;>
    simp only [changeSigns, h] <;> split <;> simp

/-- A permutation of the two integer fields. -/
def signPerm (D : Finset ι) (σ : ι × Bool → ℤˣ) : Equiv.Perm (Copies ι) :=
  (changeSigns_involutive D σ).toPerm

theorem pinned_signPerm (D : Finset ι) (σ : ι × Bool → ℤˣ) (p : Copies ι) :
    Pinned D (signPerm D σ p).2 ↔ Pinned D p.2 := by
  have hh (i : ι) (hi : i ∈ D) : (signPerm D σ p).2 i = (σ (i, false) : ℤ) * p.2 i := by
    change (changeSigns D σ p).2 i = _
    simp [changeSigns, signIndex, hi]
  unfold Pinned
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hh i hi]; simp

theorem sumDiff_signPerm (D : Finset ι) (σ : ι × Bool → ℤˣ) (p : Copies ι) (i : ι) (b : Bool) :
    sumDiff (signPerm D σ p) i b = (σ (signIndex D i b) : ℤ) * sumDiff p i b := by
  change sumDiff (changeSigns D σ p) i b = _
  have hf : signIndex D i false = (i, false) := by simp [signIndex]
  cases b <;>
    rcases Int.units_eq_one_or (σ (i, false)) with h | h <;>
    rcases Int.units_eq_one_or (σ (signIndex D i true)) with k | k <;>
    simp [sumDiff, embed, changeSigns, hf, h, k] <;> ring

/-- The signs which make both fields nonnegative. -/
def orient (p : Copies ι) (z : ι × Bool) : ℤˣ :=
  if sumDiff p z.1 z.2 < 0 then -1 else 1

theorem sumDiff_orient (D : Finset ι) {p : Copies ι} (hp : Pinned D p.2)
    (i : ι) (b : Bool) :
    sumDiff (signPerm D (orient p) p) i b = |sumDiff p i b| := by
  have he : orient p (signIndex D i b) = orient p (i, b) := by
    by_cases h : i ∈ D
    · simp [signIndex, orient, sumDiff, embed, h, hp i h]
    simp [signIndex, h]
  rw [sumDiff_signPerm, he]
  by_cases h : sumDiff p i b < 0
  · simp [orient, h, abs_of_neg h]
  simp [orient, h, abs_of_nonneg (not_lt.mp h)]

variable [Fintype ι]

theorem isPositive_sumDiff (D : Finset ι) {p : Copies ι} (hp : Pinned D p.2)
    (i : ι) (b : Bool) :
    IsPositive fun σ ↦ sumDiff (signPerm D (orient p * σ) p) i b := by
  have he : (fun σ ↦ sumDiff (signPerm D (orient p * σ) p) i b) =
      fun σ ↦ |sumDiff p i b| * spin {signIndex D i b} σ := by
    funext σ
    rw [← sumDiff_orient D hp i b, sumDiff_signPerm, sumDiff_signPerm]
    simp [spin]
    ring
  rw [he]
  exact (isPositive_spin _).smul (abs_nonneg _)

end ManyBody.IntegerGaussian
