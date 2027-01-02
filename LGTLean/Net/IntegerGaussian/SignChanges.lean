/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Duality
import LGTLean.Net.IsingExponential

/-!
# Sign changes of the sum and the difference of two integer fields

For two integer fields `x, y` on a set `ι` consider the sums `x_i + y_i` and the differences
`x_i - y_i`. At every site their signs can be changed independently, and the new pair of sums and
differences still comes from two integer fields: the four choices give `(x, y)`, `(y, x)`,
`(-x, -y)` and `(-y, -x)` at that site. Let `D` be a finite set of sites at which the second field
is zero. There the sum and the difference are equal, and one uses the same sign for both, so that
the second field stays zero on `D`. For every family of signs this defines a permutation
`signPerm D σ` of the pairs of fields.

Starting from the pair for which all sums and differences are nonnegative (`orient`), each sum and
each difference becomes, as a function of the signs, a nonnegative multiple of one Ising spin. In
the sense of `LGT.Ising.IsPositive`, it is a combination of products of spins with nonnegative
coefficients. This is the duplicate-variable method of Ginibre, as in `LGTLean.Net.Ginibre`,
applied to unbounded heights.

## Main definitions

* `ManyBody.IntegerGaussian.sumDiff`: the sum and the difference at a site.
* `ManyBody.IntegerGaussian.signPerm`: the permutation of the pairs given by a family of signs.

## Main results

* `ManyBody.IntegerGaussian.sumDiff_signPerm`: its action on sums and differences.
* `ManyBody.IntegerGaussian.isPositive_sumDiff`: positivity as a function of the signs.
-/

open Finset LGT.Ising

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*}

/-- Pairs of integer height fields on the set `ι`. -/
abbrev Copies (ι : Type*) := (ι → ℤ) × (ι → ℤ)

/-- At the site `i`, the sum of the two fields for `b = false` and their difference for
`b = true`. -/
def sumDiff (p : Copies ι) (i : ι) (b : Bool) : ℝ :=
  if b then embed p.1 i - embed p.2 i else embed p.1 i + embed p.2 i

/-- The height field `y` vanishes at all sites of `D`. -/
def Pinned (D : Finset ι) (y : ι → ℤ) : Prop := ∀ i ∈ D, y i = 0

variable [DecidableEq ι]

/-- The index of the sign that multiplies the sum (`b = false`) or the difference (`b = true`) at
`i`. At the sites of `D` the two indices coincide. -/
def signIndex (D : Finset ι) (i : ι) (b : Bool) : ι × Bool :=
  (i, if i ∈ D then false else b)

/-- The pair of integer fields obtained by multiplying the sums and the differences of `p` by the
signs `σ`, with the same sign for both at the sites of `D`. -/
def changeSigns (D : Finset ι) (σ : ι × Bool → ℤˣ) (p : Copies ι) : Copies ι :=
  (fun i ↦ (σ (i, false) : ℤ) *
    if σ (i, false) = σ (signIndex D i true) then p.1 i else p.2 i,
   fun i ↦ (σ (i, false) : ℤ) *
    if σ (i, false) = σ (signIndex D i true) then p.2 i else p.1 i)

/-- Applying the same family of signs twice gives back the original pair of fields. -/
theorem changeSigns_involutive (D : Finset ι) (σ : ι × Bool → ℤˣ) :
    Function.Involutive (changeSigns D σ) := by
  intro p
  apply Prod.ext <;> funext i <;>
    rcases Int.units_eq_one_or (σ (i, false)) with h | h <;>
    simp only [changeSigns, h] <;> split <;> simp

/-- The map `changeSigns D σ` as a permutation of the pairs of integer fields. -/
def signPerm (D : Finset ι) (σ : ι × Bool → ℤˣ) : Equiv.Perm (Copies ι) :=
  (changeSigns_involutive D σ).toPerm

/-- The permutation `signPerm D σ` preserves the condition that the second field vanishes on `D`. -/
theorem pinned_signPerm (D : Finset ι) (σ : ι × Bool → ℤˣ) (p : Copies ι) :
    Pinned D (signPerm D σ p).2 ↔ Pinned D p.2 := by
  have hh (i : ι) (hi : i ∈ D) : (signPerm D σ p).2 i = (σ (i, false) : ℤ) * p.2 i := by
    change (changeSigns D σ p).2 i = _
    simp [changeSigns, signIndex, hi]
  unfold Pinned
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hh i hi]; simp

/-- Under `signPerm D σ` the sum and the difference at `i` are multiplied by their signs. -/
theorem sumDiff_signPerm (D : Finset ι) (σ : ι × Bool → ℤˣ) (p : Copies ι) (i : ι) (b : Bool) :
    sumDiff (signPerm D σ p) i b = (σ (signIndex D i b) : ℤ) * sumDiff p i b := by
  change sumDiff (changeSigns D σ p) i b = _
  have hf : signIndex D i false = (i, false) := by simp [signIndex]
  cases b <;>
    rcases Int.units_eq_one_or (σ (i, false)) with h | h <;>
    rcases Int.units_eq_one_or (σ (signIndex D i true)) with k | k <;>
    simp [sumDiff, embed, changeSigns, hf, h, k] <;> ring

/-- The family of signs for which all sums and differences of `p` become nonnegative: the sign is
`-1` where the sum or difference is negative, and `1` otherwise. -/
def orient (p : Copies ι) (z : ι × Bool) : ℤˣ :=
  if sumDiff p z.1 z.2 < 0 then -1 else 1

/-- If the second field vanishes on `D`, the signs `orient p` replace every sum and difference by
its absolute value. -/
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

/-- If the second field vanishes on `D`, each sum and each difference, as a function of the family
of signs `σ` applied after `orient p`, is a combination of products of spins with nonnegative
coefficients. -/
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
