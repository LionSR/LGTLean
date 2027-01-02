/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HypercubicSymmetry
import LGTLean.Reduction.BlochRepresentative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Functions of the cosines of the momenta

Let `F` be a function on `ℝ^D` with the period `2π` in every variable that is invariant under
reflections `k_i ↦ -k_i` and permutations of the coordinates (`IsHypercubic F`). Then `F x` depends
only on the numbers `cos x_i`; in particular `F x = F y` with `y_i = arccos (cos x_i) ∈ [0, π]`.
This is applied to the characteristic polynomial of a family `M` of matrices with a periodic
Hermitian representative `N` (`IsBlochRepresentative M N`).

## Main definitions

* `LGT.foldMomentum`.

## Main results

* `LGT.IsHypercubic.eq_of_cos`, `LGT.IsBlochRepresentative.fold`.
-/

open Matrix Finset

noncomputable section

namespace LGT

variable {D : ℕ} {X : Type*} {F : (Fin D → ℝ) → X}

/-- The momentum in `[0, π]^D` with the same cosines as `x`. -/
def foldMomentum (x : Fin D → ℝ) (i : Fin D) := Real.arccos (Real.cos (x i))

@[simp] theorem cos_foldMomentum (x : Fin D → ℝ) (i : Fin D) :
    Real.cos (foldMomentum x i) = Real.cos (x i) :=
  Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-- A periodic function invariant under reflections of the coordinates takes the same value at two
points with the same cosines. -/
theorem IsHypercubic.eq_of_cos (h : IsHypercubic F)
    (hp : ∀ x (n : Fin D → ℤ), F (fun i ↦ x i + 2 * Real.pi * n i) = F x)
    {x y : Fin D → ℝ} (he : ∀ i, Real.cos (x i) = Real.cos (y i)) :
    F x = F y := by
  choose n hn using fun i ↦ Real.cos_eq_cos_iff.mp (he i)
  let s := univ.filter (fun i ↦ y i ≠ 2 * n i * Real.pi + x i)
  rw [← h.signs x s, ← hp _ n]
  congr 1
  funext i
  simp only [s, mem_filter, mem_univ, true_and]
  split
  next h => rw [(hn i).resolve_left h]; ring
  next h => rw [not_ne_iff.mp h]; ring

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
  {M N : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- The characteristic polynomial of `M` has the period `2π` in every real momentum. -/
theorem IsBlochRepresentative.periodic_charpoly (h : IsBlochRepresentative M N)
    (x : Fin D → ℝ) (n : Fin D → ℤ) :
    (M fun i ↦ ((x i + 2 * Real.pi * n i : ℝ) : ℂ)).charpoly =
      (M fun i ↦ x i).charpoly := by
  rw [← h.charpoly, ← h.charpoly]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, h.periodic]

/-- If the characteristic polynomial of `M` is invariant under reflections and permutations, the
matrix `N` at the momentum `foldMomentum x` has the characteristic polynomial of `M x`. -/
theorem IsBlochRepresentative.fold (h : IsBlochRepresentative M N)
    (hs : IsHypercubic (fun k : Fin D → ℝ ↦ (M fun i ↦ k i).charpoly)) (x : Fin D → ℝ) :
    (N fun i ↦ foldMomentum x i).charpoly = (M fun i ↦ x i).charpoly :=
  (h.charpoly _).trans (hs.eq_of_cos h.periodic_charpoly (cos_foldMomentum x))

end LGT

end
