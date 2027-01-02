/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteSymmetry
import LGTLean.Net.AnalyticPairModes
import LGTLean.Reduction.AnalyticBand

/-!
# The glueball matrix on the diagonal of momentum space

*Setting.* `M(k)` is a matrix on the oriented planes of `ℤ^D` at the momentum `k`, for instance that
of one glueball in infinite volume, and `N(k)` is an analytic, `2π`-periodic matrix, Hermitian for
real `k`, with the same characteristic polynomial at every real `k` (`IsBlochRepresentative M N`).
`N` is covariant under permutations and reflections of the axes and under reversal of the
orientation (`IsSymmetricSymbol`, `PlaquetteSymmetry.lean`).

A momentum `(t, …, t)` is fixed by all permutations of the axes. Hence `N(t, …, t)` commutes with
their action on the oriented planes, and is given by five real numbers `x, y, z, u, v`
(`diagonalCoefficients`): on even vectors it is `x + y F₊ F₊ᴴ + z J` and on odd vectors
`u + v F₋ F₋ᴴ`, where `F₊` and `F₋` are the unsigned and signed incidence matrices of planes and
axes and `J` is the matrix with all entries one. Its eigenvalues are at most five explicit linear
functions of these numbers (`ManyBody.PairMode.energy`), three even and two odd. They are analytic
and `2π`-periodic functions of `t`.

## Main definitions

* `LGT.YangMills.diagonalCoefficients`: the five numbers as functions of `t`.

## Main results

* `LGT.YangMills.IsSymmetricSymbol.diagonal`: the form of the matrix.
* `LGT.YangMills.IsSymmetricSymbol.charpoly_diagonal`: the characteristic polynomial of
  `M(t, …, t)`.
* `LGT.YangMills.analytic_diagonal_energy`, `LGT.YangMills.periodic_diagonal_energy`.
-/

open Matrix ManyBody ManyBody.ArrowPair ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}
  {M N : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
  {x : ℝ}

/-- An oriented plane is an ordered pair of axes, and a permutation `σ` of the axes acts on it by
`σ` on both members. -/
theorem axes_endpoints (σ : Equiv.Perm (Fin D)) (p : ArrowPair (Fin D)) :
    src (axisOrientedPair σ p) = σ (src p) ∧ dst (axisOrientedPair σ p) = σ (dst p) := by
  change src (axisPair σ p.1, axisSign σ p.1 p.2) = _ ∧
    dst (axisPair σ p.1, axisSign σ p.1 p.2) = _
  by_cases h : σ p.1.val.1 < σ p.1.val.2 <;> cases hp : p.2 <;>
    simp [src, dst, axisSign, axisPair, h, hp]

/-- The five real coefficients of the matrix `N(t, …, t)` in the algebra of the matrices on oriented
planes that commute with the permutations of the axes and the reversal of the orientation. -/
def diagonalCoefficients (N : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
    (t : ℝ) : PairCoefficients :=
  pairCoefficients (N fun _ ↦ t)

namespace IsSymmetricSymbol

variable (hs : IsSymmetricSymbol Prod.fst axisOrientedPair reflectionPair (reversePair D) N)

include hs

/-- On the diagonal of momentum space the matrix `N(t, …, t)` is the matrix `pairOperator` of its
five real coefficients. -/
theorem diagonal (hN : IsBlochRepresentative M N) (t : ℝ) :
    (N fun _ ↦ t) = pairOperator (Fin D) (diagonalCoefficients N t) := by
  refine eq_pairOperator (hN.hermitian fun _ ↦ t) ?_ (hs.reverse fun _ ↦ t)
  intro σ p q u v hu₁ hu₂ hv₁ hv₂
  have h1 : axisOrientedPair σ p = u := ArrowPair.ext
    ((axes_endpoints σ p).1.trans hu₁) ((axes_endpoints σ p).2.trans hu₂)
  have h2 : axisOrientedPair σ q = v := ArrowPair.ext
    ((axes_endpoints σ q).1.trans hv₁) ((axes_endpoints σ q).2.trans hv₂)
  have h := hs.axes σ (fun _ ↦ t) p q
  rw [h1, h2, one_mul, mul_one] at h
  exact h.symm

/-- For `D ≥ 2` the characteristic polynomial of `M(t, …, t)` is that of the five coefficients: the
product over the at most five linear combinations of them, with the dimensions of the five
representations as multiplicities. -/
theorem charpoly_diagonal (hN : IsBlochRepresentative M N) (hD : 2 ≤ D) (t : ℝ) :
    (M fun _ ↦ (t : ℂ)).charpoly = polynomial D (diagonalCoefficients N t) := by
  rw [← hN.charpoly (fun _ ↦ t), hs.diagonal hN,
    charpoly_pairOperator (by simpa using hD), Fintype.card_fin]

end IsSymmetricSymbol

/-- Each of the five energies on the diagonal is a real analytic function of `t`. -/
theorem analytic_diagonal_energy (hN : IsBlochRepresentative M N) (j : PairMode) (t : ℝ) :
    AnalyticAt ℝ (fun x ↦ energy D (diagonalCoefficients N x) j) t := by
  have h : AnalyticAt ℝ (fun (x : ℝ) (_ : Fin D) ↦ x) t :=
    analyticAt_pi_iff.mpr fun _ ↦ analyticAt_id
  exact analyticAt_pair_energy (F := fun x ↦ N fun _ ↦ x)
    (fun p q ↦ (hN.analytic_real p q _).comp h) D j

/-- Each of the five energies on the diagonal has the period `2π` in `t`. -/
theorem periodic_diagonal_energy (hN : IsBlochRepresentative M N) (j : PairMode) :
    Function.Periodic (fun x ↦ energy D (diagonalCoefficients N x) j) (2 * Real.pi) := by
  intro t
  have hp := hN.periodic (fun _ ↦ (t : ℂ)) (fun _ ↦ 1)
  simp only [Int.cast_one, mul_one] at hp
  simp only [diagonalCoefficients, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, hp]

end LGT.YangMills

end
