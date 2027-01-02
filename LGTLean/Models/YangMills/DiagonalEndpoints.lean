/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SymmetricDiagonal
import LGTLean.Net.PairReversal

/-!
# Degeneracies of the glueball matrix at `k = 0` and `k = (π, …, π)`

*Setting.* `N(k)` is the Hermitian analytic matrix on the oriented planes with the spectrum of the
glueball matrix `M(k)` (`IsBlochRepresentative M N`), covariant under permutations and reflections
of the axes and reversal of the orientation (`IsSymmetricSymbol`). On the diagonal `k = (t, …, t)`
it has five real coefficients `x, y, z, u, v`: it is `x + y F₊ F₊ᴴ + z J` on even vectors and
`u + v F₋ F₋ᴴ` on odd ones (`SymmetricDiagonal.lean`).

The momenta `0` and `(π, …, π)` are fixed by all reflections. The reflection of an axis reverses the
plaquettes containing it and shifts their corner, which gives the factor `e^{-i k_i}`, equal to `1`
at `0` and to `-1` at `(π, …, π)`. Consequently

* at `k = 0`, `v = 0`: the odd part is the scalar `u`;
* at `k = (π, …, π)`, `y = z = 0`: the even part is the scalar `x`.

This holds for the exact matrix, without an expansion in the coupling.

## Main results

* `LGT.YangMills.IsSymmetricSymbol.odd_rest`, `LGT.YangMills.IsSymmetricSymbol.even_corner`.
-/

open Matrix ManyBody ManyBody.ArrowPair ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}
  {M N : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
  {x : ℝ}

private theorem exists_axis_outside {p q : Plane D} (hpq : p ≠ q) :
    ∃ i, (i = q.val.1 ∨ i = q.val.2) ∧ ¬(i = p.val.1 ∨ i = p.val.2) := by
  by_contra! h
  have h1 := h q.val.1 (.inl rfl)
  have h2 := h q.val.2 (.inr rfl)
  have h3 := p.property
  have h4 := q.property
  exact hpq (Subtype.ext (Prod.ext (by grind) (by grind)))

namespace IsSymmetricSymbol

variable (hs : IsSymmetricSymbol Prod.fst axisOrientedPair reflectionPair (reversePair D) N)

include hs

private theorem sampled (hN : IsBlochRepresentative M N) (t : ℝ) (p q : ArrowPair (Fin D)) :
    (N fun _ ↦ t) p q = (sample (N fun _ ↦ t) (same p q) (opposite p q) : ℂ) := by
  exact (congrArg (fun A ↦ A p q) (hs.diagonal hN t)).trans (pairOperator_entries _ p q)

/-- Reversal of one face for the two fixed points of the reflections. -/
private theorem reverse_at (t : ℝ)
    (h : ∀ i, (N fun μ ↦ reflectMomentum i (fun _ ↦ t) μ) = N (fun _ ↦ t))
    {e : ℝ} (he : Complex.exp (Complex.I * (-(t : ℂ))) = (e : ℂ)) (he' : e * e = 1)
    (p q : ArrowPair (Fin D)) (hpq : p.1 ≠ q.1) :
    (N fun _ ↦ t) p (ArrowPair.reverse q) = (e : ℂ) * (N fun _ ↦ t) p q := by
  obtain ⟨i, hq, hp⟩ := exists_axis_outside hpq
  have h₁ := hs.reflect i (fun _ ↦ t) p q
  have h₂ : reflectionPair i p = p := by
    change (p.1, plaquetteReversalAt i p.1 p.2) = p
    simp [plaquetteReversalAt, hp]
  have h₃ : reflectionPair i q = ArrowPair.reverse q := by
    change (q.1, plaquetteReversalAt i q.1 q.2) = ArrowPair.reverse q
    simp [plaquetteReversalAt, hq, ArrowPair.reverse]
  dsimp only at h₁
  rw [h i, h₂, h₃, blochReflectionPhase, blochReflectionPhase, ite_eq_left hq, ite_eq_right hp,
    he, one_mul] at h₁
  rw [← h₁, mul_left_comm, ← Complex.ofReal_mul, he', Complex.ofReal_one, mul_one]

/-- At `k = 0` the coefficient `v` vanishes, so that the two odd energies on the diagonal
coincide. -/
theorem odd_rest (hN : IsBlochRepresentative M N) : (diagonalCoefficients N 0).v = 0 := by
  have h (i : Fin D) : (N fun μ ↦ reflectMomentum i (fun _ ↦ (0 : ℝ)) μ) = N (fun _ ↦ 0) := by
    simp [reflectMomentum]
  have h1 := sample_reverse (hs.sampled hN 0)
    (hs.reverse_at 0 (by simpa using h) (e := 1) (by simp) (by simp)) (a := 1) (b := 0) le_rfl
  simp only [diagonalCoefficients, pairCoefficients, pairCoefficientsOfEntries, h1,
    one_mul, sub_self]

/-- At `k = (π, …, π)` the coefficients `y` and `z` vanish, so that the three even energies on the
diagonal coincide. -/
theorem even_corner (hN : IsBlochRepresentative M N) :
    (diagonalCoefficients N Real.pi).y = 0 ∧ (diagonalCoefficients N Real.pi).z = 0 := by
  have h (i : Fin D) : (N fun μ ↦ reflectMomentum i (fun _ ↦ Real.pi) μ) =
      N (fun _ ↦ Real.pi) := by
    refine Eq.trans ?_ (hN.periodic (fun _ ↦ Real.pi) (fun j ↦ if j = i then -1 else 0))
    congr 1
    funext μ
    by_cases hμ : μ = i <;> simp [reflectMomentum, hμ]
    ring
  have he : Complex.exp (Complex.I * (-(Real.pi : ℂ))) = ((-1 : ℝ) : ℂ) := by
    rw [mul_neg, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have h1 := sample_reverse (hs.sampled hN Real.pi)
    (hs.reverse_at Real.pi h he (by simp)) (a := 1) (b := 0) le_rfl
  have h2 := sample_reverse (hs.sampled hN Real.pi)
    (hs.reverse_at Real.pi h he (by simp)) (a := 0) (b := 0) (by decide)
  simp only [diagonalCoefficients, pairCoefficients, pairCoefficientsOfEntries]
  constructor <;> linarith

end IsSymmetricSymbol

end LGT.YangMills

end
