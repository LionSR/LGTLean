/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochTransitive
import LGTLean.Reduction.BlochLimit
import LGTLean.Reduction.CubeGradient

/-!
# Comparison of two hopping matrices relative to the energy at rest

Let `t` be a real Hermitian translation invariant matrix on `(ℤ/L)^D × Q` with a transitive symmetry
on the internal indices (`IsTransitiveHopping`), and let `τ` be a real function on the torus with
the Fourier transform `S k`, such that `|t (z, q) (0, q') - τ z q q'| ≤ M e^{-dist/4}` off the
diagonal. The constant vector is an eigenvector of `blochMatrix t 0 - u` with an eigenvalue `m`, and
of `S 0` with an eigenvalue `r` by assumption. With `⟪v, A v⟫` for the real part of the form, this
file proves at every torus momentum

    |(⟪v, (blochMatrix t k - u) v⟫ - m ‖v‖²) - (⟪v, S k v⟫ - r ‖v‖²)| ≤ (M/2) blochVariation k v,

where `blochVariation k v` (`LGTLean/Reduction/CubeGradient.lean`) vanishes for `k = 0` and constant
`v`, and does not depend on `L`. Both forms are written as sums of squared differences by
`LGTLean/Reduction/BlochTransitive.lean`, in which the diagonal entries cancel.

## Main definitions

* `LGT.IsTransitiveHopping`.

## Main results

* `LGT.IsTransitiveHopping.exists_relative_form`.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]

/-- The matrix `t` is Hermitian, real and translation invariant, and the permutations of the indices
that preserve its entries act transitively on the internal indices at the origin. -/
structure IsTransitiveHopping
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) : Prop where
  /-- The matrix is Hermitian. -/
  isHermitian : t.IsHermitian
  /-- The entries are real. -/
  im_eq_zero : ∀ p q, (t p q).im = 0
  /-- The matrix is translation invariant. -/
  shift_matrix : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')
  /-- Any internal index at the origin is mapped to any other by a permutation that preserves the
  entries. -/
  transitive : ∀ q q', ∃ π : Equiv.Perm ((Fin D → ZMod L) × Q), π (0, q) = (0, q') ∧
    ∀ i j, t (π i) (π j) = t i j

variable [Fact (1 < L)]
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
  {τ : (Fin D → ZMod L) → Q → Q → ℝ} {M : ℝ}

private theorem weighted_gradient_error (hM : 0 ≤ M)
    (ht : ∀ z q q', (z, q) ≠ (0, q') → |(t (z, q) (0, q')).re - τ z q q'| ≤
      M * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)))
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (v : Q → ℂ) :
    |(∑ z, ∑ q, ∑ q', (t (z, q) (0, q')).re * ‖v q - χ (-z) * v q'‖ ^ 2) -
      ∑ z, ∑ q, ∑ q', τ z q q' * ‖v q - χ (-z) * v q'‖ ^ 2| ≤
    M * blochVariation k v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_exp_gradient_le hk (c := 1 / 4) (by norm_num) v) hM)
  simp_rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q' _ ↦ ?_)
  by_cases h : (z, q) = (0, q')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖v q - χ (-z) * v q'‖), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht z q q' h) (sq_nonneg _)

/-- **Comparison relative to the energy at rest.** If the off-diagonal entries of `t` and `τ` differ
by at most `M e^{-dist/4}`, the forms of `blochMatrix t k - u` and of the Fourier transform `S k` of
`τ`, each minus its eigenvalue at rest times `‖v‖²`, differ by at most `(M/2) blochVariation k v`.
No bound on the diagonal entries or on `u` is needed. -/
theorem IsTransitiveHopping.exists_relative_form [DecidableEq Q] (h : IsTransitiveHopping t)
    (u : ℝ) (hM : 0 ≤ M) (ht : ∀ z q q', (z, q) ≠ (0, q') →
      |(t (z, q) (0, q')).re - τ z q q'| ≤
        M * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)))
    {S : (Fin D → ℝ) → Matrix Q Q ℂ} {r : ℝ}
    (hS : (S 0).IsHermitian) (hr : S 0 *ᵥ (fun _ ↦ 1) = (r : ℂ) • (fun _ ↦ 1))
    (hτ : ∀ (k : Fin D → ℝ) (χ : AddChar (Fin D → ZMod L) ℂ),
      (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
      ∀ i j, S k i j = ∑ z, χ (-z) * (τ z i j : ℂ)) :
    ∃ m : ℝ, (blochMatrix t (fun _ ↦ 0) - (u : ℂ) • 1) *ᵥ (fun _ ↦ 1) =
        (m : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ v : Q → ℂ,
        |(formRe (blochMatrix t (fun μ ↦ k μ) - (u : ℂ) • 1) v - m * normSqSum v) -
          (formRe (S k) v - r * normSqSum v)| ≤
        M / 2 * blochVariation k v := by
  obtain ⟨e, he, hf⟩ := exists_bloch_form_eq h.im_eq_zero
    (exists_bloch_sum_eq h.isHermitian h.shift_matrix h.transitive)
  have h0 := hτ 0 1 (by simp)
  simp only [_root_.one_apply, one_mul] at h0
  refine ⟨e - u, ?_, fun k ⟨χ, hk⟩ v ↦ ?_⟩
  · rw [sub_mulVec, he, smul_mulVec, one_mulVec, Complex.ofReal_sub, sub_smul]
  have h1 := hf χ k hk v
  have h2 := formRe_fourier hS hr h0 (χ := fun z ↦ χ (-z)) (fun _ ↦ AddChar.norm_apply _ _)
    (hτ k χ hk) v
  have h3 := weighted_gradient_error hM ht hk v
  rw [formRe_shift, h2]
  change formRe (blochMatrix t (fun μ ↦ k μ)) v = e * normSqSum v - _ at h1
  rw [h1]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h3).2], by linarith [(abs_le.mp h3).1]⟩

end LGT

end
