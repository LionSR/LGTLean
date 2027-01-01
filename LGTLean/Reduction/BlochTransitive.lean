/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMinimum
import LGTLean.Reduction.BlochMatrix

/-!
# A real band with a transitive symmetry on the internal states

A permutation preserving the entries can send any internal index at the origin to any other
one. Translation covariance and Hermiticity then give constant row and column sums. For a real
matrix the Bloch form minus the energy of the constant state is a weighted sum of squares.
-/

open Matrix

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}

/-- The real parts of the rows and columns have the same sum. -/
theorem exists_bloch_sum_eq (hherm : t.IsHermitian)
    (hshift : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q'))
    (htrans : ∀ q q', ∃ π : Equiv.Perm ((Fin D → ZMod L) × Q),
      π (0, q) = (0, q') ∧ ∀ i j, t (π i) (π j) = t i j) :
    ∃ e : ℝ, (∀ q, ∑ z, ∑ q', (t (z, q) (0, q')).re = e) ∧
      ∀ q', ∑ z, ∑ q, (t (z, q) (0, q')).re = e := by
  rcases isEmpty_or_nonempty Q with h0 | ⟨⟨q₀⟩⟩
  · exact ⟨0, fun q ↦ (h0.false q).elim, fun q ↦ (h0.false q).elim⟩
  have h1 : ∀ q', ∑ z, ∑ q, (t (z, q) (0, q')).re = ∑ z, ∑ q, (t (z, q) (0, q₀)).re := fun q' ↦ by
    obtain ⟨π, hπ, hσ⟩ := htrans q₀ q'
    rw [← Fintype.sum_prod_type' fun z q ↦ (t (z, q) (0, q')).re,
      ← Fintype.sum_prod_type' fun z q ↦ (t (z, q) (0, q₀)).re,
      ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 := hσ p (0, q₀)
    rw [hπ] at h2
    exact congrArg Complex.re h2
  refine ⟨_, fun q ↦ ?_, h1⟩
  rw [← h1 q, ← Equiv.sum_comp (Equiv.neg (Fin D → ZMod L))]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  have h2 := hshift z (-z) q 0 q'
  rw [neg_add_cancel, zero_add] at h2
  rw [Equiv.neg_apply, ← h2, ← hherm.apply]
  exact Complex.conj_re _

/-- Energy of the constant state and the exact sum of squares relative to it. -/
theorem exists_bloch_form_eq (him : ∀ i j, (t i j).im = 0)
    (hsum : ∃ e : ℝ, (∀ q, ∑ z, ∑ q', (t (z, q) (0, q')).re = e) ∧
      ∀ q', ∑ z, ∑ q, (t (z, q) (0, q')).re = e) :
    ∃ e : ℝ, (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℝ),
        (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) → ∀ v : Q → ℂ,
          (∑ q, starRingEnd ℂ (v q) * (blochMatrix t (fun μ ↦ k μ) *ᵥ v) q).re =
            e * ∑ q, ‖v q‖ ^ 2 - 1 / 2 * ∑ z, ∑ q, ∑ q',
              (t (z, q) (0, q')).re * ‖v q - χ (-z) * v q'‖ ^ 2 := by
  obtain ⟨e, hrow, hcol⟩ := hsum
  have hre : ∀ p q, ((t p q).re : ℂ) = t p q := fun p q ↦
    Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (him p q))
  refine ⟨e, ?_, fun χ k hk v ↦ ?_⟩
  · funext q
    change ∑ q', blochMatrix t (fun _ ↦ 0) q q' * 1 = (e : ℂ) * 1
    rw [mul_one, ← hrow q, Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [mul_one, blochMatrix_eq_of_addChar t (χ := 1) (fun μ ↦ by simp), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hre, _root_.one_apply, one_mul]
  have h1 : ∀ q, (blochMatrix t (fun μ ↦ (k μ : ℂ)) *ᵥ v) q =
      ∑ q', (∑ z, χ (-z) * ((t (z, q) (0, q')).re : ℂ)) * v q' := fun q ↦ by
    change ∑ q', blochMatrix t (fun μ ↦ (k μ : ℂ)) q q' * v q' = _
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [blochMatrix_eq_of_addChar t hk]
    simp_rw [hre]
  simp_rw [h1]
  exact re_form_eq_sub hrow hcol (χ := fun z ↦ χ (-z)) (fun z ↦ AddChar.norm_apply _ _) v

end LGT
