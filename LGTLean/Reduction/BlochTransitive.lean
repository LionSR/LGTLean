/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMinimum
import LGTLean.Reduction.BlochMatrix

/-!
# The form of the Bloch matrices of a real hopping matrix with a transitive symmetry

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

Suppose that `t` is Hermitian and that for all `q`, `q'` some permutation of the indices that
preserves the entries of `t` maps `(0, q)` to `(0, q')`. Then all rows and columns have the same sum
`e` of the real parts. If the entries are real, the constant vector is an eigenvector of
`blochMatrix t 0` with the eigenvalue `e`, and for the momentum `k` of a character `χ`

    ⟪v, blochMatrix t k v⟫ = e ‖v‖² - (1/2) ∑_z ∑_{q,q'} t (z, q) (0, q') |v_q - χ(-z) v_{q'}|².

## Main results

* `LGT.exists_bloch_sum_eq`, `LGT.exists_bloch_form_eq`.
-/

open Matrix

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}

/-- For a Hermitian translation invariant matrix with a transitive symmetry on the internal indices,
there is a number `e` that is the sum of the real parts of every row and of every column. -/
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

/-- **The form as a sum of squares.** If the entries of `t` are real and all rows and columns have
the sum `e`, the constant vector is an eigenvector of `blochMatrix t 0` with the eigenvalue `e`, and
the form of `blochMatrix t k` is `e ‖v‖²` minus half the sum of
`t (z, q) (0, q') |v_q - χ(-z) v_{q'}|²`. -/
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
