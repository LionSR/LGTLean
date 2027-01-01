/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochRepresentative

/-!
# Symmetries with a different translation on each internal state

The permutation `(x,q) ↦ (σx − d(q), ρq)` on a torus intertwines
the fibres at dual momenta, up to the diagonal factors `χ'(d(q))`.
The identity survives subtraction of a vacuum energy and a common
thermodynamic limit. This file belongs in QICLean.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D L : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The same symmetry in Fourier coordinates. -/
def IsBlochIntertwiner (A B : Matrix Q Q ℂ) (ρ : Equiv.Perm Q) (u : Q → ℂ) : Prop :=
  ∀ i j, B (ρ i) (ρ j) * u j = u i * A i j

variable {A B : Matrix Q Q ℂ} {ρ : Equiv.Perm Q} {u : Q → ℂ}

theorem IsBlochIntertwiner.charpoly (h : IsBlochIntertwiner A B ρ u)
    (hu : ∀ i, u i ≠ 0) : B.charpoly = A.charpoly := by
  let C := B.reindex ρ.symm ρ.symm
  have h1 : C * diagonal u = diagonal u * A := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    exact h i j
  have h2 : diagonal u * diagonal (fun i ↦ (u i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hu, diagonal_one]
  have h3 : diagonal (fun i ↦ (u i)⁻¹) * diagonal u = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hu, diagonal_one]
  calc
    B.charpoly = C.charpoly := (Matrix.charpoly_reindex _ _).symm
    _ = (C * diagonal u * diagonal (fun i ↦ (u i)⁻¹)).charpoly := by rw [Matrix.mul_assoc, h2,
      Matrix.mul_one]
    _ = A.charpoly := by
      rw [h1, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h3, Matrix.mul_one]

omit [Fintype Q] in
theorem IsBlochIntertwiner.shift (h : IsBlochIntertwiner A B ρ u) (z : ℂ) :
    IsBlochIntertwiner (A - z • 1) (B - z • 1) ρ u := by
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq,
    smul_eq_mul, sub_mul, mul_sub]
  rw [h i j]
  by_cases hi : i = j <;> simp [hi, mul_comm]

omit [Fintype Q] [DecidableEq Q] in
/-- **Affine covariance of the Bloch matrix**. -/
theorem intertwine_blochMatrix [NeZero L]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    (hinv : ∀ v x i y j, t (x + v, i) (y + v, j) = t (x, i) (y, j))
    (σ : (Fin D → ZMod L) ≃+ (Fin D → ZMod L)) (d : Q → Fin D → ZMod L)
    (h : ∀ x i y j, t (σ x - d i, ρ i) (σ y - d j, ρ j) = t (x, i) (y, j))
    {k k' : Fin D → ℂ} {χ χ' : AddChar (Fin D → ZMod L) ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (hk' : ∀ μ, χ' (Pi.single μ 1) = Complex.exp (Complex.I * k' μ))
    (hc : ∀ z, χ' (σ z) = χ z) (hd : ∀ i, χ' (d i) = u i) :
    IsBlochIntertwiner (blochMatrix t k) (blochMatrix t k') ρ u := by
  intro i j
  rw [blochMatrix_eq_of_addChar _ hk, blochMatrix_eq_of_addChar _ hk', sum_mul, mul_sum]
  symm
  refine sum_equiv (σ.toEquiv.trans (Equiv.addRight (-d i + d j))) (by simp) fun z _ ↦ ?_
  change _ = χ' (-(σ z + (-d i + d j))) * t (σ z + (-d i + d j), ρ i) (0, ρ j) * u j
  have ht := hinv (d j) (σ z - d i) (ρ i) (σ 0 - d j) (ρ j)
  rw [h, map_zero, sub_add_cancel, sub_eq_add_neg, add_assoc] at ht
  rw [ht, ← hd, ← hd, ← hc, map_neg,
    show -(σ z + (-d i + d j)) = -σ z + d i + -d j by abel,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have he : χ' (-d j) * χ' (d j) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  linear_combination -χ' (-σ z) * χ' (d i) * t (z, i) (0, j) * he

omit [Fintype Q] in
/-- **Passing a change of basis to the same limiting symbol**.
No convergence of eigenvectors is required. -/
theorem IsHoppingLimit.intertwine {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ}
    [∀ i, NeZero (P i)]
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {v : I → ℝ} {N : (Fin D → ℂ) → Matrix Q Q ℂ} (h : IsHoppingLimit l P t v N)
    (hP : Tendsto P l atTop) {f : (Fin D → ℝ) → Fin D → ℝ} {b : (Fin D → ℝ) → Q → ℂ}
    (hf : Continuous f) (hb : ∀ q, Continuous fun x ↦ b x q)
    (ht : ∀ i (x : Fin D → ℝ), IsTorusMomentum (P i) (fun μ ↦ x μ) →
      IsTorusMomentum (P i) (fun μ ↦ f x μ) ∧ IsBlochIntertwiner (blochMatrix (t i)
        (fun μ ↦ x μ)) (blochMatrix (t i) (fun μ ↦ f x μ)) ρ (b x)) (k : Fin D → ℝ) :
    IsBlochIntertwiner (N fun μ ↦ k μ) (N fun μ ↦ f k μ) ρ (b k) := by
  obtain ⟨x, hx, hx'⟩ := exists_tendsto_isTorusMomentum hP k
  have h1 := h hx hx'
  have h2 := h (k' := fun i ↦ f (x i)) (fun i ↦ (ht i _ (hx i)).1) ((hf.tendsto _).comp hx')
  intro q r
  have h3 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h2 (ρ q)) (ρ r)).mul
    (((hb r).tendsto _).comp hx')
  have h4 := (((hb q).tendsto _).comp hx').mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h1 q) r)
  exact tendsto_nhds_unique (h3.congr fun i ↦ (ht i _ (hx i)).2.shift (v i) q r) h4

end LGT

end
