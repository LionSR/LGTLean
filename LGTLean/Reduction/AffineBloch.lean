/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochRepresentative

/-!
# Symmetries of a hopping matrix that shift the internal states

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

Let `σ` be an automorphism of `(ℤ/L)^D`, `ρ` a permutation of `Q` and `d : Q → (ℤ/L)^D`, and suppose
that `t` is invariant under `(x, q) ↦ (σ x - d q, ρ q)`. If the characters `χ`, `χ'` of the momenta
`k`, `k'` satisfy `χ' ∘ σ = χ`, then with `u i = χ' (d i)`

    blochMatrix t k' (ρ i) (ρ j) · u j = u i · blochMatrix t k i j,

that is, the two Bloch matrices are conjugate by a permutation with phases. The relation is
preserved when a multiple of the identity is subtracted and in the limit of growing tori.

## Main definitions

* `LGT.IsBlochIntertwiner`.

## Main results

* `LGT.intertwine_blochMatrix`, `LGT.IsHoppingLimit.intertwine`, `LGT.IsBlochIntertwiner.charpoly`.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D L : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The matrices satisfy `B (ρ i) (ρ j) u j = u i A i j`: `B` is the conjugate of `A` by the
permutation `ρ` with the factors `u`. -/
def IsBlochIntertwiner (A B : Matrix Q Q ℂ) (ρ : Equiv.Perm Q) (u : Q → ℂ) : Prop :=
  ∀ i j, B (ρ i) (ρ j) * u j = u i * A i j

variable {A B : Matrix Q Q ℂ} {ρ : Equiv.Perm Q} {u : Q → ℂ}

/-- If all factors `u i` are nonzero, the two matrices have the same characteristic polynomial. -/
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
/-- The relation is preserved if the same multiple of the identity is subtracted from both matrices.
-/
theorem IsBlochIntertwiner.shift (h : IsBlochIntertwiner A B ρ u) (z : ℂ) :
    IsBlochIntertwiner (A - z • 1) (B - z • 1) ρ u := by
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq,
    smul_eq_mul, sub_mul, mul_sub]
  rw [h i j]
  by_cases hi : i = j <;> simp [hi, mul_comm]

omit [Fintype Q] [DecidableEq Q] in
/-- **The Bloch matrices of a hopping matrix with a symmetry** `(x, q) ↦ (σ x - d q, ρ q)`: the
matrices at the momenta `k` and `k'` with `χ' ∘ σ = χ` are related by `IsBlochIntertwiner` with the
permutation `ρ` and the factors `χ' (d i)`. -/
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
/-- **The symmetry of the limit.** If on all tori the Bloch matrices at the momenta `x` and `f x`
are related by the factors `b x`, with `f` and `b` continuous, then the limits of the Bloch matrices
are related in the same way at every real momentum. -/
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
