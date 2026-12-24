/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.PairingAdjoint

/-!
# Changes of modes that carry one set of modes to another

Let `a : ι → n` and `a' : ι' → n` pick out two sets of modes and let `W` be a matrix of all modes
that maps the modes `a` into the modes `a'`, with block `N`. If
`N (T - Tᵀ) Nᵀ = T' - T'ᵀ`, the second quantization `Λ(W)` carries the pairing operator
`V = exp(Σ T_{ij} c†_{a(i)} c†_{a(j)})` to `V' = exp(Σ T'_{ij} c†_{a'(i)} c†_{a'(j)})`:
`Λ(W) V = V' Λ(W)` (`LGT.FermionFock.secondQ_mul_exp_pairingOf`). If `W` is unitary the same holds
for the adjoints and for the projectors onto the states `V |Ω⟩`
(`LGT.FermionFock.secondQ_mul_bond`).

The case `a = a'` of a matrix that is the identity off these modes is in
`LGTLean/Realization/FermionGaussian/PairingAdjoint.lean`. This file mentions no gauge theory; it
belongs in QICLean with the Fock space.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 460–532, where `W`
is a rotation of the modes.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n] {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {a : ι → n} {a' : ι' → n} {W : Matrix n n ℂ}

omit [Fintype ι] in
/-- A matrix that maps the modes `a` into the modes `a'` does so by its block. -/
theorem mul_submatrix_one_of_forall_mem_range (ha' : Function.Injective a')
    (hW : ∀ i p, W i (a p) ≠ 0 → i ∈ Set.range a') :
    W * (1 : Matrix n n ℂ).submatrix id a =
      (1 : Matrix n n ℂ).submatrix id a' * W.submatrix a' a := by
  classical
  ext i p
  have h1 : (W * (1 : Matrix n n ℂ).submatrix id a) i p = W i (a p) := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1, Matrix.mul_apply]
  by_cases hi : i ∈ Set.range a'
  · obtain ⟨q, rfl⟩ := hi
    rw [Finset.sum_eq_single q]
    · change _ = (1 : Matrix n n ℂ) (a' q) (a' q) * _
      rw [Matrix.one_apply_eq, one_mul]
      rfl
    · intro b _ hb
      rw [submatrix_apply, id, Matrix.one_apply_ne fun h ↦ hb (ha' h).symm, zero_mul]
    · simp
  · rw [of_not_not fun h ↦ hi (hW i p h), Finset.sum_eq_zero]
    intro b _
    rw [submatrix_apply, id, Matrix.one_apply_ne fun h ↦ hi ⟨b, h.symm⟩, zero_mul]

/-- **A change of modes carries a pairing operator to the one with the transformed matrix**:
`Λ(W) V = V' Λ(W)` if `N (T - Tᵀ) Nᵀ = T' - T'ᵀ`. Source: arXiv:1507.08837, `projrot`, lines
498–532. -/
theorem secondQ_mul_exp_pairingOf (ha' : Function.Injective a')
    (hW : ∀ i p, W i (a p) ≠ 0 → i ∈ Set.range a') {T : Matrix ι ι ℂ} {T' : Matrix ι' ι' ℂ}
    (h : W.submatrix a' a * (T - Tᵀ) * (W.submatrix a' a)ᵀ = T' - T'ᵀ) :
    secondQ W * IsNilpotent.exp (pairingOf a a T) =
      IsNilpotent.exp (pairingOf a' a' T') * secondQ W := by
  refine mul_exp_eq_exp_mul_of_isNilpotent (isNilpotent_pairingOf _ _ _)
    (isNilpotent_pairingOf _ _ _) ?_
  rw [pairingOf_eq_quadratic a, secondQ_mul_quadratic, pairingOf_eq_quadratic a']
  congr 1
  rw [quadratic_eq_iff]
  set J := (1 : Matrix n n ℂ).submatrix id a
  set J' := (1 : Matrix n n ℂ).submatrix id a'
  have hJ : W * J = J' * W.submatrix a' a := mul_submatrix_one_of_forall_mem_range ha' hW
  have h1 : ∀ S : Matrix ι ι ℂ, W * (J * S * Jᵀ) * Wᵀ =
      J' * (W.submatrix a' a * S * (W.submatrix a' a)ᵀ) * J'ᵀ := fun S ↦ by
    calc W * (J * S * Jᵀ) * Wᵀ = (W * J) * S * (W * J)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by simp only [hJ, transpose_mul, Matrix.mul_assoc]
  calc W * (J * T * Jᵀ) * Wᵀ - (W * (J * T * Jᵀ) * Wᵀ)ᵀ
      = W * (J * (T - Tᵀ) * Jᵀ) * Wᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
    _ = J' * (T' - T'ᵀ) * J'ᵀ := by rw [h1, h]
    _ = _ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]

omit [Fintype n] [Fintype ι] [Fintype ι'] in
private theorem inv_comm {A : Type*} [Monoid A] {u v x y : A} (h1 : v * u = 1) (h2 : u * v = 1)
    (h : x * v = v * y) : u * x = y * u := by
  calc u * x = u * (x * v) * u := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = y * u := by rw [h, ← mul_assoc, h2, one_mul]

/-- A unitary change of modes carries the adjoints of operators to each other along with the
operators. -/
theorem secondQ_mul_adjoint_of_unitary (hU : Wᴴ * W = 1) {q p q' p' : Module.End ℂ (Fock n)}
    (hq : ∀ u v, fockInner n (q u) v = fockInner n u (p v))
    (hq' : ∀ u v, fockInner n (q' u) v = fockInner n u (p' v))
    (h : secondQ W * q = q' * secondQ W) : secondQ W * p = p' * secondQ W := by
  refine inv_comm (v := secondQ Wᴴ) (by rw [← secondQ_mul, hU, secondQ_one])
    (by rw [← secondQ_mul, mul_eq_one_comm.mp hU, secondQ_one]) ?_
  refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hq, ← fockInner_secondQ_left,
    ← fockInner_secondQ_left, ← hq', ← mul_apply_eq_comp, h, mul_apply_eq_comp]

/-- A change of modes that carries the modes of `S`, and only these, into `S'` carries the
projectors onto the states with these modes empty to each other. -/
theorem secondQ_mul_emptyProj_of_forall_iff {S S' : Set n}
    (hW : ∀ i j, W i j ≠ 0 → (i ∈ S' ↔ j ∈ S)) :
    secondQ W * emptyProj S = emptyProj S' * secondQ W := by
  rw [emptyProj, emptyProj, ← secondQ_mul, ← secondQ_mul]
  congr 1
  ext i j
  rw [offDiag, offDiag, mul_diagonal, diagonal_mul]
  by_cases h : W i j = 0
  · simp [h]
  · by_cases hj : j ∈ S
    · simp [hj, (hW i j h).mpr hj]
    · have hi : i ∉ S' := fun h' ↦ hj ((hW i j h).mp h')
      simp [hj, hi]

/-- **A unitary change of modes carries the bond projectors `V Ω V†` to each other.** Source:
arXiv:1507.08837, `projrot`, lines 498–532. -/
theorem secondQ_mul_bond (hU : Wᴴ * W = 1) (ha' : Function.Injective a')
    (hW : ∀ i j, W i j ≠ 0 → (i ∈ Set.range a' ↔ j ∈ Set.range a))
    {B : Matrix ι ι ℂ} {B' : Matrix ι' ι' ℂ}
    (h : W.submatrix a' a * (B - Bᵀ) * (W.submatrix a' a)ᵀ = B' - B'ᵀ) :
    secondQ W * (IsNilpotent.exp (pairingOf a a B) * emptyProj (Set.range a) *
        IsNilpotent.exp (pairingOfAdj a a B)) =
      IsNilpotent.exp (pairingOf a' a' B') * emptyProj (Set.range a') *
        IsNilpotent.exp (pairingOfAdj a' a' B') * secondQ W := by
  have h1 := secondQ_mul_exp_pairingOf ha' (fun i p hi ↦ (hW i _ hi).mpr ⟨p, rfl⟩) h
  have h2 := secondQ_mul_adjoint_of_unitary hU (fockInner_exp_pairingOf_left a a B)
    (fockInner_exp_pairingOf_left a' a' B') h1
  rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ (secondQ W), secondQ_mul_emptyProj_of_forall_iff hW,
    ← mul_assoc, mul_assoc _ (secondQ W), h2, ← mul_assoc]

end FermionFock

end LGT

end
