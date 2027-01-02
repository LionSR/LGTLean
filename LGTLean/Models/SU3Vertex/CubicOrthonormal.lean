/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicTotalPositivity

/-!
# Determinant creation is strictly totally positive in ordered eigenbases of the cubic operator

On the Fock space of a trivalent `SU(3)` vertex let
`X = tr E₀E₀E₁ + tr E₁E₀E₀ - tr E₀E₁E₁ - tr E₁E₁E₀` be the cubic operator (`cubicOperator`; `E₀`,
`E₁` are the electric fields of two legs), and `T_A†`, `T_B†` the two determinant creation
operators (`tripleCreate false`, `tripleCreate true`). For six labels `w = (p_I, q_I)` the sector
`sector w` is the span of the naive kets with these labels. The product `T_B† T_A†` maps
`sector w` to `sector (w + 1)`, where all labels are raised by one.

**Theorem.** If `sector w ≠ 0` there are orthonormal bases `v_0, …, v_n` of `sector w` and
`u_0, …, u_{n+1}` of `sector (w + 1)` of eigenvectors of `X`, both in strictly decreasing order of
the eigenvalue, such that the matrix `D` with

  `T_B† T_A† v_j = ∑ i, D_{ij} u_i`

is real and every minor of `D` is positive.

The bases are the normalised vectors of `CubicOrderedStates.lean`, whose coefficients in the naive
kets are positive. Passing to unit vectors multiplies the rows and columns of the matrix of
`CubicTotalPositivity.lean` by positive numbers.

This is the stronger statement of `docs/conjectures/seventh_casimir.md`. It strengthens the
conjecture of arXiv:2407.19181v2, lines 883–885, which is proved in `SeventhSpectrum.lean` by a
different argument.

## Main definitions

* `LGT.SU3Vertex.IsOrderedCubicBasis` — ordered orthonormal bases of eigenvectors of `X`.
* `LGT.SU3Vertex.Excess.unitState`, `LGT.SU3Vertex.Excess.unitCreation` — the unit vectors and the
  matrix `D`.

## Main results

* `LGT.SU3Vertex.exists_strictlyTotallyPos_creation` — the theorem.
-/

open Matrix MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The vectors `v 0, …, v (n - 1)` are an orthonormal basis of the sector `w` consisting of
eigenvectors of the cubic operator, with strictly decreasing real eigenvalues. -/
def IsOrderedCubicBasis {n : ℕ} (w : Bool × Fin 3 → ℕ) (v : Fin n → Fock) : Prop :=
  Orthonormal ℂ v ∧ Submodule.span ℂ (Set.range v) = sector w ∧
    ∃ μ : Fin n → ℝ, StrictAnti μ ∧ ∀ i, cubicOperator (v i) = (μ i : ℂ) • v i

namespace Excess

variable (s : Excess) (σ : Bool) (n t a b c d e f : ℕ)

/-- The eigenvector `ψ_j` of the cubic operator (`Excess.state`) divided by its norm. -/
def unitState (j : Fin (n + 1)) : Fock :=
  (‖s.state σ n t a b c d e f j‖ : ℂ)⁻¹ • s.state σ n t a b c d e f j

/-- The matrix `D` of the two determinant creators between the unit eigenvectors. Its entry
`(i, j)` is that of `s.creation n t` times the norm of the target eigenvector `i`, divided by the
norm of the source eigenvector `j`. -/
def unitCreation : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  .of fun i j ↦ ‖s.state σ n t a b c d e f j‖⁻¹ *
    (‖s.state σ (n + 1) t a b c (d + 1) (e + 1) (f + 1) i‖ * s.creation n t i j)

variable {s n a b c d e f} (h : s.IsChain n a b c d e f)
include h

/-- The eigenvector `ψ_i` of the cubic operator has positive norm. -/
theorem IsChain.state_norm_pos (i : Fin (n + 1)) :
    0 < ‖s.state σ n t a b c d e f i‖ := norm_pos_iff.mpr (h.state_ne_zero σ t i)

/-- The eigenvector `ψ_i` is its norm times the unit eigenvector. -/
theorem IsChain.state_unit (i : Fin (n + 1)) :
    (‖s.state σ n t a b c d e f i‖ : ℂ) • s.unitState σ n t a b c d e f i =
      s.state σ n t a b c d e f i :=
  smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (h.state_norm_pos σ t i).ne') _

/-- The unit eigenvectors are an orthonormal basis of the sector, in strictly decreasing order of
the cubic eigenvalue. -/
theorem IsChain.ordered (σ : Bool) (t : ℕ) :
    IsOrderedCubicBasis (label (quanta a b c d e f) σ t) (s.unitState σ n t a b c d e f) := by
  refine ⟨⟨?_, ?_⟩, ?_, s.energy n t a b c d e f, s.energy_strictAnti n t a b c d e f, ?_⟩
  · intro i
    rw [unitState, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (h.state_norm_pos σ t i), inv_mul_cancel₀ (h.state_norm_pos σ t i).ne']
  · intro i j hij
    have he := inner_cubicOperator (sector_le_harmonic _ (h.state_mem σ t i))
      (sector_le_harmonic _ (h.state_mem σ t j))
    rw [h.cubic_state, h.cubic_state, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul] at he
    have hn := Complex.ofReal_injective.ne
      ((s.energy_strictAnti n t a b c d e f).injective.ne hij)
    rw [unitState, unitState, inner_smul_left, inner_smul_right,
      (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn), mul_zero, mul_zero]
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (h.state_mem σ t i)
    · rw [← h.span_state σ t]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [← h.state_unit σ t i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · intro i
    rw [unitState, map_smul, h.cubic_state, smul_comm]

/-- Every minor of the matrix `D` between the unit eigenvectors is positive. -/
theorem IsChain.unitCreation_strictlyTotallyPos :
    (s.unitCreation σ n t a b c d e f).IsStrictlyTotallyPos :=
  ((s.creation_strictlyTotallyPos n (Nat.cast_nonneg t)).scale_rows
    (h.succ.state_norm_pos σ t)).scale_cols (fun j ↦ inv_pos.mpr (h.state_norm_pos σ t j))

/-- The product of the two determinant creators maps the unit eigenvector `j` to `∑ i, D_{ij}`
times the unit eigenvectors of the sector with all labels raised by one. -/
theorem IsChain.create_unitState (j : Fin (n + 1)) :
    tripleCreate true (tripleCreate false (s.unitState σ n t a b c d e f j)) =
      ∑ i, (s.unitCreation σ n t a b c d e f i j : ℂ) •
        s.unitState σ (n + 1) t a b c (d + 1) (e + 1) (f + 1) i := by
  rw [unitState, map_smul, map_smul, h.create_state, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitCreation, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
    mul_smul, mul_smul, smul_comm (‖_‖ : ℂ), h.succ.state_unit]

end Excess

/-- Raising the powers `d, e, f` by one raises each of the six labels by one. -/
theorem label_increment (σ : Bool) (t a b c d e f : ℕ) :
    label (quanta a b c (d + 1) (e + 1) (f + 1)) σ t =
      label (quanta a b c d e f) σ t + 1 := by
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  funext ⟨r, I⟩
  cases r <;> fin_cases I <;> simp [label, he, quanta] <;> omega

/-- **Strict total positivity of the determinant pair.** For every nonzero sector `w` there are
orthonormal bases `v` of `sector w` and `u` of `sector (w + 1)`, consisting of eigenvectors of the
cubic operator in strictly decreasing order of the eigenvalue, such that the matrix `D` of
`T_B† T_A†`, `T_B† T_A† v_j = ∑ i, D_{ij} u_i`, is real and all its minors are positive. -/
theorem exists_strictlyTotallyPos_creation {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    ∃ (n : ℕ) (v : Fin (n + 1) → Fock) (u : Fin (n + 2) → Fock)
      (D : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ),
      IsOrderedCubicBasis w v ∧ IsOrderedCubicBasis (w + 1) u ∧ D.IsStrictlyTotallyPos ∧
      ∀ j, tripleCreate true (tripleCreate false (v j)) = ∑ i, (D i j : ℂ) • u i := by
  obtain ⟨σ, t, a, b, c, d, e, f, ha, rfl⟩ := exists_chain hw
  obtain ⟨s, hs⟩ := Excess.exists_isChain d e f ha
  rw [← label_increment]
  exact ⟨_, _, _, _, hs.ordered σ t, hs.succ.ordered σ t,
    hs.unitCreation_strictlyTotallyPos σ t, hs.create_unitState σ t⟩

end LGT.SU3Vertex
