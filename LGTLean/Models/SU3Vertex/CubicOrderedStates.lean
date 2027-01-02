/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicExcess
import LGTLean.Models.SU3Vertex.CubicSigns

/-!
# Ordered eigenvectors of the cubic operator with positive coefficients in the naive kets

A nonzero sector of a trivalent `SU(3)` vertex is spanned by a chain of `n + 1` naive kets
`chainKet σ t a b c d e f i`, `0 ≤ i ≤ n`: the powers of the six links are `a + i, b + i, c + i`
and `d - i, e - i, f - i`, and there are `t` unpaired determinants of the species `σ`. The cubic
operator `X = tr E₀E₀E₁ + tr E₁E₀E₀ - tr E₀E₁E₁ - tr E₁E₁E₀` (`cubicOperator`) acts on the kets by
a tridiagonal matrix `4 C + const`, where `C = s.cubic n 1 (s.rho n t)` depends only on `n`, `t`
and four nonnegative numbers `s : Excess` (the hypothesis `s.IsChain n a b c d e f`, see
`CubicExcess.lean`).

Let `V = s.basis n 1 (s.rho n t)` be the matrix of eigenvectors of `C` with decreasing eigenvalues
and `∑ i, (-1)^i V_{ij} = (-1)^j`. Its entries are positive (`Excess.basis_pos`). This file
transfers the eigenbasis to the Fock space: the vectors

  `ψ_j = ∑ i, V_{ij} • chainKet σ t a b c d e f i`,   `j = 0, …, n`,

form a basis of the sector, and `X ψ_j = E_j ψ_j` with real `E_0 > E_1 > … > E_n`.

This concerns the missing-label problem of arXiv:2407.19181v2, lines
687–691, and the stronger question in `docs/conjectures/seventh_casimir.md`.

## Main definitions

* `LGT.SU3Vertex.Excess.state` — the vector `ψ_j`.
* `LGT.SU3Vertex.Excess.energy` — the eigenvalue `E_j`.

## Main results

* `LGT.SU3Vertex.Excess.IsChain.cubic_state` — `X ψ_j = E_j ψ_j`.
* `LGT.SU3Vertex.Excess.energy_strictAnti` — the eigenvalues strictly decrease.
* `LGT.SU3Vertex.Excess.IsChain.state_independent`, `LGT.SU3Vertex.Excess.IsChain.span_state` —
  the `ψ_j` are a basis of the sector.
-/

open Matrix MvPolynomial ManyBody.ThreeTerm
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (σ : Bool) (n t a b c d e f : ℕ)

/-- The eigenvector `ψ_j = ∑ i, V_{ij} • chainKet σ t a b c d e f i` of the cubic operator, where
`V = s.basis n 1 (s.rho n t)`. -/
def state (j : Fin (n + 1)) : Fock :=
  ∑ i : Fin (n + 1), ((s.basis n 1 (s.rho n t) i j : ℝ) : ℂ) •
    chainKet σ t a b c d e f i

/-- The eigenvalue `E_j` of the cubic operator on `ψ_j`: the constant `offset` plus four times the
`j`-th eigenvalue of `C`. -/
def energy (j : Fin (n + 1)) : ℝ :=
  s.offset n t a b c d e f + 4 * s.values n 1 (s.rho n t) j

/-- The eigenvalues `E_j` of the cubic operator are strictly decreasing in `j`. -/
theorem energy_strictAnti : StrictAnti (s.energy n t a b c d e f) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (s.values_strictAnti n zero_le_one (s.rho_pos n (Nat.cast_nonneg t)) hij)
    (by norm_num)) _

private theorem extended_row {μ : ℝ} {v : Fin (n + 1) → ℝ} {x : ℕ → ℝ}
    (hv : s.cubic n 1 (s.rho n t) *ᵥ v = μ • v)
    (hx : ∀ i : Fin (n + 1), x i = v i) (hz : x (n + 1) = 0)
    {i : ℕ} (hi : i ≤ n) :
    s.A (i + 1) * x (i + 1) =
      (s.diagonalAt n 1 (s.rho n t) i - μ) * x i +
        (if 0 < i then s.B n (i - 1 : ℕ) * x (i - 1) else 0) := by
  have he := congrFun hv (⟨i, by omega⟩ : Fin (n + 1))
  rw [cubic, tri_mulVec, Pi.smul_apply, smul_eq_mul] at he
  simp only [← hx] at he
  by_cases h : i < n
  · simp only [dite_eq_left h] at he
    split_ifs at he ⊢ <;> first | omega | linear_combination -he
  · have eq : i = n := by omega
    subst i
    rw [hz]
    simp only [dite_eq_right h] at he
    split_ifs at he ⊢ <;> first | omega | linear_combination -he

variable {s n a b c d e f} (h : s.IsChain n a b c d e f)

include h

/-- The vector `ψ_j` lies in the sector of the chain. -/
theorem IsChain.state_mem (j : Fin (n + 1)) :
    s.state σ n t a b c d e f j ∈ sector (label (quanta a b c d e f) σ t) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (chainKet_mem_sector σ t a b c d e f (h.length.symm ▸ Nat.le_of_lt_succ i.isLt))

/-- The vector `ψ_j` is not zero. -/
theorem IsChain.state_ne_zero (j : Fin (n + 1)) : s.state σ n t a b c d e f j ≠ 0 := by
  obtain rfl := h.length
  intro he
  have hz := Fintype.linearIndependent_iff.mp
    (linearIndependent_chainKet σ t a b c d e f)
    (fun i ↦ ((s.basis _ 1 (s.rho _ t) i j : ℝ) : ℂ)) he j
  exact Complex.ofReal_ne_zero.mpr
    (s.basis_pos _ one_pos (s.rho_pos _ (Nat.cast_nonneg t)) j j).ne' hz

/-- The eigenvalue equation `X ψ_j = E_j ψ_j` of the cubic operator. -/
theorem IsChain.cubic_state (j : Fin (n + 1)) :
    cubicOperator (s.state σ n t a b c d e f j) =
      (s.energy n t a b c d e f j : ℂ) • s.state σ n t a b c d e f j := by
  let v := (s.basis n 1 (s.rho n t)).col j
  let x := fun i ↦ if hi : i ≤ n then v ⟨i, by omega⟩ else 0
  have hx (i : Fin (n + 1)) : x i = v i := dite_eq_left (by omega)
  have hz : x (n + 1) = 0 := dite_eq_right (by omega)
  have heq : s.state σ n t a b c d e f j =
      ∑ i ∈ Finset.range (n + 1), (x i : ℂ) • chainKet σ t a b c d e f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx]; rfl
  have he := eigen_columns.mp (s.cubic_basis n zero_le_one
    (s.rho_pos n (Nat.cast_nonneg t))) j
  have ha (i : ℕ) (hi : i ≤ n) := extended_row s n t he hx hz hi
  rw [heq, show Finset.range (n + 1) = Finset.range (chainLength d e f + 1) by rw [h.length]]
  apply cubicOperator_sum_chainKet σ t d e f h.first _ (fun i ↦ (x i : ℂ))
  · rw [h.length, hz, Complex.ofReal_zero]
  · have e0 := ha 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_add, lt_self_iff_false, ite_false, add_zero] at e0
    rw [h.lower, h.diagonal t (Nat.zero_le _), energy]
    have hh := congrArg Complex.ofReal e0
    push_cast at hh ⊢
    linear_combination 4 * hh
  · intro i hi
    rw [h.length] at hi
    have e1 := ha (i + 1) hi
    simp only [Nat.succ_pos, ite_true, Nat.succ_sub_one, Nat.cast_add_one] at e1
    rw [h.lower, h.diagonal t hi, h.upper hi.le, energy]
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring] at e1
    have hh := congrArg Complex.ofReal e1
    push_cast at hh ⊢
    linear_combination 4 * hh

/-- The vectors `ψ_0, …, ψ_n` are linearly independent. -/
theorem IsChain.state_independent : LinearIndependent ℂ (s.state σ n t a b c d e f) := by
  apply Module.End.eigenvectors_linearIndependent' cubicOperator
    (fun j ↦ (s.energy n t a b c d e f j : ℂ))
    (Complex.ofReal_injective.comp (s.energy_strictAnti n t a b c d e f).injective)
  intro j
  exact ⟨Module.End.mem_eigenspace_iff.mpr (h.cubic_state σ t j), h.state_ne_zero σ t j⟩

/-- The vectors `ψ_0, …, ψ_n` span the sector. -/
theorem IsChain.span_state :
    Submodule.span ℂ (Set.range (s.state σ n t a b c d e f)) =
      sector (label (quanta a b c d e f) σ t) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact h.state_mem σ t i
  · rw [finrank_span_eq_card (h.state_independent σ t), Fintype.card_fin,
      finrank_sector σ t d e f h.first, ← h.length]
    rfl

end LGT.SU3Vertex.Excess
