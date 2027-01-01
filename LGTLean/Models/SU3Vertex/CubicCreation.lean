/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicOrderedStates
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.ChainExchange

/-!
# The product of determinant creators in the ordered cubic bases

The stronger question in `docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 883–885) concerns the matrix of the two creators
between cubic eigenbases. Here we identify it in the Fock space for both
choices of the excess species. The matrix in the naive kets sends the
`j`-th column to the sum of columns `j` and `j+1` in the longer chain.
-/

open Matrix MvPolynomial Finset
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart

private theorem pair_create_false (t a b c d e f : ℕ) :
    tripleCreate true (tripleCreate false (ket (quanta a b c d e f) false t)) =
      ket (quanta (a + 1) (b + 1) (c + 1) d e f) false t +
        ket (quanta a b c (d + 1) (e + 1) (f + 1)) false t := by
  let x : Fin 3 → ℕ := ![b, c, a]
  let y : Fin 3 → ℕ := ![e, f, d]
  change tripleCreate true (tripleCreate false (ket (triangle x y) false t)) = _
  rw [create_same, create_other]
  rfl

theorem pair_create_ket (σ : Bool) (t a b c d e f : ℕ) :
    tripleCreate true (tripleCreate false (ket (quanta a b c d e f) σ t)) =
      ket (quanta (a + 1) (b + 1) (c + 1) d e f) σ t +
        ket (quanta a b c (d + 1) (e + 1) (f + 1)) σ t := by
  cases σ
  · exact pair_create_false t a b c d e f
  · have he := congrArg (exchange true) (pair_create_false t d e f a b c)
    rw [exchange_creation _ (ket_mem_harmonic _ _ _), map_add, exchange_true, exchange_true,
      exchange_true, swapSpecies_ket, swapSpecies_ket, swapSpecies_ket, add_comm] at he
    exact he

theorem pair_create_chainKet (σ : Bool) (t a b c d e f : ℕ) {j : ℕ}
    (hj : j ≤ chainLength d e f) :
    tripleCreate true (tripleCreate false (chainKet σ t a b c d e f j)) =
      chainKet σ t a b c (d + 1) (e + 1) (f + 1) j +
        chainKet σ t a b c (d + 1) (e + 1) (f + 1) (j + 1) := by
  unfold chainLength at hj
  rw [chainKet, pair_create_ket, add_comm]
  simp only [chainKet, Nat.add_sub_add_right, Nat.add_assoc,
    show d + 1 - j = d - j + 1 by omega, show e + 1 - j = e - j + 1 by omega,
    show f + 1 - j = f - j + 1 by omega]

/-- Matrix of the two creators on the naive kets. -/
def pairInclusion (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  .of fun i j ↦ (if i = j.castSucc then 1 else 0) + (if i = j.succ then 1 else 0)

private theorem pair_column {n : ℕ} (u : Fin (n + 2) → Fock) (j : Fin (n + 1)) :
    ∑ i, (pairInclusion n i j : ℂ) • u i = u j.castSucc + u j.succ := by
  simp [pairInclusion, add_smul, ite_smul, sum_add_distrib]

private theorem column_mul {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (N : Matrix κ τ ℝ) (u : ι → Fock) (j : τ) :
    ∑ i, (N i j : ℂ) • ∑ k, (M k i : ℂ) • u k =
      ∑ k, ((M * N) k j : ℂ) • u k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

namespace Excess

variable (s : Excess) (n : ℕ)

/-- Matrix of the two creators from length `n+1` to length `n+2`, in
the ordered cubic bases with alternating sums of absolute value one. -/
def creation (t : ℝ) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  (s.basis (n + 1) 1 (s.rho (n + 1) t))⁻¹ *
    (pairInclusion n * s.basis n 1 (s.rho n t))

variable {s n} {a b c d e f : ℕ}

theorem IsChain.create_state (h : s.IsChain n a b c d e f) (σ : Bool) (t : ℕ)
    (j : Fin (n + 1)) :
    tripleCreate true (tripleCreate false (s.state σ n t a b c d e f j)) =
      ∑ i, (s.creation n t i j : ℂ) • s.state σ (n + 1) t a b c (d + 1) (e + 1) (f + 1) i := by
  let u := fun i : Fin (n + 2) ↦ chainKet σ t a b c (d + 1) (e + 1) (f + 1) i
  have he (k : Fin (n + 1)) :
      tripleCreate true (tripleCreate false (chainKet σ t a b c d e f k)) =
        ∑ i, (pairInclusion n i k : ℂ) • u i := by
    rw [pair_column]
    exact pair_create_chainKet σ t a b c d e f (h.length.symm ▸ Nat.le_of_lt_succ k.isLt)
  have hu := (isUnit_iff_isUnit_det _).mp
    (s.basis_isUnit (n + 1) zero_le_one (s.rho_pos (n + 1) (Nat.cast_nonneg t)))
  simp only [state, map_sum, map_smul, he]
  rw [column_mul, column_mul (s.basis (n + 1) 1 (s.rho (n + 1) t)) (s.creation n t) u,
    creation, mul_nonsing_inv_cancel_left _ _ hu]

end Excess
end LGT.SU3Vertex
