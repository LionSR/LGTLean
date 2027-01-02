/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Clifford
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Anticommuting Hermitian matrices of size `2ⁿ`

There are `2n + 1` Hermitian matrices `γ_i` of size `2ⁿ` with `γ_i² = 1` and `γ_i γ_j = -γ_j γ_i`
for `i ≠ j`. They are built by the recursion

    γ ↦ (σ_z ⊗ 1, σ_y ⊗ 1, σ_x ⊗ γ)

with the Pauli matrices, starting from the matrix `1` of size one.

## Main results

* `LGT.StaggeredOnsager.exists_generators`.
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

/-- For every `n` there are `2n + 1` pairwise anticommuting Hermitian involutions of size `2ⁿ`. -/
lemma exists_generators (n : ℕ) :
    ∃ e : Fin (2 * n + 1) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      IsClifford e ∧ ∀ i, star (e i) = e i := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ 1, ⟨fun _ ↦ one_mul 1, fun i j h ↦ absurd (Fin.ext (by omega)) h⟩,
      fun _ ↦ star_one _⟩
  | succ n ih =>
    obtain ⟨γ, hγ, hs⟩ := ih
    let f : Fin (2 * n + 1 + 1 + 1) →
        Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℂ :=
      Fin.cons (fromBlocks 1 0 0 (-1)) (Fin.cons (fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0)
        fun i ↦ fromBlocks 0 (γ i) (γ i) 0)
    have hf : IsClifford f := by
      constructor
      · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_)
        · simp [f, fromBlocks_multiply]
        · simp [f, fromBlocks_multiply, smul_smul]
        · simp [f, fromBlocks_multiply, hγ.mul_self]
      · refine Fin.cases (Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_))
          (Fin.cases (Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_))
            fun i ↦ Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_)) <;> intro hij
        all_goals first
          | exact absurd rfl hij
          | (simp [f, fromBlocks_multiply, fromBlocks_neg]; done)
          | (have h := hγ.anticomm i j fun h' ↦ hij (by rw [h'])
             simp [f, fromBlocks_multiply, fromBlocks_neg, h])
    have hfs (i) : star (f i) = f i := by
      have hs' (i) : (γ i)ᴴ = γ i := hs i
      refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) i <;>
        simp [f, star_eq_conjTranspose, fromBlocks_conjTranspose, hs']
    let σ : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n) ⊕ Fin (2 ^ n) :=
      (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm
    refine ⟨fun i ↦ (f i).submatrix σ σ, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [submatrix_mul_equiv, hf.mul_self, submatrix_one_equiv]
    · rw [submatrix_mul_equiv, submatrix_mul_equiv, hf.anticomm i j hij]; rfl
    · change ((f i).submatrix σ σ)ᴴ = _
      rw [conjTranspose_submatrix]; exact congrArg (submatrix · σ σ) (hfs i)

end LGT.StaggeredOnsager
