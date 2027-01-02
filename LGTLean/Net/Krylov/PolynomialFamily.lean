/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.TopCoefficient
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Cyclic vectors for polynomial families of matrices

Let `M t`, `t ∈ ℕ`, be `n × n` matrices over a field `K` of characteristic zero whose entries are
polynomials in `t` of degree at most `d`, and let `N` be the matrix of the coefficients at `t ^ d`.
The Krylov matrix of a matrix `A` and the unit vector `e_r` has columns `A ^ j e_r`, `0 ≤ j < n`
(`powerTable A r`); it is invertible if and only if `e_r` is a cyclic vector of `A`.

If `e_r` is cyclic for `N`, then it is cyclic for `M t` for all `t` outside a set of at most
`d * n.choose 2` values. Indeed `det (powerTable (M t) r)` is a polynomial in `t` of degree at most
`∑ j < n, d * j = d * n.choose 2` with top coefficient `det (powerTable N r) ≠ 0`.

The hypothesis on the entries is expressed by `HasTopCoeff d f a`: the sequence `f` is given by a
polynomial of degree at most `d` with coefficient `a` at the power `d`.

## Main definitions

* `ManyBody.Krylov.powerTable`: the Krylov matrix of a matrix and a unit vector.

## Main results

* `ManyBody.Krylov.cyclic_except`: the bound on the number of exceptions.
-/

open Polynomial Finset
noncomputable section

namespace ManyBody.Krylov


open Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {d n : ℕ}

/-- A sequence given by a polynomial of degree at most `d` with nonzero coefficient at the power
`d` vanishes for at most `d` values of `t ∈ ℕ`. -/
theorem HasTopCoeff.exceptions [CharZero K] {x : ℕ → K} {a : K}
    (hx : HasTopCoeff d x a) (ha : a ≠ 0) :
    ∃ S : Finset ℕ, S.card ≤ d ∧ ∀ t ∉ S, x t ≠ 0 := by
  classical
  obtain ⟨P, hp, he, hv⟩ := hx
  have h0 : P ≠ 0 := fun h ↦ ha (by rw [← he, h, coeff_zero])
  let S := P.roots.toFinset
  have hi : Function.Injective (fun t : ℕ ↦ (t : K)) := Nat.cast_injective
  refine ⟨S.preimage _ hi.injOn, ?_, fun t ht hz ↦ ht ?_⟩
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hp))
  · rw [Finset.mem_preimage, show S = P.roots.toFinset from rfl, Multiset.mem_toFinset,
      Polynomial.mem_roots h0]
    exact (hv t).trans hz

/-- If the entries in column `j` have degree at most `k j`, the determinant has degree at most
`∑ j, k j`, and its coefficient at that power is the determinant of the matrix of top
coefficients. -/
theorem HasTopCoeff.det {M : ℕ → Matrix ι ι K} {N : Matrix ι ι K} {k : ι → ℕ}
    (h : ∀ i j, HasTopCoeff (k j) (fun t ↦ M t i j) (N i j)) :
    HasTopCoeff (∑ j, k j) (fun t ↦ (M t).det) N.det := by
  simp only [Matrix.det_apply']
  exact HasTopCoeff.sum _ fun σ ↦
    (HasTopCoeff.prod _ (fun j ↦ h (σ j) j)).scale _

/-- The `k`th power of a matrix family of degree at most `d` has degree at most `d * k` and top
coefficient `N ^ k`. -/
theorem HasTopCoeff.pow {M : ℕ → Matrix ι ι K} {N : Matrix ι ι K}
    (h : ∀ i j, HasTopCoeff d (fun t ↦ M t i j) (N i j)) (k : ℕ) (i j : ι) :
    HasTopCoeff (d * k) (fun t ↦ (M t ^ k) i j) ((N ^ k) i j) := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Nat.mul_zero]
    exact HasTopCoeff.const _
  | succ k ih =>
    simp only [pow_succ', Matrix.mul_apply, Nat.mul_succ, Nat.add_comm (d * k)]
    exact HasTopCoeff.sum _ fun l ↦ (h i l).mul (ih l)

/-- The Krylov matrix of `M` and the unit vector `e_r`, with columns `M ^ j e_r` for `0 ≤ j < n`. -/
def powerTable {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ (M ^ j.val) i r

/-- **Cyclic vectors outside finitely many parameters.** Let the entries of `M t` be polynomials in
`t` of degree at most `d`, with matrix `N` of coefficients at `t ^ d`. If `e_r` is cyclic for `N`,
then it is cyclic for `M t` for all but at most `d * n.choose 2` values of `t ∈ ℕ`. -/
theorem cyclic_except [CharZero K] {M : ℕ → Matrix (Fin n) (Fin n) K}
    {N : Matrix (Fin n) (Fin n) K} (h : ∀ i j, HasTopCoeff d (fun t ↦ M t i j) (N i j))
    (r : Fin n) (hn : (powerTable N r).det ≠ 0) :
    ∃ S : Finset ℕ, S.card ≤ d * n.choose 2 ∧ ∀ t ∉ S, (powerTable (M t) r).det ≠ 0 := by
  have he : ∑ i : Fin n, d * i.val = d * n.choose 2 := by
    rw [← Finset.mul_sum, Nat.choose_two_right, ← Finset.sum_range_id]
    exact congrArg (d * ·) (Fin.sum_univ_eq_sum_range (fun i ↦ i) n)
  rw [← he]
  apply HasTopCoeff.exceptions _ hn
  exact HasTopCoeff.det (fun i j ↦ HasTopCoeff.pow h j.val i r)

end ManyBody.Krylov

end
