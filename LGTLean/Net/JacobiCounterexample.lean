/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SemiboundedSelfAdjoint

/-!
# A matrix with entries of quadratic growth that is not essentially self-adjoint

The symmetric tridiagonal matrix `T` on `ℕ` with zero diagonal and the entries
`T_{n,n+1} = T_{n+1,n} = a_n`, with
```
a_n = (⌊n / 2⌋ + 1) (⌊(n + 1) / 2⌋ + 1) ,
```
so that `a_{2k} = (k + 1)²` and `a_{2k+1} = (k + 1) (k + 2)`, is not essentially self-adjoint on the
sequences of finite support (`ManyBody.JacobiCounterexample.not_isSelfAdjoint_closure`). The entries
grow quadratically, and `T` is not bounded from below
(`ManyBody.JacobiCounterexample.not_exists_lower_bound`). All other conditions of
`ManyBody.HasGrowth.isSelfAdjoint_closure_of_semibounded` hold for `T`, with `K(n) = n + 1`, so
that the bound from below cannot be omitted there. The example shows as well that the linear growth
in `ManyBody.isSelfAdjoint_closure_of_linear` cannot be replaced by a quadratic one.

*Proof.* Let `u_{2k} = (-1)^k / (k + 1)` and `u_{2k+1} = 0`, and let `q_{2k+1} = (-1)^k / (k + 1)`
and `q_{2k} = 0`. Both are square summable. As infinite sums of matrix elements, `T u = 0` and
`T q = δ_0`. If the closure of `T` were self-adjoint, `u` and `q` would belong to its domain, with
these images, and `0 = ⟨T u, q⟩ = ⟨u, T q⟩ = u_0 = 1`.

This file mentions no gauge theory and belongs in QICLean. The example is not taken from a source.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody.JacobiCounterexample

/-- The off-diagonal entries. -/
def entry (n : ℕ) : ℂ := ((n / 2 : ℕ) + 1) * (((n + 1) / 2 : ℕ) + 1)

/-- The basis of the sequences of finite support. -/
abbrev basis : Module.Basis ℕ ℂ (ℕ →₀ ℂ) := Finsupp.basisSingleOne

/-- The entries, moved by one place, with `0` in the first place. -/
def entryPred : ℕ → ℂ
  | 0 => 0
  | n + 1 => entry n

/-- The part of the matrix below the diagonal. -/
def lowerPart : Module.End ℂ (ℕ →₀ ℂ) := basis.constr ℂ fun n ↦ entry n • basis (n + 1)

/-- The part of the matrix above the diagonal. -/
def upperPart : Module.End ℂ (ℕ →₀ ℂ) := basis.constr ℂ fun n ↦ entryPred n • basis (n - 1)

/-- The tridiagonal matrix with zero diagonal and the entries `entry`. -/
def jacobi : Module.End ℂ (ℕ →₀ ℂ) := lowerPart + upperPart

theorem jacobi_basis (n : ℕ) :
    jacobi (basis n) = entry n • basis (n + 1) + entryPred n • basis (n - 1) := by
  rw [jacobi, LinearMap.add_apply, lowerPart, upperPart, Module.Basis.constr_basis,
    Module.Basis.constr_basis]

theorem conj_entry (n : ℕ) : (starRingEnd ℂ) (entry n) = entry n := by
  simp [entry]

/-- The two parts are adjoint to each other. -/
theorem isAdjointPair : IsAdjointPair basis lowerPart upperPart entry entryPred (· + 1)
    (· - 1) where
  left n := Module.Basis.constr_basis ..
  right n := Module.Basis.constr_basis ..
  left_inv n _ := ⟨rfl, (conj_entry n).symm⟩
  right_inv n hn := by
    cases n with
    | zero => exact absurd rfl hn
    | succ n => exact ⟨rfl, (conj_entry n).symm⟩

theorem jacobi_symm (x y : ℕ →₀ ℂ) :
    ⟪toL2 basis (jacobi x), toL2 basis y⟫_ℂ = ⟪toL2 basis x, toL2 basis (jacobi y)⟫_ℂ := by
  rw [inner_toL2, inner_toL2]
  exact isAdjointPair.basisInner_add_apply x y

/-- The sequence `(-1)^⌊n / 2⌋ / (⌊n / 2⌋ + 1)` on the `n` with the parity `i`, zero elsewhere. -/
def sol (i n : ℕ) : ℂ := if n % 2 = i then (-1) ^ (n / 2) / ((n / 2 : ℕ) + 1) else 0

theorem memℓp_sol (i : ℕ) : Memℓp (sol i) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h1 : Summable fun n : ℕ ↦ 4 * (1 / ((n : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun n ↦ by push_cast; rfl).mul_left 4
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h1
  rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, sol]
  split_ifs with h
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have h2 : ‖(((n / 2 : ℕ) : ℂ) + 1)‖ = ((n / 2 : ℕ) : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have h3 : (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
      have : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      exact_mod_cast this
    rw [h2, div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul]
    calc ((n : ℝ) + 1) ^ 2 ≤ (2 * (((n / 2 : ℕ) : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = _ := by ring
  · rw [norm_zero, zero_pow two_ne_zero]
    positivity

/-- The two solutions as square-summable sequences. -/
def solL2 (i : ℕ) : ℓ²(ℕ, ℂ) := ⟨sol i, memℓp_sol i⟩

theorem inner_basis (n : ℕ) (φ : ℓ²(ℕ, ℂ)) : ⟪toL2 basis (basis n), φ⟫_ℂ = φ n := by
  have h : toL2 basis (basis n) = lp.single 2 n (1 : ℂ) := lp.ext (funext fun k ↦ by
    rw [toL2_apply, basis.repr_self, lp.single_apply, Finsupp.single_eq_pi_single])
  rw [h, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

/-- The equations for the solutions, in the rows `n + 1`. -/
theorem entry_mul_sol_add (i n : ℕ) :
    entry (n + 1) * sol i (n + 2) + entry n * sol i n = 0 := by
  have h1 : (n + 2) / 2 = n / 2 + 1 := by omega
  have h2 : (n + 2) % 2 = n % 2 := by omega
  have h3 : ((n / 2 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have h4 : ((n / 2 : ℕ) : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n / 2 + 1)
  rw [entry, entry, sol, sol, h2, show n + 1 + 1 = n + 2 from rfl, h1]
  split_ifs
  · push_cast
    field_simp
    ring
  · ring

/-- `T u = 0` for the even solution and `T q = δ_0` for the odd one, as infinite sums of matrix
elements. -/
theorem inner_jacobi_basis (i n : ℕ) :
    ⟪toL2 basis (jacobi (basis n)), solL2 i⟫_ℂ = if n = 0 then entry 0 * sol i 1 else 0 := by
  rw [jacobi_basis, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
    inner_basis, inner_basis, conj_entry]
  cases n with
  | zero => simp [solL2, entryPred]
  | succ n =>
    rw [ite_eq_right n.succ_ne_zero, entryPred, conj_entry]
    exact entry_mul_sol_add i n

theorem inner_jacobi (i : ℕ) (x : ℕ →₀ ℂ) :
    ⟪toL2 basis (jacobi x), solL2 i⟫_ℂ =
      ⟪toL2 basis x, (entry 0 * sol i 1) • toL2 basis (basis 0)⟫_ℂ := by
  induction basis.mem_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    rw [inner_jacobi_basis, inner_smul_right, inner_basis, toL2_apply, basis.repr_self,
      Finsupp.single_apply]
    by_cases h : n = 0 <;> simp [h, eq_comm]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, inner_add_left, inner_add_left, hy, hz]
  | smul a y _ hy => rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_left, hy]

/-- **Quadratic growth is not enough**: the closure of the symmetric tridiagonal matrix with zero
diagonal and the off-diagonal entries `(⌊n / 2⌋ + 1) (⌊(n + 1) / 2⌋ + 1)` is not self-adjoint. -/
theorem not_isSelfAdjoint_closure : ¬IsSelfAdjoint (operatorOn (toL2 basis) jacobi).closure := by
  intro h
  have h2 := inner_symm_of_isSelfAdjoint_closure (denseRange_toL2 basis) jacobi_symm h
    (inner_jacobi 1) (inner_jacobi 0)
  rw [inner_smul_left, inner_smul_right, inner_basis] at h2
  norm_num [solL2, sol, entry] at h2

/-- The off-diagonal entries grow quadratically. -/
theorem hasGrowth_jacobi : HasGrowth basis (fun _ ↦ ()) (fun n : ℕ ↦ (n : ℝ) + 1) 2 jacobi := by
  have h := HasGrowth.of_adjointPairs (ι := Unit) (ω := 0) (m := 2) (fun _ : Unit ↦ isAdjointPair)
    (comp := fun _ ↦ ()) (fun _ _ _ ↦ rfl) (K := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by simp)
    (c := fun _ ↦ 1) (d := fun _ ↦ 1) (fun _ n _ ↦ by simp) (fun _ n ↦ ?_)
  · convert h using 1
    refine basis.ext fun n ↦ ?_
    rw [LinearMap.add_apply, diagonalEnd_basis]
    simp [jacobi]
  · have h1 : ‖entry n‖ = ((n / 2 : ℕ) + 1 : ℝ) * (((n + 1) / 2 : ℕ) + 1) := by
      rw [entry, norm_mul, ← Nat.cast_add_one, ← Nat.cast_add_one, Complex.norm_natCast,
        Complex.norm_natCast, Nat.cast_add_one, Nat.cast_add_one]
    have h2 : ((n / 2 : ℕ) : ℝ) + 1 ≤ n + 1 := by
      have : n / 2 ≤ n := by omega
      gcongr
    have h3 : (((n + 1) / 2 : ℕ) : ℝ) + 1 ≤ n + 1 := by
      have : (n + 1) / 2 ≤ n := by omega
      gcongr
    rw [h1, one_mul, sq]
    exact mul_le_mul h2 h3 (by positivity) (by positivity)

/-- **The matrix is not bounded from below.** It has all other properties that are required in
`ManyBody.HasGrowth.isSelfAdjoint_closure_of_semibounded`, with `K(n) = n + 1`. -/
theorem not_exists_lower_bound : ¬∃ A : ℝ, ∀ x, -A * ‖toL2 basis x‖ ^ 2 ≤
    (⟪toL2 basis x, toL2 basis (jacobi x)⟫_ℂ).re := fun ⟨A, hA⟩ ↦ by
  refine not_isSelfAdjoint_closure (hasGrowth_jacobi.isSelfAdjoint_closure_of_semibounded
    (fun n ↦ by simp) (fun _ R ↦ ?_) hA)
  refine (Set.finite_Iic ⌈R⌉₊).subset fun n hn ↦ ?_
  have h1 : (n : ℝ) ≤ ⌈R⌉₊ := by linarith [hn.2, Nat.le_ceil R]
  exact_mod_cast h1

end ManyBody.JacobiCounterexample

end
