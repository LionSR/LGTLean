/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldMagnetization

/-!
# Comparing largest eigenvalues by positive approximate eigenvectors

Let `A` be a real symmetric matrix with a strictly positive eigenvector `g`, `A g = μ g`. If a
strictly positive function `f` is an approximate eigenvector with a pointwise relative error,
`|A f − Λ f| ≤ C f`, then `|μ − Λ| ≤ C`; this follows by pairing with `g`. The error is measured
relative to `f`, so nothing is lost when `f` is a function on a smaller system regarded as a
function on a larger one.

The Ising matrix in a longitudinal field has such an eigenvector. Let `V = (ℤ/L)²` be the periodic
square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to `x + e₁` and `x + e₂`. A spin
configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`. The transverse-field Ising
Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where `X_x` flips the spin at `x`,
`a` is the bond coupling and `b` the transverse field. The library works with the real symmetric
matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition `twistedMatrix (fun _ ↦ 1) a b`),
so the ground states of `H` are the eigenvectors of `M` for its largest eigenvalue. In a
longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`).

## Main results

* `LGT.Ising.Boundary.positive_comparison`: the comparison of `μ` and `Λ`.
* `LGT.Ising.Boundary.field_positive`: a strictly positive eigenvector for the largest eigenvalue of
  `M_u`.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

/-- Let `A` be a real symmetric matrix, `f` and `g` strictly positive functions with `A g = μ g` and
`|A f − Λ f| ≤ C f` pointwise. Then `|μ − Λ| ≤ C`. -/
theorem positive_comparison {X : Type*} [Fintype X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A.IsHermitian) {f g : X → ℝ} {Λ μ C : ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (he : A *ᵥ g = μ • g)
    (ha : ∀ x, |(A *ᵥ f) x - Λ * f x| ≤ C * f x) :
    |μ - Λ| ≤ C := by
  have hp : 0 < ∑ x, g x * f x := sum_pos (fun x _ ↦ mul_pos (hg x) (hf x)) univ_nonempty
  have hs : ∑ x, g x * (A *ᵥ f) x = μ * ∑ x, g x * f x := by
    change g ⬝ᵥ A *ᵥ f = μ * (g ⬝ᵥ f)
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.isSymm.eq, he, smul_dotProduct, smul_eq_mul]
  have hs' : ∑ x, g x * ((A *ᵥ f) x - Λ * f x) = (μ - Λ) * ∑ x, g x * f x := by
    simp only [mul_sub, sum_sub_distrib, hs, mul_left_comm (g _) Λ, ← mul_sum, sub_mul]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, ← hs', abs_of_pos hp, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_pos (hg x), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (ha x) (hg x).le

variable {L : ℕ} [NeZero L] {a b u : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal

/-- For `b > 0` and every real field `u` the matrix `M + u S` has a strictly positive eigenvector
for its largest eigenvalue. -/
theorem field_positive (hb : 0 < b) {i : 𝕌}
    (hi : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues i) :
    ∃ f : 𝕌 → ℝ, (∀ U, 0 < f U) ∧
      addField (periodicMatrix L a b) spinTotal u *ᵥ f = (ℍ u).eigenvalues i • f := by
  let A := addField (periodicMatrix L a b) spinTotal u
  let M := (ℍ u)
  have he (U U' : 𝕌) (hne : U ≠ U') : A U U' = periodicMatrix L a b U U' := by
    unfold A
    rw [addField, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply_ne _ hne, smul_zero, add_zero]
  have hp (U U' : 𝕌) (hne : U ≠ U') : 0 ≤ A U U' := by
    rw [he U U' hne]
    exact twistedMatrix_nonneg _ _ hb.le _ _ hne
  let v := M.eigenfunction i
  have hv : ∑ U, v U ^ 2 = 1 := by simpa only [v, sq, ite_true] using M.sum_eigenfunction_mul i i
  have hf : A *ᵥ (fun U ↦ |v U|) = M.eigenvalues i • (fun U ↦ |v U|) :=
    M.mulVec_eq_of_le_energy hi (by
      simp only [sq_abs, v, ← M.energy_eigenfunction]
      exact Matrix.IsHermitian.energy_le_abs hp _)
  refine ⟨_, fun x ↦ ?_, hf⟩
  refine abs_pos.mpr fun hx ↦ ?_
  have hz : ∀ U, v U = 0 := twistedMatrix_connected (fun _ ↦ 1) a hb
    {U | v U = 0} x hx fun U hU U' hu hne ↦ by
      have hv₀ := congrFun hf U
      rw [Pi.smul_apply, show v U = 0 from hU, abs_zero, smul_zero, mulVec, dotProduct] at hv₀
      have hp₀ (W) (_ : W ∈ univ) : 0 ≤ A U W * |v W| := by
        by_cases h : U = W
        · rw [← h, show v U = 0 from hU, abs_zero, mul_zero]
        exact mul_nonneg (hp U W h) (abs_nonneg _)
      have hd := (sum_eq_zero_iff_of_nonneg hp₀).mp hv₀ U' (mem_univ _)
      rw [he U U' hne] at hd
      exact abs_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hu.ne')
  simp [hz] at hv

end LGT.Ising.Boundary
