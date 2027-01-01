/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReflectionPositivity

/-!
# Reflection positivity of a system that is embedded in two halves

A system with the states `Y` need not be the product of two halves with the states `X`: in a lattice
gauge theory the links that are cut by the plane belong to both. Let `W` be an isometry from the
states of the system to those of two halves that intertwines the Hamiltonians, the projection onto
the physical states and the observable. Then the trace over the system is the trace over the two
halves with the projection `W W*` onto the range of `W`
(`LGT.trace_exp_mul_eq_of_intertwines`). If this projection is a sum of `Q ⊗ Q̄` with even `Q`,
reflection positivity with fermions passes to the system
(`LGT.trace_exp_nonneg_of_intertwines`).

For the splitting of the links at the plane `W W*` is the projection onto the states that are
gauge invariant at the midpoints, see `LGTLean/Realization/SplitLink.lean`.

The file mentions no gauge theory in its statements and belongs in QICLean, with
`LGTLean.Net.ReflectionPositivity`.
-/

open Matrix NormedSpace
open scoped Kronecker ComplexOrder Matrix.Norms.Operator

noncomputable section

namespace LGT

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A matrix that intertwines two matrices intertwines their exponentials. -/
theorem exp_mul_eq_mul_exp {Z : Type*} [Fintype Z] [DecidableEq Z] {W : Matrix Z Y ℂ}
    {H : Matrix Y Y ℂ} {H' : Matrix Z Z ℂ} (h : H' * W = W * H) :
    NormedSpace.exp H' * W = W * NormedSpace.exp H := by
  have hp : ∀ k : ℕ, H' ^ k * W = W * H ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) H').map
    (AddMonoidHom.mk' (fun M : Matrix Z Z ℂ ↦ M * W) fun _ _ ↦ Matrix.add_mul _ _ _)
    (continuous_id.matrix_mul continuous_const)
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) H).map
    (AddMonoidHom.mk' (fun M : Matrix Y Y ℂ ↦ W * M) fun _ _ ↦ Matrix.mul_add _ _ _)
    (continuous_const.matrix_mul continuous_id)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  change ((k.factorial : ℂ)⁻¹ • H' ^ k) * W = W * ((k.factorial : ℂ)⁻¹ • H ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hp]

/-- **The trace over a system that is embedded by an isometry.** -/
theorem trace_exp_mul_eq_of_intertwines {Z : Type*} [Fintype Z] [DecidableEq Z]
    {W : Matrix Z Y ℂ} (hW : Wᴴ * W = 1) {H O : Matrix Y Y ℂ} {H' O' : Matrix Z Z ℂ}
    (hH : H' * W = W * H) (hO : O' * W = W * O) :
    (NormedSpace.exp H * O).trace = (NormedSpace.exp H' * O' * (W * Wᴴ)).trace := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ O' W, hO, ← Matrix.mul_assoc,
    exp_mul_eq_mul_exp hH, Matrix.mul_assoc W,
    Matrix.trace_mul_comm (W * (NormedSpace.exp H * O)), ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- **Reflection positivity with fermions for a system embedded in two halves.** Let `F`, `F² = 1`,
be the parity of the left half and `s = ±1`. Let the isometry `W` intertwine `K` with

`A₀ ⊗ 1 + 1 ⊗ Ā₀ + s i Σ_c (A_c F) ⊗ Ā_c + Σ_k B_k ⊗ B̄_k`,

`P` with `Σ_j P_j ⊗ P̄_j` and `O` with `C ⊗ C̄`, and let `W W* = Σ_i Q_i ⊗ Q̄_i`, where the `A_c`
are odd and `A₀`, `B_k`, `P_j`, `C` and `Q_i` are even. Then `tr (e^K P O) ≥ 0`. -/
theorem trace_exp_nonneg_of_intertwines {ι κ η ν : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [Fintype ν] {F : Matrix X X ℂ} (hF : F * F = 1) {s : ℝ} (hs : s * s = 1)
    {A₀ C : Matrix X X ℂ} {A : ι → Matrix X X ℂ} {B : κ → Matrix X X ℂ} {P : η → Matrix X X ℂ}
    {Q : ν → Matrix X X ℂ} (h₀ : Commute F A₀) (hA : ∀ c, F * A c = -(A c * F))
    (hB : ∀ k, Commute F (B k)) (hP : ∀ j, Commute F (P j)) (hC : Commute F C)
    (hQ : ∀ i, Commute F (Q i)) {W : Matrix (X × X) Y ℂ} (hW : Wᴴ * W = 1)
    (hWQ : W * Wᴴ = ∑ i, Q i ⊗ₖ conjMatrix (Q i)) {K P' O : Matrix Y Y ℂ}
    (hK : (A₀ ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A₀ +
      (s * Complex.I : ℂ) • IsReflectionPositive.oddCoupling F A +
        ∑ k, B k ⊗ₖ conjMatrix (B k)) * W = W * K)
    (hP' : (∑ j, P j ⊗ₖ conjMatrix (P j)) * W = W * P') (hO : (C ⊗ₖ conjMatrix C) * W = W * O) :
    0 ≤ (NormedSpace.exp K * (P' * O)).trace := by
  have hPO : (∑ j, P j ⊗ₖ conjMatrix (P j)) * (C ⊗ₖ conjMatrix C) * W = W * (P' * O) := by
    rw [Matrix.mul_assoc, hO, ← Matrix.mul_assoc, hP', Matrix.mul_assoc]
  rw [trace_exp_mul_eq_of_intertwines hW hK hPO, hWQ]
  -- the product of the even operators
  have h1 : (∑ j, P j ⊗ₖ conjMatrix (P j)) * (C ⊗ₖ conjMatrix C) *
      (∑ i, Q i ⊗ₖ conjMatrix (Q i)) =
        ∑ x : η × ν, (P x.1 * C * Q x.2) ⊗ₖ conjMatrix (P x.1 * C * Q x.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, conjMatrix_mul, conjMatrix_mul]
  have h2 := IsReflectionPositive.trace_exp_fermion_nonneg (P := fun x : η × ν ↦
    P x.1 * C * Q x.2) hF hs h₀ hA hB (fun x ↦ ((hP x.1).mul_right hC).mul_right (hQ x.2))
    (Commute.one_right F)
  rw [conjMatrix_one, one_kronecker_one, mul_one, ← h1] at h2
  rwa [Matrix.mul_assoc]

end LGT

end
