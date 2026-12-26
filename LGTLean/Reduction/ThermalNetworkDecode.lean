/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.MomentGrowth
import LGTLean.Reduction.ThermalNetworkCutoff

/-!
# Undoing an isometric encoding of a state on finitely many basis states

Let `J : ℓ²(Z₀) → ℓ²(Z)` be an isometry that maps the kept basis states of `Z₀` to combinations of
the kept basis states of `Z`, and the others to combinations of the others. Let `V` be the matrix of
`J` between the kept basis states (`LGT.rectMatrix`). If `σ` is a positive matrix on the kept states
of `Z` such that `J J† σ` is a density matrix near an encoded state `J ρ J†`, then `V† σ V` is a
density matrix near `ρ` (`LGT.decode_state`).
-/

open Finset ManyBody Matrix
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

variable {Z₀ Z Z₁ A₀ A A₁ : Type*}

/-- **The matrix of an operator** between finitely many basis states of two spaces. -/
def rectMatrix (j : A ↪ Z) (j₀ : A₀ ↪ Z₀) (X : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z, ℂ)) : Matrix A A₀ ℂ :=
  Matrix.of fun a b ↦ X (ketL2 (j₀ b)) (j a)

theorem rectMatrix_self (j : A ↪ Z) (X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    rectMatrix j j X = compressMatrix j X := rfl

/-- The matrix of a product, if the first operator maps the kept basis states to their span. -/
theorem rectMatrix_mul_of_right [Fintype A] {j₁ : A₁ ↪ Z₁} {j : A ↪ Z} {j₀ : A₀ ↪ Z₀}
    (X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z₁, ℂ)) {Y : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (h : ∀ b, ∀ z, (∀ a, j a ≠ z) → Y (ketL2 (j₀ b)) z = 0) :
    rectMatrix j₁ j₀ (X ∘L Y) = rectMatrix j₁ j X * rectMatrix j j₀ Y := by
  ext a b
  rw [Matrix.mul_apply]
  change X (Y (ketL2 (j₀ b))) (j₁ a) = _
  have h1 := (hasSum_smul_ketL2 (Y (ketL2 (j₀ b)))).mapL
    ((lp.evalCLM ℂ (fun _ : Z₁ ↦ ℂ) 2 (j₁ a)) ∘L X)
  have h2 : (∑' z, ((lp.evalCLM ℂ (fun _ : Z₁ ↦ ℂ) 2 (j₁ a)) ∘L X)
      (Y (ketL2 (j₀ b)) z • ketL2 z)) = X (Y (ketL2 (j₀ b))) (j₁ a) := h1.tsum_eq
  rw [← h2, tsum_eq_sum (s := univ.map j) fun z hz ↦ ?_, sum_map]
  · refine sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  · rw [h b z fun a ha ↦ hz (mem_map.2 ⟨a, mem_univ a, ha⟩), zero_smul, map_zero]

theorem conjTranspose_rectMatrix (j : A ↪ Z) (j₀ : A₀ ↪ Z₀) (X : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    (rectMatrix j j₀ X)ᴴ = rectMatrix j₀ j (ContinuousLinearMap.adjoint X) := by
  ext a b
  change star (X (ketL2 (j₀ a)) (j b)) = ContinuousLinearMap.adjoint X (ketL2 (j b)) (j₀ a)
  rw [← inner_ketL2, ← inner_ketL2 (j₀ a), ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

/-- The matrix of a product, if the last operator does not connect other basis states with the kept
ones. -/
theorem rectMatrix_mul_of_left [Fintype A] {j₁ : A₁ ↪ Z₁} {j : A ↪ Z} {j₀ : A₀ ↪ Z₀}
    {X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z₁, ℂ)} (Y : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z, ℂ))
    (h : ∀ a, ∀ z, (∀ b, j b ≠ z) → X (ketL2 z) (j₁ a) = 0) :
    rectMatrix j₁ j₀ (X ∘L Y) = rectMatrix j₁ j X * rectMatrix j j₀ Y := by
  refine conjTranspose_injective ?_
  rw [conjTranspose_mul, conjTranspose_rectMatrix, conjTranspose_rectMatrix,
    conjTranspose_rectMatrix, ContinuousLinearMap.adjoint_comp]
  refine rectMatrix_mul_of_right _ fun a z hz ↦ ?_
  have h1 : ContinuousLinearMap.adjoint X (ketL2 (j₁ a)) z = star (X (ketL2 z) (j₁ a)) := by
    rw [← inner_ketL2, ← inner_ketL2 (j₁ a), ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  rw [h1, h a z hz, star_zero]

variable [Fintype A] [DecidableEq A] [Fintype A₀] [DecidableEq A₀]

omit [Fintype A] in
theorem compressMatrix_one (j : A ↪ Z) :
    compressMatrix j (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) = 1 := by
  classical
  ext a b
  change ketL2 (j b) (j a) = _
  rw [ketL2_apply, Matrix.one_apply]
  by_cases h : a = b <;> simp [h]

/-- **The decoded state.** -/
theorem decode_state {j : A ↪ Z} {j₀ : A₀ ↪ Z₀} {J : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hJ : ContinuousLinearMap.adjoint J ∘L J = 1)
    (h₁ : ∀ a, ∀ z, (∀ b, j b ≠ z) → J (ketL2 (j₀ a)) z = 0)
    (h₂ : ∀ a, ∀ z, (∀ b, j₀ b ≠ z) → J (ketL2 z) (j a) = 0) {σ Q : Matrix A A ℂ}
    (hσ : σ.PosSemidef) (hQ : Q * σ = compressMatrix j (J ∘L ContinuousLinearMap.adjoint J) * σ)
    (htr : (Q * σ).trace = 1) :
    ((rectMatrix j j₀ J)ᴴ * σ * rectMatrix j j₀ J).PosSemidef ∧
      ((rectMatrix j j₀ J)ᴴ * σ * rectMatrix j j₀ J).trace = 1 ∧
      ∀ O : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z₀, ℂ),
        ((rectMatrix j j₀ J)ᴴ * σ * rectMatrix j j₀ J * compressMatrix j₀ O).trace =
          (Q * σ * compressMatrix j (J ∘L O ∘L ContinuousLinearMap.adjoint J)).trace := by
  set V := rectMatrix j j₀ J with hV
  have hVs : Vᴴ = rectMatrix j₀ j (ContinuousLinearMap.adjoint J) := conjTranspose_rectMatrix _ _ _
  have hVV : Vᴴ * V = 1 := by
    rw [hVs, ← rectMatrix_mul_of_right _ h₁, hJ]
    exact compressMatrix_one j₀
  have hO : ∀ O : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z₀, ℂ),
      compressMatrix j (J ∘L O ∘L ContinuousLinearMap.adjoint J) =
        V * compressMatrix j₀ O * Vᴴ := fun O ↦ by
    have h3 : ∀ b, ∀ z, (∀ a, j₀ a ≠ z) →
        ContinuousLinearMap.adjoint J (ketL2 (j b)) z = 0 := fun b z hz ↦ by
      rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2,
        h₂ b z hz, map_zero]
    rw [← rectMatrix_self, rectMatrix_mul_of_left _ h₂, rectMatrix_mul_of_right _ h3, hVs,
      Matrix.mul_assoc]
    rfl
  have hP : compressMatrix j (J ∘L ContinuousLinearMap.adjoint J) = V * Vᴴ := by
    have h3 := hO 1
    rw [compressMatrix_one, Matrix.mul_one] at h3
    exact h3
  rw [hP] at hQ
  refine ⟨hσ.conjTranspose_mul_mul_same V, ?_, fun O ↦ ?_⟩
  · rw [← htr, hQ, trace_mul_comm, ← Matrix.mul_assoc]
  · rw [hQ, hO]
    calc _ = (V * (Vᴴ * V) * compressMatrix j₀ O * Vᴴ * σ).trace := by
          rw [hVV, Matrix.mul_one, trace_mul_comm (Vᴴ * σ * V), ← Matrix.mul_assoc,
            trace_mul_comm _ V]
          simp only [Matrix.mul_assoc]
      _ = (V * compressMatrix j₀ O * Vᴴ * (V * Vᴴ * σ)).trace := by
          rw [hVV, Matrix.mul_one]
          congr 1
          calc _ = V * compressMatrix j₀ O * (Vᴴ * V) * (Vᴴ * σ) := by
                rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := trace_mul_comm _ _

omit [DecidableEq A] [Fintype A₀] [DecidableEq A₀] in
/-- **The symmetries of the decoded state.** -/
theorem decode_symmetry [Fintype A₀] {j : A ↪ Z} {j₀ : A₀ ↪ Z₀} {J : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hJ : ContinuousLinearMap.adjoint J ∘L J = 1)
    (h₁ : ∀ a, ∀ z, (∀ b, j b ≠ z) → J (ketL2 (j₀ a)) z = 0)
    {U : ℓ²(Z₀, ℂ) →L[ℂ] ℓ²(Z₀, ℂ)} {U' : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hU : U' ∘L J = J ∘L U)
    (hc : Commute (J ∘L ContinuousLinearMap.adjoint J) U')
    (hU₀ : ∀ a, ∀ z, (∀ b, j₀ b ≠ z) → U (ketL2 z) (j₀ a) = 0) {σ : Matrix A A ℂ}
    (hσ : compressMatrix j U' * σ = σ) :
    compressMatrix j₀ U * ((rectMatrix j j₀ J)ᴴ * σ * rectMatrix j j₀ J) =
      (rectMatrix j j₀ J)ᴴ * σ * rectMatrix j j₀ J := by
  have h1 : U ∘L ContinuousLinearMap.adjoint J = ContinuousLinearMap.adjoint J ∘L U' := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have h2 : ∀ y, ContinuousLinearMap.adjoint J (J y) = y := fun y ↦ DFunLike.congr_fun hJ y
    have h3 : U' (J (ContinuousLinearMap.adjoint J x)) = J (U (ContinuousLinearMap.adjoint J x)) :=
      DFunLike.congr_fun hU _
    have h4 : J (ContinuousLinearMap.adjoint J (U' x)) = U' (J (ContinuousLinearMap.adjoint J x)) :=
      DFunLike.congr_fun hc.eq x
    change U (ContinuousLinearMap.adjoint J x) = ContinuousLinearMap.adjoint J (U' x)
    rw [← h2 (U _), ← h3, ← h4, h2]
  have h5 : compressMatrix j₀ U * (rectMatrix j j₀ J)ᴴ = (rectMatrix j j₀ J)ᴴ *
      compressMatrix j U' := by
    have h6 : ∀ a, ∀ z, (∀ b, j b ≠ z) →
        ContinuousLinearMap.adjoint J (ketL2 z) (j₀ a) = 0 := fun a z hz ↦ by
      rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2,
        h₁ a z hz, map_zero]
    rw [conjTranspose_rectMatrix, ← rectMatrix_self, ← rectMatrix_self,
      ← rectMatrix_mul_of_left (j := j₀) _ hU₀, h1, rectMatrix_mul_of_left (j := j) _ h6]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5, Matrix.mul_assoc _ (compressMatrix j U'), hσ]

omit [DecidableEq A] [Fintype A₀] [DecidableEq A₀] in
/-- The projection onto the vectors that all projections fix, on a matrix that all but one of them
fix. -/
theorem fixedProjection_mul_eq {ν : Type*} {O : ν → Matrix A A ℂ} {Q σ : Matrix A A ℂ}
    (hQ : IsFixedProjectionOf O Q) (i₀ : ν) (hh : (O i₀).IsHermitian) (h2 : O i₀ * O i₀ = O i₀)
    (hc : ∀ i, Commute (O i) (O i₀)) (hσ : ∀ i, i ≠ i₀ → O i * σ = σ) : Q * σ = O i₀ * σ := by
  have h3 : Q * O i₀ = Q := by
    have h4 := congrArg conjTranspose (hQ.mul_eq i₀)
    rwa [conjTranspose_mul, hh.eq, hQ.isHermitian.eq] at h4
  have h5 : Q * (O i₀ * σ) = O i₀ * σ := hQ.mul_of_forall fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, ← Matrix.mul_assoc, h2]
    · rw [← Matrix.mul_assoc, (hc i).eq, Matrix.mul_assoc, hσ i hi]
  rw [← h5, ← Matrix.mul_assoc, h3]

omit [DecidableEq A] [Fintype A₀] [DecidableEq A₀] in
/-- A matrix that a diagonal sign fixes vanishes where the sign is not one. -/
theorem eq_one_of_diagonalEnd_mul {M : Type*} [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis Z ℂ M} {j : A ↪ Z} {g : Z → ℂ} (hg : ∀ x, g x * g x = 1) {σ : Matrix A A ℂ}
    (h : compressMatrix j (extendL2 B (diagonalEnd B g)) * σ = σ) {a a' : A} (h0 : σ a a' ≠ 0) :
    g (j a) = 1 := by
  classical
  have h1 : compressMatrix j (extendL2 B (diagonalEnd B g)) = diagonal fun a ↦ g (j a) := by
    ext c c'
    have hn : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
      rcases mul_self_eq_one_iff.1 (hg x) with h | h <;> rw [h] <;> simp
    rw [compressMatrix_apply, ManyBody.extendL2_diagonalEnd_apply zero_le_one hn, ketL2_apply]
    by_cases hc : c = c' <;> simp [hc]
  rw [h1] at h
  have h2 := congrFun (congrFun h a) a'
  rw [diagonal_mul] at h2
  exact mul_right_cancel₀ h0 (h2.trans (one_mul _).symm)

end LGT

end
