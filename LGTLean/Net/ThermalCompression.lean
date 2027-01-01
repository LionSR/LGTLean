/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.ThermalCluster
import LGTLean.Net.ThermalCutoff

/-!
# The Gibbs state of a truncated Hamiltonian as a matrix

Let `ρ` be the Gibbs state of `H = u + T` on a closed subspace of `ℓ²(Z)`
(`LGT.IsThermalFamily`), let `A` be a finite set of basis states, and let `H_A` be the Hermitian
matrix of `H` between them. Let `P_A` be the projection onto the vectors of the subspace with
support in `A`, and let it commute with `H_A`. If the weight of `ρ`
outside `A` is at most `t < 1`, then `tr (P_A e^{-β H_A}) > 0` and

`|tr (ρ O) - tr (P_A e^{-β H_A} O_A) / tr (P_A e^{-β H_A})| ≤ 2 ‖O‖ (2 t + β ‖T‖ t^{1/2})^{1/2}`

for every bounded `O` with the matrix `O_A` between the states of `A`
(`LGT.IsThermalFamily.norm_expectation_sub_trace_le`). This is
`LGT.IsThermalFamily.norm_expectation_sub_le_of_cutoff` for the eigenvectors of `H_A`.

This file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

/-- **Eigenvectors of a Hermitian matrix in the range of a projection that commutes with it.** The
columns of `Y` are orthonormal, `Y Y† = P` and `H Y = Y μ`. -/
theorem exists_eigenbasis_of_commute {A : Type*} [Fintype A] [DecidableEq A] {H P : Matrix A A ℂ}
    (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P) (hPH : Commute P H) :
    ∃ (S : Finset A) (Y : Matrix A S ℂ) (m : S → ℝ), Yᴴ * Y = 1 ∧ Y * Yᴴ = P ∧
      H * Y = Y * diagonal (fun i ↦ (m i : ℂ)) := by
  classical
  obtain ⟨S, V, hV, hVP⟩ := ClusterExpansion.exists_isometry_mul_conjTranspose_eq hP hP2
  have hH' : (Vᴴ * H * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hH
  set W : Matrix S S ℂ := (hH'.eigenvectorUnitary : Matrix S S ℂ) with hW
  have hWW : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hH'.eigenvectorUnitary.property
  have hWW' : W * Wᴴ = 1 := Unitary.mul_star_self_of_mem hH'.eigenvectorUnitary.property
  have hspec : Vᴴ * H * V = W * diagonal (fun i ↦ (hH'.eigenvalues i : ℂ)) * Wᴴ := by
    have h1 := hH'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  have hHV : H * V = V * (Vᴴ * H * V) := by
    calc H * V = H * V * (Vᴴ * V) := by rw [hV, Matrix.mul_one]
      _ = H * P * V := by rw [← hVP]; simp only [Matrix.mul_assoc]
      _ = P * H * V := by rw [hPH.eq]
      _ = _ := by rw [← hVP]; simp only [Matrix.mul_assoc]
  refine ⟨S, V * W, hH'.eigenvalues, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hWW]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW', Matrix.one_mul, hVP]
  · calc H * (V * W) = V * (Vᴴ * H * V) * W := by rw [← Matrix.mul_assoc, hHV]
      _ = V * (W * diagonal (fun i ↦ (hH'.eigenvalues i : ℂ)) * Wᴴ) * W :=
        congrArg (fun M ↦ V * M * W) hspec
      _ = V * W * diagonal (fun i ↦ (hH'.eigenvalues i : ℂ)) * (Wᴴ * W) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.mul_one]

variable {Z η : Type*}

theorem inner_finiteL2_finiteL2 {A : Type*} [Fintype A] (j : A ↪ Z) (f g : A → ℂ) :
    ⟪finiteL2 j f, finiteL2 j g⟫_ℂ = star f ⬝ᵥ g := by
  rw [inner_finiteL2_left]
  congr 1
  funext a
  exact finiteL2_apply j g a

namespace IsThermalFamily

variable {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ}
  {z : ℝ}

/-- **The Gibbs state is close to that of the matrix of `H` between finitely many basis states**, if
it has little weight outside them. The matrix `P` is the projection onto the vectors of the subspace
with support in the finite set. -/
theorem norm_expectation_sub_trace_le (h : IsThermalFamily u T β ψ lam p z) (hu : ∀ x, 0 ≤ u x)
    (hT : IsSelfAdjoint T) (hβ : 0 < β) {A : Type*} [Fintype A] [DecidableEq A] (j : A ↪ Z)
    {H P : Matrix A A ℂ} (hH : H = diagonal (fun a ↦ (u (j a) : ℂ)) + compressMatrix j T)
    (hHh : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P) (hPH : Commute P H)
    (hPψ : ∀ k, P *ᵥ (fun a ↦ ψ k (j a)) = fun a ↦ ψ k (j a))
    (hPφ : ∀ g : A → ℂ, P *ᵥ g = g →
      HasSum (fun k ↦ ‖⟪ψ k, finiteL2 j g⟫_ℂ‖ ^ 2) (‖finiteL2 j g‖ ^ 2)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (ht : ∑' k, p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) ≤ t) :
    0 < (P * NormedSpace.exp (-(β • H))).trace.re ∧
      ∀ (O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) {x : ℂ},
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
        ‖x - ((P * NormedSpace.exp (-(β • H))).trace⁻¹ • (P * NormedSpace.exp (-(β • H))) *
          compressMatrix j O).trace‖ ≤ 2 * ‖O‖ * √(2 * t + β * ‖T‖ * √t) := by
  classical
  obtain ⟨S, Y, m, hY, hYP, hHY⟩ := exists_eigenbasis_of_commute hHh hP hP2 hPH
  -- the Gibbs operator in the eigenvectors
  set e : S → ℝ := fun i ↦ Real.exp (-(β * m i)) with he
  have hexp : P * NormedSpace.exp (-(β • H)) = Y * diagonal (fun i ↦ (e i : ℂ)) * Yᴴ := by
    have h1 : Yᴴ * H = diagonal (fun i ↦ (m i : ℂ)) * Yᴴ := by
      have h2 := congrArg conjTranspose hHY
      rw [conjTranspose_mul, conjTranspose_mul, hHh.eq, diagonal_conjTranspose] at h2
      rw [h2]
      congr 2
      funext i
      simp
    have h2 : Yᴴ * -(β • H) = diagonal (fun i ↦ (-(β * m i) : ℂ)) * Yᴴ := by
      rw [Matrix.mul_neg, Matrix.mul_smul, h1, ← Matrix.smul_mul, ← Matrix.neg_mul]
      congr 1
      ext i i'
      by_cases hi : i = i' <;> simp [hi]
    have h3 := ClusterExpansion.mul_exp_of_mul_eq h2
    rw [Matrix.exp_diagonal] at h3
    rw [← hYP, Matrix.mul_assoc, h3, Matrix.mul_assoc]
    congr 3
    funext i
    rw [Pi.coe_exp, he, ← Complex.exp_eq_exp_ℂ]
    push_cast
    rfl
  have htr : ∀ X : Matrix A A ℂ, (P * NormedSpace.exp (-(β • H)) * X).trace =
      ∑ i, (e i : ℂ) * (star (fun a ↦ Y a i) ⬝ᵥ X *ᵥ fun a ↦ Y a i) := by
    intro X
    rw [hexp, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    simp only [trace, diag_apply, diagonal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hYcol : ∀ i i', star (fun a ↦ Y a i) ⬝ᵥ (fun a ↦ Y a i') = if i = i' then 1 else 0 := by
    intro i i'
    have h1 := congrFun (congrFun hY i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have htr1 : (P * NormedSpace.exp (-(β • H))).trace = ((∑ i, e i : ℝ) : ℂ) := by
    have h1 := htr 1
    rw [Matrix.mul_one] at h1
    rw [h1]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.one_mulVec, hYcol, ite_eq_left rfl, mul_one]
  -- the eigenvectors in the space
  set φ : S → ℓ²(Z, ℂ) := fun i ↦ finiteL2 j fun a ↦ Y a i with hφdef
  have hφ : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    intro i i'
    rw [hφdef]
    simp only
    rw [inner_finiteL2_finiteL2, hYcol]
  set F : Finset Z := Finset.univ.map j with hF
  have hφF : ∀ i, ∀ x ∉ F, φ i x = 0 := fun i x hx ↦
    finiteL2_apply_of_notMem j _ fun a ha ↦ hx (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)
  have hφe : ∀ i, ∀ x ∈ F, u x * φ i x + T (φ i) x = m i * φ i x := fun i x hx ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    have h1 := congrFun (congrFun hHY a) i
    rw [mul_diagonal, hH, Matrix.add_mul, Matrix.add_apply, diagonal_mul] at h1
    rw [hφdef]
    simp only
    rw [finiteL2_apply, apply_finiteL2, mul_comm (m i : ℂ), ← h1]
    rfl
  have hPY : ∀ i, P *ᵥ (fun a ↦ Y a i) = fun a ↦ Y a i := fun i ↦ by
    have h1 : P * Y = Y := by rw [← hYP, Matrix.mul_assoc, hY, Matrix.mul_one]
    funext a
    exact congrFun (congrFun h1 a) i
  have hφψ : ∀ i, HasSum (fun k ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2) 1 := fun i ↦ by
    have h1 := hPφ _ (hPY i)
    have h2 := hφ.1 i
    rw [hφdef] at h2
    simp only at h2
    rwa [h2, one_pow] at h1
  have hcomp : ∀ k, ∀ x ∈ F, ψ k x = ∑ i, ⟪φ i, ψ k⟫_ℂ * φ i x := fun k x hx ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    have h1 := congrFun (hPψ k) a
    rw [← h1, ← hYP, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφdef]
    simp only
    rw [finiteL2_apply, inner_finiteL2_left, mul_comm]
    rfl
  have htail : ∑' k, p k * (1 - ∑ x ∈ F, ‖ψ k x‖ ^ 2) ≤ t := by
    simpa only [hF, Finset.sum_map] using ht
  -- there is an eigenvector
  have hne : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    have h1 : ∀ k, ∑ x ∈ F, ‖ψ k x‖ ^ 2 = 0 := fun k ↦ Finset.sum_eq_zero fun x hx ↦ by
      rw [hcomp k x hx, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      norm_num
    simp only [h1, sub_zero, mul_one, h.hasSum.tsum_eq] at htail
    linarith
  have hpos : 0 < ∑ i, e i := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨by rw [htr1, Complex.ofReal_re]; exact hpos, fun O x hx ↦ ?_⟩
  have key := h.norm_expectation_sub_le_of_cutoff hu hT hβ hφ hφF hφe hφψ hcomp ht0 htail O hx
  convert key using 3
  rw [Matrix.smul_mul, trace_smul, htr, htr1, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ⟪φ i, O (φ i)⟫_ℂ =
      star (fun a ↦ Y a i) ⬝ᵥ compressMatrix j O *ᵥ fun a ↦ Y a i := by
    rw [hφdef]
    simp only
    rw [inner_finiteL2_left]
    congr 1
    funext a
    exact apply_finiteL2 j O _ a
  rw [h1]
  simp only [he]
  push_cast
  ring

end IsThermalFamily

end LGT

end
