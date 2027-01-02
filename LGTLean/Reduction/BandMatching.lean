/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EigenvalueMatching
import LGTLean.Reduction.SilentBand

/-!
# Comparing the energies of an isolated band with the eigenvalues of a finite matrix

Let `H = d + T` act on an orthonormal family `Φ` of `ℓ²(X)` by a Hermitian matrix `t`. If `B` is a
Hermitian matrix with `∑_j ‖(t - e - B) i j‖ ≤ η` for every `i`, then the span of `Φ` has an
orthonormal basis of eigenvectors of `H` with the eigenvalues `τ i` such that

    |τ i - e - λ i| ≤ η,

where `λ i` is any enumeration of the eigenvalues of `B` with multiplicity. In particular this holds
for the band of an operator with `LGT.PatternGap.IsIsolatedBand`
(`LGTLean/Reduction/SilentBand.lean`).

## Main results

* `LGT.YangMills.exists_eigenstates`, `LGT.YangMills.exists_matching_eigenstates`.
* `LGT.PatternGap.IsIsolatedBand.exists_matching_states`.
-/

open Matrix ManyBody LGT.FluxTail LGT.PatternGap
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

section States

variable {X I : Type*} [Fintype I]

/-- An orthonormal basis of eigenvectors of the matrix of an operator gives orthonormal eigenvectors
of the operator, with the same span. -/
theorem exists_eigenstates {d : X → ℝ} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Φ : I → ℓ²(X, ℂ)}
    (hΦ : Orthonormal ℂ Φ) {t : Matrix I I ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x)
    (v : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) {τ : I → ℝ}
    (hv : ∀ i, t *ᵥ (v i).ofLp = (τ i : ℂ) • (v i).ofLp) :
    ∃ Ψ : I → ℓ²(X, ℂ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range Φ) ∧
      ∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = τ i * Ψ i x := by
  classical
  let Ψ : I → ℓ²(X, ℂ) := fun i ↦ ∑ j, v i j • Φ j
  have h1 : Orthonormal ℂ Ψ := orthonormal_iff_ite.2 fun i i' ↦ by
    rw [← orthonormal_iff_ite.1 v.orthonormal i i', PiLp.inner_apply]
    change ⟪∑ j, v i j • Φ j, ∑ j, v i' j • Φ j⟫_ℂ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, hΦ.inner_right_fintype, RCLike.inner_apply, mul_comm]
  refine ⟨Ψ, h1, ?_, fun i x ↦ ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Φ)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [finrank_span_eq_card h1.linearIndependent, finrank_span_eq_card hΦ.linearIndependent]
  · have h2 : Ψ i x = ∑ j, v i j * Φ j x := by
      simp only [Ψ, lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h3 : B (Ψ i) x = ∑ j, v i j * B (Φ j) x := by
      simp only [Ψ, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h4 : ∀ k, ∑ j, t k j * v i j = τ i * v i k := fun k ↦ congrFun (hv i) k
    calc _ = ∑ j, v i j * (d x * Φ j x + B (Φ j) x) := by
          rw [h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k, (∑ j, t k j * v i j) * Φ k x := by
          simp only [hHΦ, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [h2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [h4, mul_assoc]

end States

section Match

variable {X I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)}
    {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)}
    {E : Fin (m + 1) → ℝ} {Φ : I → ℓ²(X, ℂ)} {t : Matrix I I ℂ} {γ : ℝ}

/-- Let `d + T` act on the orthonormal family `Φ` by the Hermitian matrix `t`, and let `B` be a
Hermitian matrix with the eigenvalues `lam i`, listed with multiplicity in any order. If the sums of
the absolute values of the entries in the rows of `t - e - B` are at most `η`, the span of `Φ` has
an orthonormal basis of eigenvectors of `d + T` whose eigenvalues `τ i` satisfy
`|τ i - e - lam i| ≤ η`. -/
theorem exists_matching_eigenstates
    (hΦ : Orthonormal ℂ Φ)
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : t.IsHermitian) {e η : ℝ} {B : Matrix I I ℂ} (hB : B.IsHermitian)
    {lam : I → ℝ} (hχ : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i : ℂ)))
    (hη : 0 ≤ η) (hr : ∀ i, ∑ j, ‖(t - (e : ℂ) • 1 - B) i j‖ ≤ η) :
    ∃ (Ψ' : I → ℓ²(X, ℂ)) (τ : I → ℝ), Orthonormal ℂ Ψ' ∧
      Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, (d x : ℂ) * Ψ' i x + T (Ψ' i) x = τ i * Ψ' i x) ∧
      ∀ i, |τ i - e - lam i| ≤ η := by
  let A := t - (e : ℂ) • (1 : Matrix I I ℂ)
  have hA : A.IsHermitian := ht.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have h2 : ∀ j, ∑ i, ‖(A - B) i j‖ ≤ η := fun j ↦ by
    refine (le_of_eq ?_).trans (hr j)
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← (hA.sub hB).apply j i, norm_star]
  obtain ⟨v, τ, hv, hτ, -⟩ := exists_eigenbasis_near hA hB hχ
    (norm_toLp_mulVec_le hη hr h2)
  have he : ∀ i, t *ᵥ (v i).ofLp = ((τ i + e : ℝ) : ℂ) • (v i).ofLp := fun i ↦ by
    have h3 := hv i
    dsimp only [A] at h3
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at h3
    rw [h3, Complex.ofReal_add, add_smul]
  obtain ⟨φ, hφ, hspan, hE⟩ := exists_eigenstates hΦ hHΦ v
    (τ := fun i ↦ τ i + e) he
  exact ⟨φ, fun i ↦ τ i + e, hφ, hspan, hE, fun i ↦ by rw [add_sub_cancel_right]; exact hτ i⟩

/-- If `t` is the matrix of an isolated band and the row sums of `|t - e - B|` are at most `η`, with
`B` Hermitian, the band has an orthonormal eigenbasis whose eigenvalues differ from `e` plus the
eigenvalues of `B`, counted with multiplicity, by at most `η`. -/
theorem _root_.LGT.PatternGap.IsIsolatedBand.exists_matching_states
    (h : PatternGap.IsIsolatedBand F d T Ψ E Φ t γ) {e η : ℝ} {B : Matrix I I ℂ}
    (hB : B.IsHermitian) (hη : 0 ≤ η)
    (hr : ∀ i, ∑ j, ‖t i j - (if i = j then (e : ℂ) else 0) - B i j‖ ≤ η) :
    ∃ (Ψ' : I → ℓ²(X, ℂ)) (τ : I → ℝ), Orthonormal ℂ Ψ' ∧
      Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, (d x : ℂ) * Ψ' i x + T (Ψ' i) x = τ i * Ψ' i x) ∧
      ∀ i, |τ i - e - hB.eigenvalues i| ≤ η := by
  refine exists_matching_eigenstates h.frame_orthonormal h.hopping h.isHermitian hB
    (by simpa using hB.charpoly_eq) hη fun i ↦ ?_
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero] using hr i

end Match

end LGT.YangMills
