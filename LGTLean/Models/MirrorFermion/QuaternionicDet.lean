/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Determinants of quaternionic matrices

A linear operator `A` on a complex space that commutes with an antilinear map `Θ`, `Θ² = -1`, has a
nonnegative determinant (`LGT.MirrorFermion.exists_det_eq_ofReal`): an eigenvector `v` with
eigenvalue `μ` and `Θ v`, with eigenvalue `conj μ`, span an invariant plane on which the determinant
is `|μ|²`, and one passes to the quotient. In matrix form, for square matrices `U` and `V`,

  `det [[U, V], [-conj V, conj U]] ≥ 0` (`LGT.MirrorFermion.exists_det_fromBlocks_eq_ofReal`).

These statements mention no gauge theory and belong in QICLean.
-/

open Module Matrix

noncomputable section

namespace LGT

namespace MirrorFermion

section Operator

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `v` and `Θ v` are linearly independent. -/
theorem linearIndependent_pair {Θ : E →ₛₗ[starRingEnd ℂ] E} (hΘ : ∀ x, Θ (Θ x) = -x) {v : E}
    (hv : v ≠ 0) : LinearIndependent ℂ ![v, Θ v] := by
  refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
  have h2 : starRingEnd ℂ a • Θ v - starRingEnd ℂ b • v = 0 := by
    have := congrArg Θ hab
    rw [map_add, map_smulₛₗ, map_smulₛₗ, hΘ, map_zero, smul_neg, ← sub_eq_add_neg] at this
    exact this
  have h3 : (a * starRingEnd ℂ a + b * starRingEnd ℂ b) • v = 0 := by
    linear_combination (norm := module) starRingEnd ℂ a • hab - b • h2
  have h4 := (smul_eq_zero.1 h3).resolve_right hv
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h4
  have h5 := Complex.normSq_nonneg a
  have h6 := Complex.normSq_nonneg b
  exact ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith)⟩

/-- **An operator that commutes with an antilinear map of square `-1` has a nonnegative
determinant.** -/
theorem exists_det_eq_ofReal (n : ℕ) : ∀ {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E], finrank ℂ E ≤ n → ∀ {Θ : E →ₛₗ[starRingEnd ℂ] E},
    (∀ x, Θ (Θ x) = -x) → ∀ {A : E →ₗ[ℂ] E}, (∀ x, A (Θ x) = Θ (A x)) →
    ∃ r : ℝ, 0 ≤ r ∧ LinearMap.det A = r := by
  induction n with
  | zero =>
    intro E _ _ _ hE Θ _ A _
    exact ⟨1, zero_le_one, by
      rw [LinearMap.det_eq_one_of_finrank_eq_zero (by omega), Complex.ofReal_one]⟩
  | succ n ih =>
    intro E _ _ _ hE Θ hΘ A hA
    rcases subsingleton_or_nontrivial E with hs | hnt
    · exact ⟨1, zero_le_one, by
        rw [LinearMap.det_eq_one_of_subsingleton, Complex.ofReal_one]⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (K := ℂ) A
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hAv : A v = c • v := hv.apply_eq_smul
    have hAΘ : A (Θ v) = starRingEnd ℂ c • Θ v := by rw [hA, hAv, map_smulₛₗ]
    have hli := linearIndependent_pair hΘ hv.2
    let W : Submodule ℂ E := Submodule.span ℂ (Set.range ![v, Θ v])
    have hv0 : v ∈ W := Submodule.subset_span ⟨0, rfl⟩
    have hv1 : Θ v ∈ W := Submodule.subset_span ⟨1, rfl⟩
    have hW : W ≤ W.comap A := Submodule.span_le.2 <| by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change A v ∈ W
        rw [hAv]
        exact W.smul_mem _ hv0
      · change A (Θ v) ∈ W
        rw [hAΘ]
        exact W.smul_mem _ hv1
    have hWΘ : W ≤ W.comap Θ := Submodule.span_le.2 <| by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hv1
      · change Θ (Θ v) ∈ W
        rw [hΘ]
        exact W.neg_mem hv0
    let b : Basis (Fin 2) ℂ W := Basis.span hli
    have hb0 : b 0 = ⟨v, hv0⟩ := Basis.span_apply hli 0
    have hb1 : b 1 = ⟨Θ v, hv1⟩ := Basis.span_apply hli 1
    have hdetW : LinearMap.det (A.restrict hW) = (Complex.normSq c : ℂ) := by
      have h : LinearMap.toMatrix b b (A.restrict hW) =
          Matrix.diagonal ![c, starRingEnd ℂ c] := by
        have h0 : A.restrict hW (b 0) = c • b 0 := by
          rw [hb0]
          exact Subtype.ext hAv
        have h1 : A.restrict hW (b 1) = starRingEnd ℂ c • b 1 := by
          rw [hb1]
          exact Subtype.ext hAΘ
        ext i j
        rw [LinearMap.toMatrix_apply]
        fin_cases i <;> fin_cases j <;> simp [h0, h1]
      rw [← LinearMap.det_toMatrix b, h, det_diagonal, Fin.prod_univ_two]
      exact Complex.mul_conj c
    have hfr : finrank ℂ (E ⧸ W) ≤ n := by
      have h1 := Submodule.finrank_quotient_add_finrank W
      have h2 : finrank ℂ W = 2 := by rw [finrank_eq_card_basis b, Fintype.card_fin]
      omega
    obtain ⟨r, hr, hr'⟩ := ih hfr (Θ := W.mapQ W Θ hWΘ) (A := W.mapQ W A hW)
      (fun x ↦ by
        obtain ⟨x, rfl⟩ := W.mkQ_surjective x
        simp [hΘ])
      (fun x ↦ by
        obtain ⟨x, rfl⟩ := W.mkQ_surjective x
        simp [hA])
    refine ⟨Complex.normSq c * r, mul_nonneg (Complex.normSq_nonneg c) hr, ?_⟩
    rw [LinearMap.det_eq_det_mul_det W A hW, hdetW, hr', Complex.ofReal_mul]

end Operator

/-- **The determinant of a quaternionic matrix is nonnegative.** -/
theorem exists_det_fromBlocks_eq_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) : ∃ r : ℝ, 0 ≤ r ∧
      (fromBlocks U V (-V.map (starRingEnd ℂ)) (U.map (starRingEnd ℂ))).det = r := by
  let Θ : (n ⊕ n → ℂ) →ₛₗ[starRingEnd ℂ] (n ⊕ n → ℂ) :=
    { toFun := fun x ↦ Sum.elim (fun i ↦ -starRingEnd ℂ (x (.inr i)))
        fun i ↦ starRingEnd ℂ (x (.inl i))
      map_add' := fun x y ↦ by
        ext i
        rcases i with i | i <;> simp [add_comm]
      map_smul' := fun c x ↦ by
        ext i
        rcases i with i | i <;> simp }
  have h := exists_det_eq_ofReal _ le_rfl (Θ := Θ)
    (A := (fromBlocks U V (-V.map (starRingEnd ℂ)) (U.map (starRingEnd ℂ))).mulVecLin)
    (fun x ↦ by
      ext i
      rcases i with i | i <;> simp [Θ])
    (fun x ↦ by
      ext i
      rcases i with i | i <;>
        simp [Θ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_sum,
          Finset.sum_neg_distrib, add_comm])
  rwa [Matrix.det_mulVecLin] at h

end MirrorFermion

end LGT

end
