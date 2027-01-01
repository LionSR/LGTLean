/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The projection onto the invariant vectors as a combination of group elements

Let `Γ` be a representation of a group, with or without a topology, by unitary matrices of a finite
size. The projection onto the vectors that all `Γ g` fix is a finite combination `Σ_i c_i Γ(g_i)`
with `Σ_i c_i = 1` (`LGT.exists_invariant_projection`).

*Proof.* The closed convex hull of the matrices `Γ g` is compact, and its element `P` of the
smallest Hilbert–Schmidt norm is unique. The multiplication with `Γ g` preserves the hull and the
norm, so `Γ g P = P`. Every element of the hull is a limit of combinations `Σ c_i Γ(g_i)`,
`Σ c_i = 1`, and is such a combination itself, since the dimension is finite. This is the argument
of Alaoglu and Birkhoff. It takes the place of the average over the group, for which the matrix
elements would have to be integrated.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace LGT

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The square of the Hilbert–Schmidt norm. -/
private def hsSq (A : Matrix X X ℂ) : ℝ := (Aᴴ * A).trace.re

omit [DecidableEq X] in
private theorem hsSq_eq_sum (A : Matrix X X ℂ) : hsSq A = ∑ i, ∑ j, ‖A j i‖ ^ 2 := by
  simp only [hsSq, trace, diag_apply, Matrix.mul_apply, Complex.re_sum, conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

omit [DecidableEq X] in
private theorem hsSq_midpoint (A B : Matrix X X ℂ) :
    hsSq ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) + hsSq (A - B) / 4 = (hsSq A + hsSq B) / 2 := by
  simp only [hsSq_eq_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

omit [DecidableEq X] in
private theorem eq_zero_of_hsSq {A : Matrix X X ℂ} (h : hsSq A ≤ 0) : A = 0 := by
  rw [hsSq_eq_sum] at h
  ext j i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    sq_nonneg ‖A j i‖).1 (le_antisymm h (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sq_nonneg ‖A j i‖)) i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖A j i‖).1 h1 j
    (Finset.mem_univ j)
  simpa using h2

private theorem hsSq_mul {U A : Matrix X X ℂ} (hU : Uᴴ * U = 1) : hsSq (U * A) = hsSq A := by
  rw [hsSq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU, Matrix.one_mul, hsSq]

/-- **The projection onto the invariant vectors is a combination of group elements.** -/
theorem exists_invariant_projection {G : Type*} [Group G] (Γ : G →* Matrix X X ℂ)
    (hΓ : ∀ g, (Γ g)ᴴ = Γ g⁻¹) :
    ∃ c : G →₀ ℂ, (c.sum fun _ z ↦ z) = 1 ∧ ∀ P, P = (c.sum fun g z ↦ z • Γ g) →
      Pᴴ = P ∧ P * P = P ∧ ∀ g, Γ g * P = P := by
  classical
  have hunit : ∀ g, (Γ g)ᴴ * Γ g = 1 := fun g ↦ by rw [hΓ, ← map_mul, inv_mul_cancel, map_one]
  set K := closure (convexHull ℝ (Set.range Γ)) with hK
  have hKc : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hbd : Bornology.IsBounded (Set.range Γ) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact entrywise_sup_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 (hunit g))
  have hcomp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_convexHull.2 hbd).closure
  have hne : K.Nonempty := ⟨Γ 1, subset_closure (subset_convexHull ℝ _ ⟨1, rfl⟩)⟩
  have hcont : Continuous (hsSq (X := X)) := by
    unfold hsSq
    fun_prop
  obtain ⟨P, hP, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  -- the minimum is unique
  have huniq : ∀ A ∈ K, hsSq A = hsSq P → A = P := fun A hA h ↦ by
    have h1 := hmin (hKc hA hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
    have h2 := hsSq_midpoint A P
    simp only [Set.mem_ofPred_eq] at h1
    exact sub_eq_zero.1 (eq_zero_of_hsSq (by linarith))
  -- the hull is invariant
  have hinv : ∀ g, ∀ A ∈ K, Γ g * A ∈ K := fun g ↦ by
    have h1 : Set.MapsTo (fun A ↦ Γ g * A) (convexHull ℝ (Set.range Γ))
        (convexHull ℝ (Set.range Γ)) := fun A hA ↦ by
      have h2 := (LinearMap.mulLeft ℝ (Γ g)).image_convexHull (Set.range Γ)
      have h3 : Γ g * A ∈ convexHull ℝ (LinearMap.mulLeft ℝ (Γ g) '' Set.range Γ) := by
        rw [← h2]; exact ⟨A, hA, rfl⟩
      refine convexHull_mono ?_ h3
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨g * h, map_mul Γ g h⟩
    exact fun A hA ↦ h1.closure (continuous_const.matrix_mul continuous_id) hA
  have hfix : ∀ g, Γ g * P = P := fun g ↦ huniq _ (hinv g P hP) (hsSq_mul (hunit g))
  -- finite combinations
  have hspan : (P, (1 : ℂ)) ∈ Submodule.span ℂ (Set.range fun g ↦ (Γ g, (1 : ℂ))) := by
    set S := Submodule.span ℂ (Set.range fun g ↦ (Γ g, (1 : ℂ))) with hS
    have h1 : IsClosed (S : Set (Matrix X X ℂ × ℂ)) := S.isClosed_of_finiteDimensional
    have h2 : convexHull ℝ (Set.range Γ) ⊆ (fun A ↦ (A, (1 : ℂ))) ⁻¹' S := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨g, rfl⟩
      · intro A hA B hB s t _ _ hst
        have h3 := S.add_mem (S.smul_mem (s : ℂ) hA) (S.smul_mem (t : ℂ) hB)
        have h4 : ((s : ℂ) • (A, (1 : ℂ)) + (t : ℂ) • (B, (1 : ℂ))) = (s • A + t • B, (1 : ℂ)) := by
          refine Prod.ext ?_ ?_
          · ext i j
            simp
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
            exact_mod_cast hst
        rw [h4] at h3
        exact h3
    exact closure_minimal h2 (h1.preimage (by fun_prop)) hP
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  have hc1 : (c.sum fun g z ↦ z • Γ g) = P := by
    have h1 := congrArg Prod.fst hc
    rwa [Finsupp.sum, Prod.fst_sum] at h1
  have hc2 : (c.sum fun _ z ↦ z) = 1 := by
    have h1 := congrArg Prod.snd hc
    rw [Finsupp.sum, Prod.snd_sum] at h1
    simpa [Finsupp.sum] using h1
  refine ⟨c, hc2, fun P' hP' ↦ ?_⟩
  rw [hP', hc1]
  -- the adjoint is fixed from the left as well
  have hadj : ∀ A, (∀ g, Γ g * A = A) → P * A = A := fun A hA ↦ by
    rw [← hc1, Finsupp.sum, Matrix.sum_mul]
    simp only [Matrix.smul_mul, hA, ← Finset.sum_smul]
    rw [show ∑ i ∈ c.support, c i = 1 from hc2, one_smul]
  have hadj' : Pᴴ * P = P := by
    have h1 : Pᴴ = ∑ g ∈ c.support, star (c g) • Γ g⁻¹ := by
      rw [← hc1, Finsupp.sum, conjTranspose_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [conjTranspose_smul, hΓ]
    rw [h1, Matrix.sum_mul]
    simp only [Matrix.smul_mul, hfix, ← Finset.sum_smul]
    rw [← star_sum, show ∑ i ∈ c.support, c i = 1 from hc2, star_one, one_smul]
  have hherm : Pᴴ = P := by
    have h1 := congrArg conjTranspose hadj'
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, hadj', eq_comm] at h1
  exact ⟨hherm, hadj P hfix, hfix⟩

end LGT

end
