/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.SpectralFlow.Correctability
import QICLean.Analysis.Isometry.PolarUnitaryCorrection
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Rounding a local contraction to a local unitary

Apply QICLean's polar correction on the support alone. The error is bounded by the
global defect from unitarity, with no dependence on dimension or on the smallest
singular value. A unitary with small one-site commutators is thus close to a unitary
on the remaining sites.

This belongs with supported operators in QICLean once its interface settles.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

private theorem polar_correction {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ∃ U ∈ unitary (Matrix n n ℂ), ‖A - U‖ ≤ ‖1 - Aᴴ * A‖ := by
  obtain ⟨U, -, hU, -⟩ := Matrix.exists_unitary_polar_correction A
  refine ⟨U, U.prop, ?_⟩
  rw [norm_sub_rev]
  let L := toEuclideanCLM (n := n) (𝕜 := ℂ)
  exact (L ((U : Matrix n n ℂ) - A)).opNorm_le_bound (norm_nonneg _)
    fun x ↦ (hU x).trans (Matrix.norm_toEuclideanLin_apply_le _ x)

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {A U : Matrix (Config X) (Config X) ℂ} {K : Finset V}

/-- Round inside the local algebra. -/
theorem exists_local_unitary_of_defect (hA : A ∈ supportedOperators X K) :
    ∃ W ∈ supportedOperators X K, W ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
      ‖A - W‖ ≤ ‖1 - star A * A‖ := by
  obtain ⟨B, rfl⟩ := mem_supportedOperators_iff_exists_eq_place.1 hA
  obtain ⟨W, hw, hW⟩ := polar_correction B
  refine ⟨place K W, place_mem_supportedOperators _, place_mem_unitaryGroup hw, ?_⟩
  rw [← place_sub, norm_place, star_eq_conjTranspose, ← place_conjTranspose, ← place_mul]
  simpa only [place_sub, place_one, norm_place] using hW.trans_eq (norm_place (1 - Bᴴ * B)).symm

private theorem defect_le {n : Type*} [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (hA : ‖A‖ ≤ 1) :
    ‖1 - star A * A‖ ≤ 2 * ‖U - A‖ := by
  have he : 1 - star A * A = star U * (U - A) + star (U - A) * A := by
    rw [star_sub, Matrix.mul_sub, Matrix.sub_mul, Unitary.star_mul_self_of_mem hU]
    abel
  rw [he, two_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact (CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)).le
  · refine (norm_mul_le ..).trans ?_
    rw [norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) hA

/-- **Unitary localization by commutators.** Twirl the exterior sites and then correct
the polar part. This costs at most three times the sum of the one-site errors. -/
theorem exists_local_unitary (hU : U ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (K : Finset V) (ε : V → ℝ)
    (h : ∀ y ∉ K, ∀ B ∈ supportedOperators X {y},
      B ∈ unitary (Matrix (Config X) (Config X) ℂ) → ‖U * B - B * U‖ ≤ ε y) :
    ∃ W ∈ supportedOperators X K, W ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
      ‖U - W‖ ≤ 3 * ∑ y ∈ Kᶜ, ε y := by
  let A := regionExpectation K U
  have h1 : ‖U - A‖ ≤ ∑ y ∈ Kᶜ, ε y := norm_sub_regionExpectation_le K U ε h
  have h2 : ‖A‖ ≤ 1 := (norm_regionExpectation_le U).trans (CStarRing.norm_le_one_of_mem_unitary hU)
  obtain ⟨W, hw, hW, he⟩ := exists_local_unitary_of_defect
    (regionExpectation_mem_supportedOperators K U)
  have h3 : ‖A - W‖ ≤ 2 * ‖U - A‖ := he.trans (defect_le hU h2)
  exact ⟨W, hw, hW, by linarith [norm_sub_le_norm_sub_add_norm_sub U A W]⟩

end ManyBody.SpectralFlow

end
