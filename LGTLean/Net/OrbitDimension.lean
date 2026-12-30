/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntervalPacket

/-!
# Dimension needed to approximate a time orbit

A single linear subspace must approximate the states at every time
from zero through the given horizon. The coefficients in that subspace
can be chosen independently at different times. Orthogonal samples of
a packet give a lower bound even with this freedom.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : UnitaryFlow K} {x : K} {a w : ℝ}

/-- A fixed linear space suffices at Hilbert norm error at most `ε`, uniformly
on the initial time interval of length `T`. -/
def ApproximatesOrbit (U : UnitaryFlow K) (x : K) (T ε : ℝ) (S : Submodule ℂ K) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖U t x - z‖ ≤ ε

/-- Bessel's inequality summed over an orthonormal basis of the approximating space. -/
theorem dimension_of_bessel_samples {ι : Type*} {y : ι → K}
    (s : Finset ι) {A B : ℝ} (hd : ∀ i ∈ s, ‖y i‖ ^ 2 = A)
    (hb : ∀ z : K, ∑ i ∈ s, ‖⟪y i, z⟫_ℂ‖ ^ 2 ≤ B * ‖z‖ ^ 2)
    (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    {ε : ℝ} (h : ∀ i ∈ s, ∃ z ∈ S, ‖y i - z‖ ≤ ε) :
    (s.card : ℝ) * (A - ε ^ 2) ≤ B * Module.finrank ℂ S := by
  let b := stdOrthonormalBasis ℂ S
  calc
    _ = ∑ _i ∈ s, (A - ε ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ‖S.orthogonalProjectionOnto (y i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨z, hz, he⟩ := h i hi
      have h₀ : ‖Sᗮ.starProjection (y i)‖ ≤ ε := by
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_minimal]
        exact (ciInf_le (show BddBelow (Set.range fun u : S ↦ ‖y i - (u : K)‖) from
          ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩) (⟨z, hz⟩ : S)).trans he
      have h₁ := Submodule.norm_sq_eq_add_norm_sq_starProjection (y i) S
      rw [hd i hi, Submodule.starProjection_apply, S.norm_coe] at h₁
      linarith [pow_le_pow_left₀ (norm_nonneg _) h₀ 2]
    _ = ∑ i ∈ s, ∑ j, ‖⟪y i, (b j : K)⟫_ℂ‖ ^ 2 := by
      simp_rw [← b.sum_sq_norm_inner_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ ≤ ∑ _j : Fin (Module.finrank ℂ S), B := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa [S.norm_coe] using hb (b j : K)
    _ = _ := by simp [mul_comm]

/-- Each orthonormal sample contributes at least the fraction `1 - ε ^ 2`. -/
theorem dimension_of_orthonormal_samples {ι : Type*} {y : ι → K}
    (hy : Orthonormal ℂ y) (s : Finset ι) (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    {ε : ℝ} (h : ∀ i ∈ s, ∃ z ∈ S, ‖y i - z‖ ≤ ε) :
    (s.card : ℝ) * (1 - ε ^ 2) ≤ Module.finrank ℂ S := by
  simpa using dimension_of_bessel_samples (y := y) s (A := 1) (B := 1)
    (fun i _ ↦ by rw [hy.1, one_pow])
    (fun z ↦ by simpa using hy.sum_inner_products_le (s := s) z) S h

/-- A packet uniform on a width `w` needs at least the indicated fraction
of the number of grid times in the observation interval. -/
theorem IsIntervalPacket.dimension_lower (hx : U.IsIntervalPacket x a w)
    {T ε : ℝ} (hT : 0 ≤ T) (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    (h : U.ApproximatesOrbit x T ε S) :
    ((⌊T / (2 * π / w)⌋₊ : ℝ) + 1) * (1 - ε ^ 2) ≤ Module.finrank ℂ S := by
  have hw := hx.width_pos
  have hp : 0 < 2 * π / w := by positivity
  have ho := hx.orthonormal.comp (fun i : ℕ ↦ (i : ℤ)) Int.ofNat_injective
  let n := ⌊T / (2 * π / w)⌋₊
  have h₀ (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ∃ z ∈ S, ‖U (i * (2 * π / w)) x - z‖ ≤ ε := by
    refine h _ ⟨by positivity, (le_div_iff₀ hp).mp ?_⟩
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (Nat.floor_le (div_nonneg hT hp.le))
  simpa [n] using dimension_of_orthonormal_samples ho (Finset.range (n + 1)) S
    (ε := ε) (by simpa using h₀)

end ManyBody.UnitaryFlow
