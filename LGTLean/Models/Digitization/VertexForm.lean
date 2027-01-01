/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.Levels

/-!
# Quadratic forms of vertex values define no operator on `L²` of the group

arXiv:2304.02322v2 replaces the Laplace–Beltrami operator of `SU(2)` by a matrix `S` on the
vertices of a triangulation. Its Appendix `app:gapconvergence` argues for the convergence of the
spectrum with an operator `Δ_P : W²₂(SU(2)) → L²(SU(2))`, "the operator associated with the
symmetric form `τ(x, y) = ⟨∇_P x, ∇_P y⟩`", where `∇_P` is computed from the values at the
vertices. So `τ(f, g) = ∑ S p q f(p) g(q)` over the vertices.

There is no such operator, unless `S = 0` (`LGT.Digitization.stiffness_eq_zero`), even if one only
asks for `⟨Δ_P f, g⟩ = τ(f, g)` for smooth `f` and `g` and for integrable `Δ_P f`. The reason is
that a combination of point evaluations is no integrable function
(`LGT.Digitization.coeff_eq_zero_of_integral_eq`). This concerns the argument of the Appendix, not
the finite matrix `S` itself, whose low eigenvalues the source compares numerically with those of
the Laplacian.

The statements are proved for `SU(N)`, `N ≥ 2`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace LGT.Digitization

/-- **A combination of point evaluations is no integrable function.** Let `X` be embedded in a
finite-dimensional space, with a measure for which points have measure zero. If the integral of
`h` against every smooth function is a combination of its values at finitely many points, all
coefficients vanish. -/
theorem coeff_eq_zero_of_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [NullSingletonClass μ] {j : X → E} (hj : Continuous j)
    (hinj : Function.Injective j) (P : Finset X) (c : X → ℝ) {h : X → ℝ} (hh : Integrable h μ)
    (hrep : ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ∫ x, h x * g (j x) ∂μ = ∑ q ∈ P, c q * g (j q))
    {p : X} (hp : p ∈ P) : c p = 0 := by
  classical
  -- bump functions that shrink to `p`
  let b : ℕ → ContDiffBump (j p) := fun k ↦
    { rIn := 1 / (k + 1), rOut := 2 / (k + 1), rIn_pos := by positivity
      rIn_lt_rOut := by gcongr; norm_num }
  have hr : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hzero : ∀ x, x ≠ p → ∀ᶠ k in atTop, b k (j x) = 0 := fun x hx ↦ by
    have hd : 0 < dist (j x) (j p) := dist_pos.2 fun h ↦ hx (hinj h)
    filter_upwards [hr.eventually (gt_mem_nhds hd)] with k hk
    exact (b k).zero_of_le_dist hk.le
  have hone : ∀ k, b k (j p) = 1 := fun k ↦
    (b k).one_of_mem_closedBall (Metric.mem_closedBall_self (b k).rIn_pos.le)
  -- the integrals tend to zero
  have hlim : Tendsto (fun k ↦ ∫ x, h x * b k (j x) ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖) (fun k ↦ ?_) hh.norm
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · exact hh.aestronglyMeasurable.mul ((b k).continuous.comp hj).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs (b k (j x)), abs_of_nonneg (b k).nonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) (b k).le_one
    · have hne : ∀ᵐ x ∂μ, x ≠ p := by
        rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hzero x hx] with k hk
      rw [hk, mul_zero]
  -- the values at the points tend to `c p`
  have hval : ∀ᶠ k in atTop, ∑ q ∈ P, c q * b k (j q) = c p := by
    have h1 : ∀ᶠ k in atTop, ∀ q ∈ P, q ≠ p → b k (j q) = 0 := by
      refine (P.eventually_all).2 fun q _ ↦ ?_
      by_cases hq : q = p
      · exact Eventually.of_forall fun k h ↦ absurd hq h
      · filter_upwards [hzero q hq] with k hk _ using hk
    filter_upwards [h1] with k hk
    rw [Finset.sum_eq_single p (fun q hq hne ↦ by rw [hk q hq hne, mul_zero])
      (fun h ↦ absurd hp h), hone, mul_one]
  have h2 : Tendsto (fun k ↦ ∫ x, h x * b k (j x) ∂μ) atTop (𝓝 (c p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hval] with k hk
    rw [hrep _ (b k).contDiff, hk]
  rw [integral_zero] at hlim
  exact tendsto_nhds_unique h2 hlim

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The Haar measure of `SU(N)`, `N ≥ 2`, gives every point measure zero. -/
theorem nullSingletonClass_haar [Nontrivial n] : NullSingletonClass ν := by
  obtain ⟨i₀, i₁, h⟩ := exists_pair_ne n
  have hinf : (univ : Set (specialUnitaryGroup n ℂ)).Infinite := by
    refine Set.Infinite.of_image (s := univ) (fun g : specialUnitaryGroup n ℂ ↦
      ((g : Matrix n n ℂ) i₀ i₀).re)
      ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun y hy ↦ ?_)
    obtain ⟨g, hg, -⟩ := Orbifold.exists_re_entry_eq h hy
    exact ⟨g, mem_univ g, hg⟩
  have hsing : ∀ g : specialUnitaryGroup n ℂ, ν {g} = ν {1} := fun g ↦ by
    have h1 := measure_preimage_mul ν g⁻¹ {1}
    have h2 : (fun u ↦ g⁻¹ * u) ⁻¹' {1} = {g} := by
      ext u
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, inv_mul_eq_one, eq_comm]
    rwa [h2] at h1
  refine ⟨fun g ↦ ?_⟩
  by_contra hne
  have h3 := hinf.meas_eq_top (μ := ν) ⟨ν {g}, hne, fun u _ ↦ by rw [hsing u, hsing g]⟩
  rw [measure_univ] at h3
  exact ENNReal.one_ne_top h3

set_option backward.isDefEq.respectTransparency false in
/-- **There is no operator on `L²(SU(N))` associated with a form of vertex values.** Let `P` be a
finite set of vertices and `S` a matrix on `P`. If a map `A` sends smooth functions to integrable
functions with `∫ (A f) g = ∑ S p q f(p) g(q)` for all smooth `f`, `g`, then `S = 0`. Smooth means
the restriction of a smooth function of the matrix. -/
theorem stiffness_eq_zero [Nontrivial n] (P : Finset (specialUnitaryGroup n ℂ))
    (S : specialUnitaryGroup n ℂ → specialUnitaryGroup n ℂ → ℝ)
    (A : (Matrix n n ℂ → ℝ) → specialUnitaryGroup n ℂ → ℝ)
    (hA : ∀ f, ContDiff ℝ (⊤ : ℕ∞) f → Integrable (A f) ν)
    (hrep : ∀ f g : Matrix n n ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ∫ u, A f u * g u ∂ν = ∑ p ∈ P, ∑ q ∈ P, S p q * f p * g q)
    {p q : specialUnitaryGroup n ℂ} (hp : p ∈ P) (hq : q ∈ P) : S p q = 0 := by
  classical
  have hno := nullSingletonClass_haar ν
  -- a smooth function that is one at `p` and zero at the other vertices
  obtain ⟨f, hf, hfp, hfo⟩ : ∃ f : Matrix n n ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ f p = 1 ∧
      ∀ u ∈ P, u ≠ p → f u = 0 := by
    let F : Finset (Matrix n n ℂ) := (P.erase p).image Subtype.val
    have hpF : (p : Matrix n n ℂ) ∉ F := fun h ↦ by
      obtain ⟨u, hu, hup⟩ := Finset.mem_image.1 h
      exact (Finset.mem_erase.1 hu).1 (Subtype.ext hup)
    have hnhds : ((F : Set (Matrix n n ℂ))ᶜ) ∈ 𝓝 (p : Matrix n n ℂ) :=
      F.finite_toSet.isClosed.isOpen_compl.mem_nhds hpF
    obtain ⟨f, hs, -, hc, -, h1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hnhds
    refine ⟨f, hc, h1, fun u hu hne ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hs h ?_⟩
    exact Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨hne, hu⟩, rfl⟩
  refine coeff_eq_zero_of_integral_eq (μ := ν) (j := Subtype.val) continuous_subtypeVal
    Subtype.val_injective P (S p) (hA f hf) (fun g hg ↦ ?_) hq
  rw [hrep f g hf hg, Finset.sum_eq_single p]
  · exact Finset.sum_congr rfl fun q _ ↦ by rw [hfp, mul_one]
  · intro u hu hne
    exact Finset.sum_eq_zero fun q _ ↦ by rw [hfo u hu hne]; ring
  · exact fun h ↦ absurd hp h

end LGT.Digitization
