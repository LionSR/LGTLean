/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Hamiltonian.PlaneLocalization

/-!
# Gaussian intertwiners in the presence of commuting terms of any strength

Let `H'` and `H` be Hermitian matrices, and let `N'` commute with `H'` and `N` with `H`. The
truncated Gaussian average of `e^{it(H' + N')} W e^{-it(H + N)}` is the average of
`e^{itH'} W_t e^{-itH}` with

`W_t = e^{itN'} W e^{-itN}`.

If the operators `W_t` act on a fixed region, the average is close to an operator on a neighbourhood
of this region and of the sites of `H' - H`, with errors that are those of the evolution under `H'`
(`LGT.ProductTerms.exists_supported_gaussian_integral_dressed`). **The norms of `N'` and `N` do not
enter.** The hypothesis on `W_t` holds if `N'` and `N` are sums of commuting local terms that agree
away from `W` (`LGT.ProductTerms.dressed_mem_supportedOperators`). In
`LGTLean/States/PEPS/InformationReset.lean`, `N` is a sum of projections with a large coefficient,
which raises the energy of the vectors that are not invariant under a symmetry.

*Proof.* That of `ManyBody.exists_supported_gaussian_integral_of_projection_bounds`, for an operator
`W_t` that depends on the time.

The statements mention no gauge theory and belong in QICLean.
-/

open Matrix ManyBody MeasureTheory ProbabilityTheory SpectralFilter
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace ProductTerms

/-- The evolutions under `H' + N'` and `H + N`, with commuting parts `N'` and `N`. -/
theorem hermitianUnitaryPath_add_mul_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H' N' H N : Matrix n n ℂ} (h' : Commute H' N') (h : Commute H N) (W : Matrix n n ℂ) (t : ℝ) :
    hermitianUnitaryPath (H' + N') t * W * hermitianUnitaryPath (H + N) (-t) =
      hermitianUnitaryPath H' t *
        (hermitianUnitaryPath N' t * W * hermitianUnitaryPath N (-t)) *
          hermitianUnitaryPath H (-t) := by
  rw [hermitianUnitaryPath_add_of_commute _ _ h', add_comm H N,
    hermitianUnitaryPath_add_of_commute _ _ h.symm]
  simp only [Matrix.mul_assoc]

/-- **Commuting local terms move an operator by a bounded distance only.** Let `D_i` and `D'_i` be
two families of pairwise commuting terms, with `D'_i = D_i` and the sites of `D_i` disjoint from `Q`
unless `i` belongs to a set `s`. For an operator `W` on `Q`, the operator
`e^{it Σ D'_i} W e^{-it Σ D_i}` acts on `Q` and the sites of the terms in `s`, for every `t` and
whatever the norms of the terms. -/
theorem dressed_mem_supportedOperators {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {Y : ι → Finset V}
    {D D' : ι → Matrix (Config X) (Config X) ℂ} (hD : ∀ i, D i ∈ supportedOperators X (Y i))
    (hD' : ∀ i, D' i ∈ supportedOperators X (Y i)) (hc : ∀ i j, Commute (D i) (D j))
    (hc' : ∀ i j, Commute (D' i) (D' j)) {s : Finset ι} {Q Q' : Finset V}
    (hfar : ∀ i ∉ s, D' i = D i ∧ Disjoint (Y i) Q) (hQ : Q ⊆ Q') (hs : ∀ i ∈ s, Y i ⊆ Q')
    {W : Matrix (Config X) (Config X) ℂ} (hW : W ∈ supportedOperators X Q) (t : ℝ) :
    hermitianUnitaryPath (∑ i, D' i) t * W * hermitianUnitaryPath (∑ i, D i) (-t) ∈
      supportedOperators X Q' := by
  classical
  set F := ∑ i ∈ sᶜ, D i with hF
  have hF' : ∑ i ∈ sᶜ, D' i = F :=
    Finset.sum_congr rfl fun i hi ↦ (hfar i (Finset.mem_compl.1 hi)).1
  have h1 : Commute (∑ i ∈ s, D' i) F := by
    rw [← hF']
    exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ hc' i j
  have h2 : Commute F (∑ i ∈ s, D i) :=
    Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ hc i j
  have h3 : Commute (hermitianUnitaryPath F t) W := by
    have h4 : Commute F W := Commute.sum_left _ _ _ fun i hi ↦
      commute_of_mem_supportedOperators_of_disjoint (hD i) hW (hfar i (Finset.mem_compl.1 hi)).2
    exact ((h4.smul_left Complex.I).smul_left t).exp_left
  have h5 : hermitianUnitaryPath (∑ i, D' i) t * W * hermitianUnitaryPath (∑ i, D i) (-t) =
      hermitianUnitaryPath (∑ i ∈ s, D' i) t * W * hermitianUnitaryPath (∑ i ∈ s, D i) (-t) := by
    rw [← Finset.sum_add_sum_compl s D', ← Finset.sum_compl_add_sum s D, hF', ← hF,
      hermitianUnitaryPath_add_of_commute _ _ h1, hermitianUnitaryPath_add_of_commute _ _ h2,
      Matrix.mul_assoc (hermitianUnitaryPath (∑ i ∈ s, D' i) t), h3.eq]
    have h6 : hermitianUnitaryPath F t * hermitianUnitaryPath F (-t) = 1 := by
      rw [← hermitianUnitaryPath_add, add_neg_cancel, hermitianUnitaryPath_zero]
    calc _ = hermitianUnitaryPath (∑ i ∈ s, D' i) t * W *
          (hermitianUnitaryPath F t * hermitianUnitaryPath F (-t)) *
            hermitianUnitaryPath (∑ i ∈ s, D i) (-t) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h6, Matrix.mul_one]
  rw [h5]
  have hmem {E : ι → Matrix (Config X) (Config X) ℂ} (hE : ∀ i, E i ∈ supportedOperators X (Y i)) :
      ∑ i ∈ s, E i ∈ supportedOperators X Q' :=
    sum_mem fun i hi ↦ supportedOperators_mono (hs i hi) (hE i)
  exact mul_mem (mul_mem (hermitianUnitaryPath_mem_supportedOperators (hmem hD') t)
    (supportedOperators_mono hQ hW)) (hermitianUnitaryPath_mem_supportedOperators (hmem hD) (-t))

/-- **The Gaussian intertwiner with commuting parts of any strength.** Let `N'` commute with `H'`
and `N` with `H`. If the evolutions under `H'` of `W_t = e^{itN'} W e^{-itN}` and of `H' - H` are
close to operators on the regions `Bobs` and `Bgen` for `|t| ≤ T`, the truncated Gaussian average of
`e^{it(H' + N')} W e^{-it(H + N)}` is close to an operator on a region that contains both. -/
theorem exists_supported_gaussian_integral_dressed {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {H' H N' N : Matrix (Config X) (Config X) ℂ} (hH' : H'.IsHermitian) (hH : H.IsHermitian)
    (hN' : N'.IsHermitian) (hN : N.IsHermitian) (hc' : Commute H' N') (hc : Commute H N)
    {Bobs Bgen Bout : Finset V} (hobsSub : Bobs ⊆ Bout) (hgenSub : Bgen ⊆ Bout)
    (W : Matrix (Config X) (Config X) ℂ) (η : ℝ≥0) {T εobs εgen : ℝ} (hT : 0 ≤ T)
    (hεobs : 0 ≤ εobs) (hεgen : 0 ≤ εgen)
    (hobs : ∀ t : ℝ, |t| ≤ T →
      ‖heisenbergEvolution H' t
          (hermitianUnitaryPath N' t * W * hermitianUnitaryPath N (-t)) -
        regionExpectation Bobs (heisenbergEvolution H' t
          (hermitianUnitaryPath N' t * W * hermitianUnitaryPath N (-t)))‖ ≤ ‖W‖ * εobs)
    (hgen : ∀ t : ℝ, |t| ≤ T →
      ‖heisenbergEvolution H' t (H' - H) -
        regionExpectation Bgen (heisenbergEvolution H' t (H' - H))‖ ≤ εgen) :
    ∃ M ∈ supportedOperators X Bout, ‖M‖ ≤ ‖W‖ ∧
      ‖M - GaussianFilter.gaussianIntertwinerTruncated η T (H' + N') (H + N) W‖ ≤
        ‖W‖ * (εobs + T * εgen) := by
  classical
  obtain ⟨U, -, hU, hunit, hsupport, -, hcompare⟩ :=
    exists_supported_projected_relative_evolution Bgen hH' hH
  set Wt : ℝ → Matrix (Config X) (Config X) ℂ := fun t ↦
    hermitianUnitaryPath N' t * W * hermitianUnitaryPath N (-t) with hWt
  have hWn (t : ℝ) : ‖Wt t‖ = ‖W‖ := GaussianFilter.norm_intertwinerIntegrand hN' hN W t
  have hWc : Continuous Wt := GaussianFilter.continuous_intertwinerIntegrand N' N W
  have hrelative (t : ℝ) (ht : |t| ≤ T) :
      ‖hermitianUnitaryPath H' t * hermitianUnitaryPath H (-t) - U t‖ ≤ εgen * |t| :=
    hcompare t _ (fun s hs ↦ hgen s ((show |s| ≤ |t| by
      simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hs).trans ht))
  have hfactor (t : ℝ) : heisenbergEvolution H' t (Wt t) *
      (hermitianUnitaryPath H' t * hermitianUnitaryPath H (-t)) =
        hermitianUnitaryPath (H' + N') t * W * hermitianUnitaryPath (H + N) (-t) := by
    rw [hermitianUnitaryPath_add_mul_mul hc' hc, heisenbergEvolution,
      Matrix.mul_assoc (hermitianUnitaryPath H' t * Wt t),
      ← Matrix.mul_assoc (hermitianUnitaryPath H' (-t)) (hermitianUnitaryPath H' t),
      ← hermitianUnitaryPath_add, neg_add_cancel, hermitianUnitaryPath_zero, Matrix.one_mul]
  have hEv (t : ℝ) : ‖heisenbergEvolution H' t (Wt t)‖ = ‖W‖ :=
    (norm_hermitianUnitaryPath_conj hH' (Wt t) t).trans (hWn t)
  let f := fun t : ℝ ↦ regionExpectation Bobs (heisenbergEvolution H' t (Wt t)) * U t
  have hpoint (t : ℝ) (ht : |t| ≤ T) :
      ‖f t - hermitianUnitaryPath (H' + N') t * W * hermitianUnitaryPath (H + N) (-t)‖ ≤
        ‖W‖ * (εobs + T * εgen) := by
    rw [← hfactor t]
    refine (norm_sub_le_norm_sub_add_norm_sub (f t) (heisenbergEvolution H' t (Wt t) * U t)
      _).trans ?_
    rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ (hunit t),
      norm_sub_rev (regionExpectation Bobs (heisenbergEvolution H' t (Wt t)))]
    refine (add_le_add (hobs t ht) (norm_mul_le_of_le (hEv t).le
      ((norm_sub_rev (U t) _).trans_le (hrelative t ht)))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg W) hεgen)]
  have hnorm (t : ℝ) : ‖f t‖ ≤ ‖W‖ :=
    (CStarRing.norm_mul_mem_unitary _ (hunit t)).trans_le
      ((norm_regionExpectation_le _).trans (hEv t).le)
  have hcont : Continuous f := by
    refine Continuous.mul ?_
      (show Differentiable ℝ U from fun t ↦ (hU t).differentiableAt).continuous
    refine (regionExpectationLM (X := X) Bobs).toContinuousLinearMap.continuous.comp ?_
    exact ((continuous_hermitianUnitaryPath H').mul hWc).mul
      ((continuous_hermitianUnitaryPath H').comp continuous_neg)
  have hint : Integrable f (gaussianReal 0 η) :=
    (integrable_const ‖W‖).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)
  have hfix (t : ℝ) : regionExpectation Bout (f t) = f t :=
    regionExpectation_of_mem_supportedOperators (mul_mem
      (supportedOperators_mono hobsSub (regionExpectation_mem_supportedOperators Bobs _))
      (supportedOperators_mono hgenSub (hsupport t)))
  set M := ∫ t : ℝ in Set.Icc (-T) T, f t ∂gaussianReal 0 η with hM
  have hMint : regionExpectation Bout M = M :=
    ((regionExpectationLM Bout).toContinuousLinearMap.integral_comp_comm
      (hint.restrict (s := Set.Icc (-T) T))).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall hfix))
  refine ⟨M, hMint ▸ regionExpectation_mem_supportedOperators Bout _, ?_, ?_⟩
  · exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun t _ ↦ hnorm t)).trans (mul_le_of_le_one_right (norm_nonneg W) measureReal_le_one)
  · rw [hM, GaussianFilter.gaussianIntertwinerTruncated,
      ← integral_sub (hint.restrict (s := Set.Icc (-T) T))
        (GaussianFilter.integrable_intertwinerIntegrand_restrict η T (hH'.add hN') (hH.add hN) W)]
    exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun t ht ↦ hpoint t (abs_le.mpr ht))).trans
        (mul_le_of_le_one_right (by positivity) measureReal_le_one)

end ProductTerms

end LGT

end
