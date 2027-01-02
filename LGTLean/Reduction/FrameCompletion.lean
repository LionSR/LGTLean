/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Compactness.Compact

/-!
# An almost orthonormal family that spans a band, uniformly in the volume

Let `Φ_e` be an orthonormal basis of a space `B` of finite dimension, and let `h_j` be vectors, one
for each label, with `⟨Φ_e, h_j⟩` close to `z δ_{e j}` in a weighted sum
(`LGT.exists_coefficients`). Then the parts of the `h_j` in `B` span `B`, and a vector whose
components `⟨Φ_e, y⟩` have a bounded weighted sum is a combination of these parts with coefficients
that have a bounded weighted sum. The bounds do not depend on the dimension, so the combination can
be cut off at finitely many labels with a large weight outside
(`LGT.exists_finite_combination`).

`LGT.mem_closure_span_of_tendsto_inner`: **such an approximation passes to a limit** in which only
the scalar products of the vectors converge.

`LGT.abs_norm_sum_sq_sub_le`: the bounds of a frame of almost orthogonal vectors.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

section Finite

variable {ι : Type*} [Fintype ι]

/-- **The coefficients with respect to an almost diagonal matrix**, with weights. -/
theorem exists_coefficients [DecidableEq ι] {M : ι → ι → ℂ} {z : ℂ} {m A : ℝ} {w : ι → ℝ}
    (hm : 0 < m) (hz : m ≤ ‖z‖) (hw : ∀ e, 0 < w e)
    (hM : ∀ j, ∑ e, w e * ‖M e j - if e = j then z else 0‖ ≤ m / 2 * w j) {a : ι → ℂ}
    (ha : ∑ e, w e * ‖a e‖ ≤ A) :
    ∃ c : ι → ℂ, (∀ e, a e = ∑ j, M e j * c j) ∧ ∑ j, w j * ‖c j‖ ≤ 2 * A / m := by
  let T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (Matrix.of M).mulVecLin
  have hT : ∀ c e, T c e = ∑ j, M e j * c j := fun c e ↦ by
    rw [Matrix.mulVecLin_apply]
    rfl
  -- the bound from below
  have key : ∀ c : ι → ℂ, m / 2 * ∑ j, w j * ‖c j‖ ≤ ∑ e, w e * ‖T c e‖ := fun c ↦ by
    have h1 : ∀ e, ‖z‖ * ‖c e‖ ≤ ‖T c e‖ + ∑ j, ‖M e j - if e = j then z else 0‖ * ‖c j‖ :=
      fun e ↦ by
        have h2 : z * c e = T c e - ∑ j, (M e j - if e = j then z else 0) * c j := by
          simp only [hT, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          ring
        rw [← norm_mul, h2]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans_eq ?_))
        exact Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    have h3 : ∑ e, w e * ∑ j, ‖M e j - if e = j then z else 0‖ * ‖c j‖ ≤
        m / 2 * ∑ j, w j * ‖c j‖ := by
      calc _ = ∑ j, (∑ e, w e * ‖M e j - if e = j then z else 0‖) * ‖c j‖ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j, m / 2 * w j * ‖c j‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _)
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h4 : m * ∑ e, w e * ‖c e‖ ≤ ∑ e, w e * ‖T c e‖ +
        ∑ e, w e * ∑ j, ‖M e j - if e = j then z else 0‖ * ‖c j‖ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h5 := mul_le_mul_of_nonneg_left (h1 e) (hw e).le
      have h6 := mul_le_mul_of_nonneg_right hz (mul_nonneg (hw e).le (norm_nonneg (c e)))
      rw [mul_add] at h5
      linarith
    linarith
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 := key c
    simp only [hc, Pi.zero_apply, norm_zero, mul_zero, Finset.sum_const_zero] at h1
    have h2 : ∀ j ∈ Finset.univ, 0 ≤ w j * ‖c j‖ := fun j _ ↦
      mul_nonneg (hw j).le (norm_nonneg _)
    have h3 : ∑ j, w j * ‖c j‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity)) (Finset.sum_nonneg h2)
    funext j
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h3 j (Finset.mem_univ j)
    exact norm_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (hw j).ne')
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj a
  refine ⟨c, fun e ↦ by rw [← hT, hc], ?_⟩
  have h1 := key c
  rw [hc] at h1
  rw [le_div_iff₀ hm]
  linarith

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The projection on the span of an orthonormal family. -/
theorem starProjection_eq_sum {Φ : ι → 𝓗} (hΦ : Orthonormal ℂ Φ) {B : Submodule ℂ 𝓗}
    [B.HasOrthogonalProjection] (hB : B = Submodule.span ℂ (Set.range Φ)) (y : 𝓗) :
    B.starProjection y = ∑ e, ⟪Φ e, y⟫_ℂ • Φ e := by
  classical
  subst hB
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
    fun v hv ↦ ?_
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e, rfl⟩ := hv
    rw [← inner_conj_symm, inner_sub_right, hΦ.inner_right_fintype, sub_self, map_zero]
  | zero => rw [inner_zero_right]
  | add v v' _ _ h h' => rw [inner_add_right, h, h', add_zero]
  | smul a v _ h => rw [inner_smul_right, h, mul_zero]

/-- **The part of a vector in a band as a combination of finitely many given vectors**, up to
`2 H A / (m R)`. The labels outside `S` have a weight of at least `R`. -/
theorem exists_finite_combination [DecidableEq ι] {Φ : ι → 𝓗} (hΦ : Orthonormal ℂ Φ)
    {B : Submodule ℂ 𝓗} [B.HasOrthogonalProjection] (hB : B = Submodule.span ℂ (Set.range Φ))
    {x : ι → 𝓗} {y : 𝓗} {z : ℂ} {m A H R : ℝ} {w : ι → ℝ} (hm : 0 < m) (hz : m ≤ ‖z‖)
    (hw : ∀ e, 0 < w e)
    (hx : ∀ j, ∑ e, w e * ‖⟪Φ e, x j⟫_ℂ - if e = j then z else 0‖ ≤ m / 2 * w j)
    (hH0 : 0 ≤ H) (hxH : ∀ j, ‖x j‖ ≤ H) (hy : ∑ e, w e * ‖⟪Φ e, y⟫_ℂ‖ ≤ A) (hR : 0 < R)
    {S : Finset ι} (hS : ∀ j ∉ S, R ≤ w j) :
    ∃ c : ι → ℂ, (∀ j, w j * ‖c j‖ ≤ 2 * A / m) ∧
      ‖B.starProjection y - ∑ j ∈ S, c j • B.starProjection (x j)‖ ≤ H * (2 * A / m) / R := by
  obtain ⟨c, hc, hcA⟩ := exists_coefficients hm hz hw hx hy
  have hP := fun y ↦ starProjection_eq_sum hΦ hB y
  have hterm : ∀ j ∈ Finset.univ, 0 ≤ w j * ‖c j‖ := fun j _ ↦
    mul_nonneg (hw j).le (norm_nonneg _)
  refine ⟨c, fun j ↦ (Finset.single_le_sum hterm (Finset.mem_univ j)).trans hcA, ?_⟩
  have h1 : B.starProjection y = ∑ j, c j • B.starProjection (x j) := by
    simp only [hP, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_smul, hc]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : B.starProjection y - ∑ j ∈ S, c j • B.starProjection (x j) =
      ∑ j ∈ Sᶜ, c j • B.starProjection (x j) := by
    rw [h1, ← Finset.sum_add_sum_compl S, add_sub_cancel_left]
  have hH : ∀ j, ‖c j • B.starProjection (x j)‖ ≤ H * ‖c j‖ := fun j ↦ by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((B.norm_starProjection_apply_le _).trans (hxH j))
      (norm_nonneg _)
  rw [h2]
  calc _ ≤ ∑ j ∈ Sᶜ, H * ‖c j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hH j)
    _ ≤ ∑ j ∈ Sᶜ, H * (w j * ‖c j‖ / R) := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ hH0
        rw [le_div_iff₀ hR, mul_comm]
        exact mul_le_mul_of_nonneg_right (hS j (Finset.mem_compl.1 hj)) (norm_nonneg _)
    _ = H * (∑ j ∈ Sᶜ, w j * ‖c j‖) / R := by
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
    _ ≤ H * (2 * A / m) / R := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j hj _ ↦ hterm j hj).trans hcA

end Finite

section Bessel

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **Almost orthogonal vectors.** If `⟨x_i, x_j⟩` is `z δ_{i j}` up to `κ w_{i j}`, with symmetric
weights and column sums at most `W`, then `‖Σ c_i x_i‖²` is `z Σ |c_i|²` up to `κ W Σ |c_i|²`. -/
theorem abs_norm_sum_sq_sub_le {J : Type*} [DecidableEq J] {x : J → 𝓗} {z κ W : ℝ} (hκ : 0 ≤ κ)
    {w : J → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hws : ∀ i j, w i j = w j i)
    (hx : ∀ i j, ‖⟪x i, x j⟫_ℂ - if i = j then (z : ℂ) else 0‖ ≤ κ * w i j) (S : Finset J)
    (hW : ∀ i, ∑ j ∈ S, w i j ≤ W) (c : J → ℂ) :
    |‖∑ i ∈ S, c i • x i‖ ^ 2 - z * ∑ i ∈ S, ‖c i‖ ^ 2| ≤ κ * W * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have h1 : ((‖∑ i ∈ S, c i • x i‖ ^ 2 - z * ∑ i ∈ S, ‖c i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, starRingEnd ℂ (c i) * c j *
        (⟪x i, x j⟫_ℂ - if i = j then (z : ℂ) else 0) := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ S, c i • x i)
    push_cast
    refine (congrArg₂ (· - ·) h2.symm rfl).trans ?_
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left hi, Complex.conj_mul']
      ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
  have h3 : ∀ i j, ‖starRingEnd ℂ (c i) * c j * (⟪x i, x j⟫_ℂ - if i = j then (z : ℂ) else 0)‖ ≤
      κ / 2 * (w i j * ‖c i‖ ^ 2) + κ / 2 * (w i j * ‖c j‖ ^ 2) := fun i j ↦ by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc _ ≤ ‖c i‖ * ‖c j‖ * (κ * w i j) := by gcongr; exact hx i j
      _ = κ * w i j * (‖c i‖ * ‖c j‖) := by ring
      _ ≤ κ * w i j * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)])
            (mul_nonneg hκ (hw i j))
      _ = _ := by ring
  have h4 : ∑ i ∈ S, ∑ j ∈ S, w i j * ‖c i‖ ^ 2 ≤ W * ∑ i ∈ S, ‖c i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hW i) (sq_nonneg _)
  have h5 : ∑ i ∈ S, ∑ j ∈ S, w i j * ‖c j‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, w i j * ‖c i‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hws]
  calc _ ≤ ∑ i ∈ S, ∑ j ∈ S, (κ / 2 * (w i j * ‖c i‖ ^ 2) + κ / 2 * (w i j * ‖c j‖ ^ 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ h3 i j))
    _ = κ * ∑ i ∈ S, ∑ j ∈ S, w i j * ‖c i‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h5]
        ring
    _ ≤ κ * (W * ∑ i ∈ S, ‖c i‖ ^ 2) := mul_le_mul_of_nonneg_left h4 hκ
    _ = _ := by ring

/-- Vectors with such bounds are linearly independent. -/
theorem linearIndependent_of_norm_sum {J : Type*} {x : J → 𝓗} {z W : ℝ} (hW : W < z)
    (h : ∀ (S : Finset J) (c : J → ℂ),
      |‖∑ i ∈ S, c i • x i‖ ^ 2 - z * ∑ i ∈ S, ‖c i‖ ^ 2| ≤ W * ∑ i ∈ S, ‖c i‖ ^ 2) :
    LinearIndependent ℂ x := by
  refine linearIndependent_iff'.2 fun S c hc j hj ↦ ?_
  have h7 := h S c
  rw [hc, norm_zero, zero_pow two_ne_zero, zero_sub, abs_neg] at h7
  have h8 : 0 ≤ ∑ j ∈ S, ‖c j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h9 : ∑ j ∈ S, ‖c j‖ ^ 2 = 0 := by
    have := (le_abs_self _).trans h7
    nlinarith
  have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h9 j hj
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h10)

/-- A subspace with infinitely many independent vectors. -/
theorem not_finiteDimensional_of_linearIndependent {J : Type*} [Infinite J] {x : J → 𝓗}
    (h : LinearIndependent ℂ x) {M : Submodule ℂ 𝓗} (hx : ∀ j, x j ∈ M) :
    ¬FiniteDimensional ℂ M := fun hfin ↦ by
  have h7 : LinearIndependent ℂ fun j ↦ (⟨x j, hx j⟩ : M) := LinearIndependent.of_comp M.subtype h
  have h8 := h7.finite
  exact not_finite J

end Bessel

section Limit

variable {I J E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] {l : Filter I}

/-- The norms of the combinations converge with the scalar products. -/
theorem tendsto_norm_sum {ι : Type*} (S : Finset ι) {b : ι → I → E} {b' : ι → K}
    (h : ∀ i j, Tendsto (fun k ↦ ⟪b i k, b j k⟫_ℂ) l (𝓝 ⟪b' i, b' j⟫_ℂ)) (c : ι → ℂ) :
    Tendsto (fun k ↦ ‖∑ j ∈ S, c j • b j k‖) l (𝓝 ‖∑ j ∈ S, c j • b' j‖) := by
  have h1 : Tendsto (fun k ↦ ⟪∑ j ∈ S, c j • b j k, ∑ j ∈ S, c j • b j k⟫_ℂ) l
      (𝓝 ⟪∑ j ∈ S, c j • b' j, ∑ j ∈ S, c j • b' j⟫_ℂ) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_finsetSum _ fun j _ ↦
      (h j i).const_mul _).const_mul _
  have h2 := (((Complex.continuous_re.tendsto _).comp h1).congr fun k ↦
    inner_self_eq_norm_sq (𝕜 := ℂ) (∑ j ∈ S, c j • b j k)).sqrt
  rw [show (⟪∑ j ∈ S, c j • b' j, ∑ j ∈ S, c j • b' j⟫_ℂ).re = ‖∑ j ∈ S, c j • b' j‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _] at h2
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h2

/-- **Uniform approximation by finite combinations passes to the limit.** Let the scalar products
of `a_k` and of the `b_{j k}` converge to those of `a'` and `b'_j`. If for every `ε` the vectors
`a_k` are, up to `ε`, combinations of finitely many fixed `b_{j k}` with bounded coefficients, then
`a'` is in the closed span of the `b'_j`. -/
theorem mem_closure_span_of_tendsto_inner [l.NeBot] {a : I → E} {a' : K} {b : J → I → E}
    {b' : J → K} (haa : Tendsto (fun k ↦ ⟪a k, a k⟫_ℂ) l (𝓝 ⟪a', a'⟫_ℂ))
    (hab : ∀ j, Tendsto (fun k ↦ ⟪a k, b j k⟫_ℂ) l (𝓝 ⟪a', b' j⟫_ℂ))
    (hbb : ∀ i j, Tendsto (fun k ↦ ⟪b i k, b j k⟫_ℂ) l (𝓝 ⟪b' i, b' j⟫_ℂ))
    (h : ∀ ε > 0, ∃ (S : Finset J) (C : ℝ), ∀ᶠ k in l, ∃ c : J → ℂ, (∀ j ∈ S, ‖c j‖ ≤ C) ∧
      ‖a k - ∑ j ∈ S, c j • b j k‖ ≤ ε) :
    a' ∈ closure (Submodule.span ℂ (Set.range b') : Set K) := by
  classical
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨S, C, hS⟩ := h (ε / 4) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : I → J → ℂ, ∀ᶠ k in l, (∀ j ∈ S, ‖c k j‖ ≤ C) ∧
      ‖a k - ∑ j ∈ S, c k j • b j k‖ ≤ ε / 4 := by
    choose! c hc using fun (k : I) (hk : ∃ c : J → ℂ, (∀ j ∈ S, ‖c j‖ ≤ C) ∧
      ‖a k - ∑ j ∈ S, c j • b j k‖ ≤ ε / 4) ↦ hk
    exact ⟨c, hS.mono hc⟩
  -- a limit of the coefficients
  set U : Ultrafilter I := Ultrafilter.of l with hU
  have hUl : (U : Filter I) ≤ l := Ultrafilter.of_le l
  obtain ⟨c', hc'⟩ : ∃ c' : J → ℂ, ∀ j ∈ S, Tendsto (fun k ↦ c k j) U (𝓝 (c' j)) := by
    have h1 : ∀ j ∈ S, ∃ z, Tendsto (fun k ↦ c k j) U (𝓝 z) := fun j hj ↦ by
      obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
        (U.map fun k ↦ c k j) (by
          rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
          filter_upwards [hUl hc] with k hk
          exact mem_closedBall_zero_iff.2 (hk.1 j hj))
      exact ⟨z, hz⟩
    choose! c' hc' using h1
    exact ⟨c', hc'⟩
  -- the combination with the limit of the coefficients
  have h2 : Tendsto (fun k ↦ ‖a k - ∑ j ∈ S, c' j • b j k‖) U
      (𝓝 ‖a' - ∑ j ∈ S, c' j • b' j‖) := by
    have h3 := tendsto_norm_sum (l := (U : Filter I)) (insert none (S.map Function.Embedding.some))
      (b := fun o ↦ o.elim a b) (b' := fun o ↦ o.elim a' b') (fun i j ↦ by
        refine Tendsto.mono_left ?_ hUl
        rcases i with _ | i <;> rcases j with _ | j
        · exact haa
        · exact hab j
        · refine (((Complex.continuous_conj.tendsto _).comp (hab i)).congr fun k ↦
            inner_conj_symm _ _).trans_eq ?_
          exact congrArg 𝓝 (inner_conj_symm _ _)
        · exact hbb i j) (fun o ↦ o.elim 1 fun j ↦ -c' j)
    have h4 : (none : Option J) ∉ S.map Function.Embedding.some := by simp
    simp only [Finset.sum_insert h4, Finset.sum_map, Option.elim, one_smul, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, Function.Embedding.some_apply] at h3
    exact h3
  have h5 : Tendsto (fun k ↦ ∑ j ∈ S, ‖c k j - c' j‖ * (‖b' j‖ + 1)) U (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have h6 := ((hc' j hj).sub_const (c' j)).norm.mul_const (‖b' j‖ + 1)
    rwa [sub_self, norm_zero, zero_mul] at h6
  have h7 : ∀ᶠ k in U, ∀ j ∈ S, ‖b j k‖ ≤ ‖b' j‖ + 1 := by
    refine (Filter.eventually_all_finset S).2 fun j _ ↦ hUl ?_
    have h8 := tendsto_norm_sum {j} hbb fun _ ↦ 1
    simp only [Finset.sum_singleton, one_smul] at h8
    exact h8.eventually_le_const (lt_add_one _)
  refine ⟨∑ j ∈ S, c' j • b' j, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto h2 ?_) (by linarith : ε / 2 < ε)
  filter_upwards [hUl hc, h5.eventually_le_const (by positivity : 0 < ε / 4), h7] with k k1 k2 k3
  have h9 : a k - ∑ j ∈ S, c' j • b j k =
      (a k - ∑ j ∈ S, c k j • b j k) + ∑ j ∈ S, (c k j - c' j) • b j k := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [h9]
  have h10 : ‖∑ j ∈ S, (c k j - c' j) • b j k‖ ≤ ∑ j ∈ S, ‖c k j - c' j‖ * (‖b' j‖ + 1) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (k3 j hj) (norm_nonneg _))
  linarith [norm_add_le (a k - ∑ j ∈ S, c k j • b j k) (∑ j ∈ S, (c k j - c' j) • b j k), k1.2]

/-- **Almost orthogonality passes to the limit.** Let the scalar products of the `b_{j k}` converge
to those of the `b'_j`, and let them be `z_k δ_{i j}` up to `w_{i j}` for large `k`, with `z_k` in
an interval. Then the scalar products of the `b'_j` are `z δ_{i j}` up to `w_{i j}` for some `z` of
the interval. -/
theorem exists_almost_orthogonal_of_tendsto [DecidableEq J] {b : J → ℕ → E} {b' : J → K}
    (hbb : ∀ i j, Tendsto (fun k ↦ ⟪b i k, b j k⟫_ℂ) atTop (𝓝 ⟪b' i, b' j⟫_ℂ)) {α β : ℝ}
    {z : ℕ → ℝ} (hz : ∀ k, z k ∈ Set.Icc α β) {w : J → J → ℝ}
    (h : ∀ i j, ∀ᶠ k in atTop, ‖⟪b i k, b j k⟫_ℂ - if i = j then (z k : ℂ) else 0‖ ≤ w i j) :
    ∃ z₀ ∈ Set.Icc α β, ∀ i j, ‖⟪b' i, b' j⟫_ℂ - if i = j then (z₀ : ℂ) else 0‖ ≤ w i j := by
  obtain ⟨z₀, hz₀, ψ, hψ, hψz⟩ := isCompact_Icc.tendsto_subseq hz
  refine ⟨z₀, hz₀, fun i j ↦ ?_⟩
  have h3 : Tendsto (fun k ↦ if i = j then (z (ψ k) : ℂ) else 0) atTop
      (𝓝 (if i = j then (z₀ : ℂ) else 0)) := by
    split_ifs
    · exact (Complex.continuous_ofReal.tendsto _).comp hψz
    · exact tendsto_const_nhds
  exact le_of_tendsto (((hbb i j).comp hψ.tendsto_atTop).sub h3).norm
    (hψ.tendsto_atTop.eventually (h i j))

end Limit

end LGT

end
