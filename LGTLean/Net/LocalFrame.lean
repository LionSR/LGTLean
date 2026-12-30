/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Detecting vectors in a band by local probes

A finite band has a basis given by the projections of vectors `f p`. A lower bound on
the norms of linear combinations of the projections controls a vector of the band by its
overlaps with the original probes. For varying volumes the labels of the probes embed into
one set. Pointwise convergence of these overlaps to zero need not imply convergence in norm,
since a vector can move out to infinity.

The missing hypothesis in `LocalFrame.tendsto_sum_sq` is approximation by vectors whose
squared overlaps have a summable majorant, uniform in the volume. An upper bound on the
*unprojected* probes controls the approximation error. This way the majorant only has to
be proved for local vectors, with no estimate of the localization of the projection.

This material belongs in QICLean once the interface for local limits is settled.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.LocalFrame

section Finite

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]
  {f g : J → H} {C c : ℝ}

/-- The upper bound on synthesis gives the same bound on squared overlaps. -/
theorem sum_sq_le (hC : 0 ≤ C)
    (h : ∀ a : J → ℂ, ‖∑ j, a j • f j‖ ^ 2 ≤ C * ∑ j, ‖a j‖ ^ 2)
    (x : H) : ∑ j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  let a := fun j ↦ ⟪f j, x⟫_ℂ
  let s := ∑ j, ‖a j‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : ⟪∑ j, a j • f j, x⟫_ℂ = (s : ℂ) := by
    rw [sum_inner, show (s : ℂ) = ∑ j, (‖a j‖ : ℂ) ^ 2 by simp [s]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left]; exact Complex.conj_mul' _
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (∑ j, a j • f j) x
  rw [he, Complex.norm_real, Real.norm_of_nonneg hs] at h₁
  have h₂ := pow_le_pow_left₀ hs h₁ 2
  rw [mul_pow] at h₂
  have h₃ : s ^ 2 ≤ C * s * ‖x‖ ^ 2 := h₂.trans
    (mul_le_mul_of_nonneg_right (h a) (sq_nonneg _))
  change s ≤ _
  rcases hs.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  · exact le_of_mul_le_mul_left (by nlinarith) h₀

/-- A family with a strictly positive lower bound is independent. -/
theorem linearIndependent (hc : 0 < c)
    (h : ∀ a : J → ℂ, c * ∑ j, ‖a j‖ ^ 2 ≤ ‖∑ j, a j • g j‖ ^ 2) :
    LinearIndependent ℂ g := by
  refine Fintype.linearIndependent_iff.2 fun a ha j ↦ ?_
  have h₁ := h a
  rw [ha, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h₁
  have h₂ : ∑ i, ‖a i‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h₁ hc
  have h₃ := (Finset.single_le_sum (f := fun i ↦ ‖a i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans h₂
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a j)])

/-- A lower bound on the projected probes gives a lower bound on detection throughout
the band, provided there are as many probes as basis vectors. -/
theorem le_sum_sq {Φ : J → H} (hΦ : Orthonormal ℂ Φ) (hc : 0 < c)
    (h : ∀ a : J → ℂ, c * ∑ j, ‖a j‖ ^ 2 ≤ ‖∑ j, a j • g j‖ ^ 2)
    (hg : ∀ j, g j ∈ Submodule.span ℂ (Set.range Φ))
    {x : H} (hx : x ∈ Submodule.span ℂ (Set.range Φ))
    (hf : ∀ j, ⟪g j, x⟫_ℂ = ⟪f j, x⟫_ℂ) :
    c * ‖x‖ ^ 2 ≤ ∑ j, ‖⟪f j, x⟫_ℂ‖ ^ 2 := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Φ)
  have he : Submodule.span ℂ (Set.range g) = Submodule.span ℂ (Set.range Φ) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 hg))
      (by rw [finrank_span_eq_card hΦ.linearIndependent,
        finrank_span_eq_card (linearIndependent hc h)])
  rw [← he] at hx
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  have h₁ : ‖x‖ ^ 2 ≤ ∑ j, ‖a j‖ * ‖⟪f j, x⟫_ℂ‖ := by
    calc
      _ = ‖⟪∑ j, a j • g j, x⟫_ℂ‖ := by rw [ha, inner_self_eq_norm_sq_to_K]; simp
      _ ≤ _ := by
        rw [sum_inner]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [inner_smul_left, hf, norm_mul, RCLike.norm_conj]
  have h₂ := (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h₃ := h a
  rw [ha] at h₃
  by_cases h₀ : x = 0
  · simp [h₀]
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (norm_pos_iff.mpr h₀))
  calc
    _ = c * (‖x‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hc.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₃ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Finite

section Limits

variable {I Λ : Type*} {l : Filter I} {J : I → Type*} [∀ i, Fintype (J i)]
  {label : ∀ i, J i → Λ}

/-- Dominated convergence with finite sets of labels varying with the volume. -/
private theorem tendsto_sum_zero (hinj : ∀ i, Function.Injective (label i))
    {f : ∀ i, J i → ℝ} {b : Λ → ℝ} (hb : Summable b) (hb₀ : ∀ k, 0 ≤ b k)
    (hf : ∀ i j, 0 ≤ f i j) (hle : ∀ i j, f i j ≤ b (label i j))
    (h : ∀ k, ∀ ε > 0, ∀ᶠ i in l, ∀ j, label i j = k → f i j < ε) :
    Tendsto (fun i ↦ ∑ j, f i j) l (𝓝 0) := by
  classical
  let F := fun i ↦ Function.extend (label i) (f i) (fun _ ↦ (0 : ℝ))
  have hF : ∀ i j, F i (label i j) = f i j := fun i j ↦ (hinj i).extend_apply _ _ j
  have h₀ : ∀ i k, k ∉ Set.range (label i) → F i k = 0 := fun i k hk ↦
    Function.extend_apply' _ _ _ hk
  have h₁ : ∀ i k, ‖F i k‖ ≤ b k := by
    intro i k
    by_cases hk : k ∈ Set.range (label i)
    · obtain ⟨j, rfl⟩ := hk
      rw [hF, Real.norm_of_nonneg (hf i j)]
      exact hle i j
    · rw [h₀ i k hk, norm_zero]
      exact hb₀ k
  have h₂ : ∀ k, Tendsto (fun i ↦ F i k) l (𝓝 0) := by
    intro k
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [h k ε hε] with i hi
    rw [dist_zero_right]
    by_cases hk : k ∈ Set.range (label i)
    · obtain ⟨j, rfl⟩ := hk
      rw [hF, Real.norm_of_nonneg (hf i j)]
      exact hi j rfl
    · rwa [h₀ i k hk, norm_zero]
  have ht := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ ↦ 0)
    hb h₂ (.of_forall h₁)
  rw [tsum_zero] at ht
  refine ht.congr fun i ↦ ?_
  have hs : Function.support (F i) ⊆ Set.range (label i) :=
    fun k hk ↦ by_contra fun hn ↦ hk (h₀ i k hn)
  rw [← (hinj i).tsum_eq hs, tsum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ hF i j

variable {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {f : ∀ i, J i → H i} {w : ∀ i, H i} {C : ℝ}

/-- **No loss of norm at infinity.** The probes have a uniform Bessel bound. Suppose that
`w` is approximable by vectors `v` with a summable majorant on their squared overlaps and
that every fixed probe becomes orthogonal to `w`. Then the sum of squared overlaps tends
to zero, even though the number of probes may diverge. -/
theorem tendsto_sum_sq (hinj : ∀ i, Function.Injective (label i)) (hC : 0 ≤ C)
    (hB : ∀ i (x : H i), ∑ j, ‖⟪f i j, x⟫_ℂ‖ ^ 2 ≤ C * ‖x‖ ^ 2)
    (hloc : ∀ ε > 0, ∃ (v : ∀ i, H i) (b : Λ → ℝ), Summable b ∧ (∀ k, 0 ≤ b k) ∧
      ∀ᶠ i in l, ‖w i - v i‖ ≤ ε ∧ ∀ j, ‖⟪f i j, v i⟫_ℂ‖ ^ 2 ≤ b (label i j))
    (h : ∀ k, ∀ ε > 0, ∀ᶠ i in l, ∀ j, label i j = k → ‖⟪f i j, w i⟫_ℂ‖ ^ 2 < ε) :
    Tendsto (fun i ↦ ∑ j, ‖⟪f i j, w i⟫_ℂ‖ ^ 2) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun _ ↦ ha.trans_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * (C * δ ^ 2) < ε / 2 := by
    obtain ⟨u, -, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have h₀ : Tendsto (fun n ↦ 2 * (C * u n ^ 2)) atTop (𝓝 0) := by
      simpa using ((ht.pow 2).const_mul C).const_mul 2
    obtain ⟨n, hn⟩ := (h₀.eventually_lt_const (half_pos hε)).exists
    exact ⟨u n, hu n, hn⟩
  obtain ⟨v, b, hb, hb₀, hv⟩ := hloc δ hδ
  -- Only the part below the majorant needs dominated convergence.
  let a := fun i j ↦ ‖⟪f i j, w i⟫_ℂ‖ ^ 2
  let r := fun i j ↦ min (a i j) (2 * b (label i j))
  have hr : Tendsto (fun i ↦ ∑ j, r i j) l (𝓝 0) :=
    tendsto_sum_zero hinj (hb.mul_left 2) (fun k ↦ mul_nonneg zero_le_two (hb₀ k))
      (fun i j ↦ le_min (sq_nonneg _) (mul_nonneg zero_le_two (hb₀ _)))
      (fun _ _ ↦ min_le_right _ _) fun k t ht ↦ (h k t ht).mono fun i hi j hj ↦
        (min_le_left _ _).trans_lt (hi j hj)
  filter_upwards [hv, hr.eventually_lt_const (half_pos hε)] with i hi hi'
  have hle : ∀ j, a i j ≤ r i j + 2 * ‖⟪f i j, w i - v i⟫_ℂ‖ ^ 2 := by
    intro j
    unfold r
    rw [← min_add_add_right]
    refine le_min (le_add_of_nonneg_right (by positivity)) ?_
    have h₁ := norm_add_le ⟪f i j, v i⟫_ℂ ⟪f i j, w i - v i⟫_ℂ
    rw [← inner_add_right, add_sub_cancel] at h₁
    unfold a
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, hi.2 j,
      sq_nonneg (‖⟪f i j, v i⟫_ℂ‖ - ‖⟪f i j, w i - v i⟫_ℂ‖)]
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hle j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h₂
  have h₃ := (hB i (w i - v i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi.1 2) hC)
  exact h₂.trans_lt (by linarith)

end Limits

end ManyBody.LocalFrame

end
