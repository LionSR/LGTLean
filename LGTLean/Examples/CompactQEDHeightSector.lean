/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDHeightOperator
import LGTLean.Reduction.GroundStateSector

/-!
# The gap in the sector satisfying Gauss' law

Take the vacuum and height vectors supplied by `rectangleSystem_nonempty`.
A bound on the height correlation sum is equivalent to the variational
gap inequality of `LGT.FluxTail.HopData.IsGappedGroundStateOn`, with the
same rate in the physical energy units. The test vectors in that inequality
have complex coefficients and finite support.

Source: [compact QED, Theorem 2](../../docs/conjectures/compact_qed_gap.md).
-/

open ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace lp

noncomputable section

namespace LGT.CompactQED

open Rectangle FluxTail

variable {m n : ℕ} {g : ℝ} {f y : ℓ²(RectangleLink m n → ℤ, ℂ)}

private theorem closed_inner (hf : ClosedSupport f) (y : ℓ²(RectangleLink m n → ℤ, ℂ)) :
    HasSum (fun l : RectangleFlux m n ↦ conj (f l.val) * y l.val) ⟪f, y⟫_ℂ := by
  have hs : Function.support (fun l ↦ conj (f l) * y l) ⊆
      {l | (squareRectangle m n).IsDivergenceFree l} := by
    intro l hl
    by_contra h
    exact hl (by simp [hf l h])
  apply (hasSum_subtype_iff_of_support_subset hs).mpr
  simpa only [RCLike.inner_apply, mul_comm] using
    (lp.hasSum_inner (𝕜 := ℂ) f y)

/-- The real part of the inner product splits according to the real
and imaginary parts of the wave functions. -/
theorem ClosedSupport.inner_re (hf : ClosedSupport f) (y : ℓ²(RectangleLink m n → ℤ, ℂ)) :
    (⟪f, y⟫_ℂ).re = ⟪fluxRe f, fluxRe y⟫_ℝ + ⟪fluxIm f, fluxIm y⟫_ℝ := by
  refine (Complex.reCLM.hasSum (closed_inner hf y)).unique ?_
  refine ((lp.hasSum_inner (𝕜 := ℝ) (fluxRe f) (fluxRe y)).add
    (lp.hasSum_inner (𝕜 := ℝ) (fluxIm f) (fluxIm y))).congr_fun fun l ↦ ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Real.inner_apply]
  rfl

theorem inner_closedWave (u : ℓ²(RectangleFlux m n, ℝ)) (y : ℓ²(RectangleLink m n → ℤ, ℂ)) :
    (⟪closedWave u, y⟫_ℂ).re = ⟪u, fluxRe y⟫_ℝ ∧
    (⟪closedWave u, y⟫_ℂ).im = ⟪u, fluxIm y⟫_ℝ := by
  constructor
  · simp [(closedWave_closed u).inner_re y]
  · refine (Complex.imCLM.hasSum (closed_inner (closedWave_closed u) y)).unique ?_
    refine (lp.hasSum_inner (𝕜 := ℝ) u (fluxIm y)).congr_fun fun l ↦ ?_
    rw [Complex.imCLM_apply, closedWave_apply, Complex.conj_ofReal, Complex.im_ofReal_mul,
      Real.inner_apply]
    rfl

namespace RectangleSystem

variable (A : RectangleSystem m n g) {d : ℝ}

private theorem lower_bound (hd : ∀ j, j ≠ A.o → d ≤ A.e j - A.e A.o)
    {x z : ℓ²(RectangleFlux m n, ℝ)} (hx : ⟪A.w, x⟫_ℝ = 0)
    (hz : ∀ j, A.v.repr z j = A.e j * A.v.repr x j) :
    (A.e A.o + d) * ⟪x, x⟫_ℝ ≤ ⟪x, z⟫_ℝ := by
  refine hasSum_le (fun j ↦ ?_) ((A.v.hasSum_repr_mul_repr x x).mul_left _)
    (A.v.hasSum_repr_mul_repr x z)
  by_cases hj : j = A.o
  · obtain ⟨a, _, he⟩ := A.spec.ground (j := A.o) rfl
    have h : A.v.repr x A.o = 0 := by
      rw [A.v.repr_apply_apply, he, real_inner_smul_left, hx, mul_zero]
    simp only [hj, h, zero_mul, mul_zero, le_refl]
  · rw [hz, mul_left_comm (A.v.repr x j)]
    exact mul_le_mul_of_nonneg_right (by linarith [hd j hj]) (mul_self_nonneg _)

/-- The energy inequality on the full operator domain in the sector. -/
theorem le_energy (hd : ∀ j, j ≠ A.o → d ≤ A.e j - A.e A.o) (hf : ClosedSupport f)
    (horth : ⟪closedWave A.w, f⟫_ℂ = 0)
    (h : ∀ l, (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).act f l = y l) :
    (A.e A.o + d) * ‖f‖ ^ 2 ≤ (⟪f, y⟫_ℂ).re := by
  have hy : ClosedSupport y := fun l hl ↦ (h l).symm.trans (hf.act g l hl)
  obtain ⟨hr, hi⟩ := (A.act_iff hf hy).mp h
  obtain ⟨hr₀, hi₀⟩ := inner_closedWave A.w f
  rw [horth, Complex.zero_re] at hr₀
  rw [horth, Complex.zero_im] at hi₀
  have hn := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm.trans (hf.inner_re f)
  rw [hn, hf.inner_re y, mul_add]
  exact add_le_add (A.lower_bound hd hr₀.symm hr) (A.lower_bound hd hi₀.symm hi)

/-- A spectral lower bound implies the variational gap in the
sector without charges. -/
theorem gapped_on (hd : ∀ j, j ≠ A.o → d ≤ A.e j - A.e A.o) :
    (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).IsGappedGroundStateOn
      {l | (squareRectangle m n).IsDivergenceFree l} (closedWave A.w) (A.e A.o) d := by
  refine ⟨(norm_closedWave _).trans A.spec.flow.unit, act_closedWave _ g A.spec.eigenvector,
    closedWave_closed _, ?_⟩
  intro u hu ho
  let H := ZNLimit.hamiltonianKS (squareRectangle m n) (squareRectanglePlaquettes m n) g
  let L (w : (RectangleLink m n → ℤ) →₀ ℂ) : ℓ²(RectangleLink m n → ℤ, ℂ) :=
    ⟨w, memℓp_two_of_finite (by simp [Finsupp.fun_support_eq])⟩
  have he (z : ℓ²(RectangleLink m n → ℤ, ℂ)) (w : (RectangleLink m n → ℤ) →₀ ℂ) :
      ⟪z, L w⟫_ℂ = ∑ l ∈ w.support, conj (z l) * w l := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := w.support) fun l hl ↦ ?_]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [RCLike.inner_apply, mul_comm]
      rfl
    · change ⟪z l, w l⟫_ℂ = 0
      rw [Finsupp.notMem_support_iff.mp hl, inner_zero_right]
  have h := A.le_energy hd (f := L u) (y := L (H u)) hu ((he _ u).trans ho)
    (fun l ↦ (hamiltonianKS_apply _ _ g u l).symm)
  rw [CompactQED.form_eq]
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := u.support) fun l hl ↦ ?_, ← tsum_norm_sq] at h
  · refine h.trans_eq (congrArg Complex.re (Finset.sum_congr rfl fun l _ ↦ ?_))
    rw [RCLike.inner_apply, mul_comm]
    rfl
  · change ⟪u l, H u l⟫_ℂ = 0
    rw [Finsupp.notMem_support_iff.mp hl, inner_zero_left]

/-- An excited eigenfunction is orthogonal to the positive vacuum. -/
theorem orthogonal {j : A.J} (hj : j ≠ A.o) :
    ⟪closedWave A.w, closedWave (A.v j)⟫_ℂ = 0 := by
  obtain ⟨hr, hi⟩ := inner_closedWave A.w (closedWave (A.v j))
  rw [fluxRe_closedWave] at hr
  rw [fluxIm_closedWave, inner_zero_right] at hi
  obtain ⟨a, ha, he⟩ := A.spec.ground (j := A.o) rfl
  have H : ⟪A.v A.o, A.v j⟫_ℝ = 0 := A.v.orthonormal.2 (Ne.symm hj)
  rw [he, real_inner_smul_left] at H
  exact Complex.ext (hr.trans ((mul_eq_zero.mp H).resolve_left ha)) hi

/-- The gap tested on finite supports bounds every excitation energy.
Add a constant on the complement of the physical sector and use the
extension of the variational bound to the operator domain. -/
theorem le_excitation (hd :
    (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).IsGappedGroundStateOn
      {l | (squareRectangle m n).IsDivergenceFree l} (closedWave A.w) (A.e A.o) d)
    (j : A.J) (hj : j ≠ A.o) : d ≤ A.e j - A.e A.o := by
  let H := hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g
  let K := {l | (squareRectangle m n).IsDivergenceFree (X := ℤ) l}
  have hK : ∀ p l, H.perm p l ∈ K ↔ l ∈ K := by
    intro p l
    change (∀ v, (squareRectangle m n).divergence (l + (rectanglePlaquette p).flow) v = 0) ↔
      ∀ v, (squareRectangle m n).divergence l v = 0
    simp only [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
  have hE := H.isLowerBound_of_le_diag (d₀ := 0)
    (fun l ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) le_rfl
  let W := A.e A.o + d - (0 - ‖hoppingPart H‖)
  have hW : A.e A.o + d ≤ 0 - ‖hoppingPart H‖ + W := by
    unfold W
    linarith
  let u := closedWave (A.v j)
  let a := A.e j - A.e A.o
  have h1 := (hd.penalize hK hE hW).isGappedGroundState.mul_norm_sq_le
    (u := u) (r := (a : ℂ) • u) fun l ↦ by
      have h : ((H.penalize K W).diag l : ℂ) * u l = (H.diag l : ℂ) * u l := by
        by_cases hl : l ∈ K
        · rw [H.penalize_diag_of_mem W hl]
        · have hz : u l = 0 := closedWave_closed _ l hl
          rw [hz, mul_zero, mul_zero]
      rw [h, H.hoppingPart_penalize, ← act_eq]
      have he : H.act u l = A.e j * u l := A.eigenvector j l
      rw [he]
      change _ = _ + (a : ℂ) * u l
      rw [show (a : ℂ) = A.e j - (A.e A.o : ℂ) from Complex.ofReal_sub ..]
      ring
  have hn : ‖u‖ = 1 := (norm_closedWave _).trans (A.v.orthonormal.1 j)
  have ho : ⟪closedWave A.w, u⟫_ℂ = 0 := A.orthogonal hj
  rw [ho, zero_smul, sub_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at h1
  simpa only [one_pow, mul_one, RCLike.ofReal_one, Complex.ofReal_re] using h1

/-- **Variational form of the height criterion.** The best decay rate,
allowing an arbitrary finite prefactor, is the best constant in the
gap inequality for complex wave functions satisfying Gauss' law.
Source: [compact QED, Theorem 2](../../docs/conjectures/compact_qed_gap.md). -/
theorem gapped_on_iff_decay (d : ℝ) :
    (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).IsGappedGroundStateOn
      {l | (squareRectangle m n).IsDivergenceFree l} (closedWave A.w) (A.e A.o) d ↔
      ∃ C : ℝ, ∀ t, 0 ≤ t → heightCorrelationSum A.S A.u t ≤ C * Real.exp (-d * t) := by
  rw [← A.spec.rate_iff A.heights]
  exact ⟨A.le_excitation, A.gapped_on⟩

end RectangleSystem

/-- **Height criterion for the neutral Hamiltonian on every nonempty
open rectangle.** The rate is positive in each fixed volume. It is the
greatest constant in the variational gap inequality and is attained by
an actual excitation. No lower bound uniform in the volume is claimed.

Source: [compact QED, Theorem 2](../../docs/conjectures/compact_qed_gap.md). -/
theorem exists_height_gap (m n : ℕ) [NeZero m] [NeZero n] (hg : g ≠ 0) :
    ∃ (A : RectangleSystem m n g) (k : A.J), k ≠ A.o ∧ 0 < A.e k - A.e A.o ∧
      IsGreatest {d : ℝ |
        (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).IsGappedGroundStateOn
          {l | (squareRectangle m n).IsDivergenceFree l} (closedWave A.w) (A.e A.o) d}
        (A.e k - A.e A.o) ∧
      (∀ i j t, 0 ≤ t → 0 ≤ ⟪A.u i, A.S t (A.u j)⟫_ℝ) ∧
      Filter.Tendsto (fun t ↦ -Real.log (heightCorrelationSum A.S A.u t) / t) Filter.atTop
        (nhds (A.e k - A.e A.o)) := by
  obtain ⟨A⟩ := rectangleSystem_nonempty m n hg
  obtain ⟨hn, k, hk, hp, hl, -, hlim, -⟩ := A.height_gap
  exact ⟨A, k, hk, hp, ⟨A.gapped_on hl, fun _ hd ↦ A.le_excitation hd k hk⟩, hn, hlim⟩

end LGT.CompactQED
