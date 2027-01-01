/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalFrame
import LGTLean.Reduction.LocalLimits

/-!
# Completeness of a limiting family of excitations

Suppose that the projections of local probes form a uniformly conditioned basis of a
band in finite volume. The projections of the individual probes converge. Their limits
inherit both bounds on finite linear combinations. Completeness requires more.

Use *unprojected* probes with the same overlaps on the band, for example local
operators with their vacuum means subtracted. A uniform Bessel bound and a summable
majorant for overlaps with each fixed local vector suffice. The conclusion is equality
of closed subspaces, including for sequences of bands of unbounded dimension.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {I Λ : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {u : 𝒜 →ₗ[ℂ] K} {M : Submodule ℂ K} {W : ∀ i, Submodule ℂ (H i)}
  {J : I → Type*} [∀ i, Fintype (J i)] {label : ∀ i, J i → Λ} {pos : ∀ i, Λ → J i}
  {f p : ∀ i, J i → H i} {g : Λ → K} {c C : ℝ}

theorem TendstoLocally.sum {y : ∀ i, Λ → H i} {x : Λ → K}
    (h : ∀ k, TendstoLocally l v u (fun i ↦ y i k) (x k)) (s : Finset Λ) :
    TendstoLocally l v u (fun i ↦ ∑ k ∈ s, y i k) (∑ k ∈ s, x k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [map_zero, Finset.sum_empty] using
      TendstoLocally.of_local (l := l) (v := v) (u := u) 0
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using (h k).add ih

/-- Finite combinations of the limiting vectors inherit both bounds. At each fixed
label the representative in the finite volume is eventually the original label. -/
theorem norm_sum_sq_mem_of_tendstoLocally [l.NeBot]
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (hpos : ∀ i j, pos i (label i j) = j) (hlabel : ∀ k, ∀ᶠ i in l, label i (pos i k) = k)
    (hp : ∀ k, TendstoLocally l v u (fun i ↦ p i (pos i k)) (g k))
    (h : ∀ i (a : J i → ℂ), c * ∑ j, ‖a j‖ ^ 2 ≤ ‖∑ j, a j • p i j‖ ^ 2 ∧
      ‖∑ j, a j • p i j‖ ^ 2 ≤ C * ∑ j, ‖a j‖ ^ 2)
    (s : Finset Λ) (a : Λ → ℂ) :
    c * ∑ k ∈ s, ‖a k‖ ^ 2 ≤ ‖∑ k ∈ s, a k • g k‖ ^ 2 ∧
      ‖∑ k ∈ s, a k • g k‖ ^ 2 ≤ C * ∑ k ∈ s, ‖a k‖ ^ 2 := by
  classical
  have ht := ((TendstoLocally.sum (fun k ↦ (hp k).smul (a k)) s).tendsto_norm hu).pow 2
  refine isClosed_Icc.mem_of_tendsto ht ?_
  filter_upwards [(eventually_all_finset s).2 fun k _ ↦ hlabel k] with i hi
  let b := fun j ↦ if label i j ∈ s then a (label i j) else 0
  have he : Function.Injective (fun k : s ↦ pos i k.val) := by
    intro k k' hkk
    exact Subtype.ext ((hi k k.property).symm.trans
      ((congrArg (label i) hkk).trans (hi k' k'.property)))
  have h₀ : ∀ j ∉ Set.range (fun k : s ↦ pos i k.val), b j = 0 :=
    fun j hj ↦ ite_eq_right fun hk ↦ hj ⟨⟨_, hk⟩, hpos i j⟩
  have h₁ : ∑ k ∈ s, ‖a k‖ ^ 2 = ∑ j, ‖b j‖ ^ 2 := by
    rw [s.sum_subtype (p := fun k ↦ k ∈ s) (fun _ ↦ Iff.rfl)]
    exact Fintype.sum_of_injective _ he _ _ (fun j hj ↦ by simp [h₀ j hj])
      (fun k ↦ by simp [b, hi k k.property])
  have h₂ : ∑ k ∈ s, a k • p i (pos i k) = ∑ j, b j • p i j := by
    rw [s.sum_subtype (p := fun k ↦ k ∈ s) (fun _ ↦ Iff.rfl)]
    exact Fintype.sum_of_injective _ he _ _ (fun j hj ↦ by simp [h₀ j hj])
      (fun k ↦ by simp [b, hi k k.property])
  rw [h₁, h₂]
  exact h i b

/-- **No additional states in the limiting band.** The labels of finite probes embed
into `Λ`. The probes detect the finite band from below and obey a Bessel bound on the
whole Hilbert space. After the local overlap estimate, it is enough to know convergence
of each *projected* probe. -/
theorem topologicalClosure_span_eq_localLimitSpace [l.NeBot] [CompleteSpace K]
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (hclosed : IsClosed (localLimitSpace l v u M W : Set K))
    (hpos : ∀ i j, pos i (label i j) = j) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : ∀ i (w : H i), ∑ j, ‖⟪f i j, w⟫_ℂ‖ ^ 2 ≤ C * ‖w‖ ^ 2)
    (hloc : ∀ X, ∃ b : Λ → ℝ, Summable b ∧ (∀ k, 0 ≤ b k) ∧
      ∀ᶠ i in l, ∀ j, ‖⟪f i j, v i X⟫_ℂ‖ ^ 2 ≤ b (label i j))
    (hdet : ∀ i, ∀ w ∈ W i, c * ‖w‖ ^ 2 ≤ ∑ j, ‖⟪f i j, w⟫_ℂ‖ ^ 2)
    (hproj : ∀ i, ∀ w ∈ W i, ∀ j, ⟪p i j, w⟫_ℂ = ⟪f i j, w⟫_ℂ)
    (hg : ∀ k, g k ∈ localLimitSpace l v u M W)
    (hp : ∀ k, TendstoLocally l v u (fun i ↦ p i (pos i k)) (g k)) :
    (Submodule.span ℂ (Set.range g)).topologicalClosure = localLimitSpace l v u M W := by
  let B := localLimitSpace l v u M W
  let S := Submodule.span ℂ (Set.range g)
  have hle : S.topologicalClosure ≤ B := S.topologicalClosure_minimal
    (Submodule.span_le.2 (Set.range_subset_iff.2 hg)) hclosed
  have h₀ : S.topologicalClosureᗮ ⊓ B = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro x ⟨hx, -, w, hw, hw'⟩
    have ht : Tendsto (fun i ↦ ∑ j, ‖⟪f i j, w i⟫_ℂ‖ ^ 2) l (𝓝 0) := by
      refine ManyBody.LocalFrame.tendsto_sum_sq (label := label)
        (fun i ↦ Function.LeftInverse.injective (hpos i)) hC hB ?_ ?_
      · intro ε hε
        obtain ⟨X, -, hX⟩ := hw' ε hε
        obtain ⟨b, hb, hb₀, hb'⟩ := hloc X
        exact ⟨fun i ↦ v i X, b, hb, hb₀, hX.and hb'⟩
      · intro k ε hε
        have he : ⟪g k, x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hx _
          (S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self k)))
        have ht := ((hp k).tendsto_inner hu hw').norm.pow 2
        rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
        filter_upwards [ht.eventually_lt_const hε] with i hi j hj
        rw [← hproj i _ (hw i)]
        rwa [← hj, hpos] at hi
    have hn := le_of_tendsto_of_tendsto' (((hw'.tendsto_norm hu).pow 2).const_mul c) ht
      (fun i ↦ hdet i _ (hw i))
    exact norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_right hn hc, norm_nonneg x])
  simpa only [h₀, sup_bot_eq] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle

end LGT

end
