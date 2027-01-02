/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Operators that act as multiplication by a matrix-valued function

Let `U : H → L²(T, μ; ℂ^Q)` be a unitary map, for a finite measure `μ` and a finite set `Q`. A map
`A : H → H` is represented by the matrix-valued function `M` if `(U (A w))(t) = M(t) (U w)(t)` for
almost every `t`, for every `w` (`ManyBody.IsMatrixMultiplier U A M`). No measurability or
boundedness of `M` is assumed. Properties of `A` then hold for almost all matrices `M(t)`:

* if `A` and `B` are adjoint, `B` is represented by the adjoint matrices, and `M(t)` is Hermitian
  almost everywhere if `A` is symmetric;
* if `A` is surjective, `M(t)` is invertible almost everywhere;
* if `‖A x‖ ≤ δ ‖x‖` for all `x`, with `δ ≥ 0`, then `‖M(t)‖ ≤ δ` almost everywhere.

The proofs test the assumption on vectors whose image under `U` is supported in an arbitrary
measurable set, which turns an inequality of integrals into one that holds almost everywhere.

## Main definitions

* `ManyBody.IsMatrixMultiplier`: the representation of `A` by `M`.

## Main results

* `ManyBody.IsMatrixMultiplier.dual`, `unique`, `hermitian`, `isUnit_det`, `opNorm_le`, in the
  namespace `ManyBody.IsMatrixMultiplier`.
-/

open Filter Matrix MeasureTheory TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
  {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- In the unitary representation `U` of `H` on `L²(μ; ℂ^Q)`, the map `A` is the multiplication by
the matrices `M t`: for every `w`, `(U (A w)) t = M t (U w) t` for almost every `t`. -/
def IsMatrixMultiplier (U : H ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ Q) 2 μ) (A : H → H)
    (M : T → Matrix Q Q ℂ) : Prop :=
  ∀ w, ∀ᵐ t ∂μ, WithLp.ofLp (U (A w) t) = M t *ᵥ WithLp.ofLp (U w t)

namespace IsMatrixMultiplier

variable {U : H ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ Q) 2 μ} {A : H → H} {M : T → Matrix Q Q ℂ}
  (h : IsMatrixMultiplier U A M)

include h

omit [IsFiniteMeasure μ] [DecidableEq Q] in
private theorem localize (x : H) {s : Set T} (hs : MeasurableSet s) :
    ∃ y : H, U y =ᵐ[μ] s.indicator (U x) ∧ U (A y) =ᵐ[μ] s.indicator (U (A x)) := by
  have hm := (Lp.memLp (U x)).indicator hs.nullMeasurableSet
  obtain ⟨y, hy⟩ := U.surjective (hm.toLp _)
  have hy' : U y =ᵐ[μ] s.indicator (U x) := hy.symm ▸ hm.coeFn_toLp
  refine ⟨y, hy', ?_⟩
  filter_upwards [hy', h x, h y] with t ht hx hy
  apply WithLp.ofLp_injective
  rw [hy, ht]
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hx]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, WithLp.ofLp_zero, mulVec_zero]

omit [IsFiniteMeasure μ] [DecidableEq Q] in
private theorem inner_eq {B : H → H} (hsym : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (x y : H) :
    ∀ᵐ t ∂μ, ⟪U (A x) t, U y t⟫_ℂ = ⟪U x t, U (B y) t⟫_ℂ := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  intro s hs _
  obtain ⟨u, hu, hav⟩ := h.localize x hs
  have he := hsym u y
  rw [← U.inner_map_map (A u), ← U.inner_map_map u, L2.inner_def, L2.inner_def] at he
  rw [← integral_indicator hs, ← integral_indicator hs]
  refine Eq.trans (integral_congr_ae ?_) (he.trans (integral_congr_ae ?_))
  · filter_upwards [hav] with t ht
    by_cases ht' : t ∈ s <;> simp [ht, ht']
  · filter_upwards [hu] with t ht
    by_cases ht' : t ∈ s <;> simp [ht, ht']

omit [DecidableEq Q] in
/-- If `⟪A x, y⟫ = ⟪x, B y⟫` for all `x` and `y` and `A` is the multiplication by `M t`, then `B` is
the multiplication by the adjoint matrices `(M t)ᴴ`. -/
theorem dual {B : H → H} (hadj : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ) :
    IsMatrixMultiplier U B (fun t ↦ (M t)ᴴ) := by
  classical
  intro y
  suffices he : ∀ᵐ t ∂μ, ∀ i, (U (B y) t) i = ((M t)ᴴ *ᵥ (U y t).ofLp) i from
    he.mono fun _ ht ↦ funext ht
  refine ae_all_iff.2 fun i ↦ ?_
  let e := EuclideanSpace.single i (1 : ℂ)
  obtain ⟨x, hx⟩ := U.surjective (Lp.const 2 μ e)
  have he : ∀ᵐ t ∂μ, U x t = e := by rw [hx]; exact Lp.coeFn_const 2 μ _
  filter_upwards [he, h x, h.inner_eq hadj x y] with t ht ha hi
  let F := toEuclideanCLM (n := Q) (𝕜 := ℂ)
  have ha' : U (A x) t = F (M t) (U x t) := WithLp.ofLp_injective 2 ha
  rw [ha', ht, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, star_eq_conjTranspose, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, map_one, one_mul, one_mul] at hi
  exact hi.symm

omit [DecidableEq Q] in
/-- The matrices `M t` are determined by `A` up to a null set of `t`. -/
theorem unique {N : T → Matrix Q Q ℂ} (hN : IsMatrixMultiplier U A N) : M =ᵐ[μ] N := by
  classical
  suffices he : ∀ᵐ t ∂μ, ∀ j, (M t).col j = (N t).col j from
    he.mono fun _ ht ↦ Matrix.ext fun i j ↦ congrFun (ht j) i
  refine ae_all_iff.2 fun j ↦ ?_
  let e := EuclideanSpace.single j (1 : ℂ)
  obtain ⟨x, hx⟩ := U.surjective (Lp.const 2 μ e)
  have he : ∀ᵐ t ∂μ, U x t = e := by rw [hx]; exact Lp.coeFn_const 2 μ _
  filter_upwards [he, h x, hN x] with t ht ha hn
  rw [ht] at ha hn
  rw [← mulVec_single_one, ← mulVec_single_one (N t)]
  exact ha.symm.trans hn

omit [DecidableEq Q] in
/-- If `⟪A x, y⟫ = ⟪x, A y⟫` for all `x` and `y`, then `M t` is Hermitian for almost every `t`. -/
theorem hermitian (hsym : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) :
    ∀ᵐ t ∂μ, (M t).IsHermitian := (h.dual hsym).unique h

/-- If `A` is surjective, then `M t` is invertible for almost every `t`. -/
theorem isUnit_det (hA : Function.Surjective A) : ∀ᵐ t ∂μ, IsUnit (M t).det := by
  have he (j : Q) : ∃ x, ∀ᵐ t ∂μ, M t *ᵥ (U x t).ofLp = Pi.single j 1 := by
    let e := EuclideanSpace.single j (1 : ℂ)
    obtain ⟨x, hx⟩ := (U.surjective.comp hA) (Lp.const 2 μ e)
    have he : ∀ᵐ t ∂μ, U (A x) t = e := by
      rw [show U (A x) = _ from hx]
      exact Lp.coeFn_const 2 μ _
    refine ⟨x, ?_⟩
    filter_upwards [he, h x] with t ht ha
    exact ha.symm.trans (congrArg WithLp.ofLp ht)
  choose x hx using he
  filter_upwards [ae_all_iff.2 hx] with t ht
  let N : Matrix Q Q ℂ := Matrix.of fun i j ↦ U (x j) t i
  have he : M t * N = 1 := by
    ext i j
    change (M t *ᵥ (U (x j) t).ofLp) i = _
    rw [ht, Pi.single_apply, Matrix.one_apply]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hd)

omit h [IsFiniteMeasure μ] [DecidableEq Q] in
private theorem integral_norm_sq (x : Lp (EuclideanSpace ℂ Q) 2 μ)
    {s : Set T} (hs : MeasurableSet s) {y : Lp (EuclideanSpace ℂ Q) 2 μ}
    (hy : y =ᵐ[μ] s.indicator x) : ∫ t in s, ‖x t‖ ^ 2 ∂μ = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [hy] with t ht
  by_cases ht' : t ∈ s <;> simp [ht, ht']

omit [IsFiniteMeasure μ] [DecidableEq Q] in
private theorem norm_le {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ x, ‖A x‖ ≤ δ * ‖x‖) (x : H) :
    ∀ᵐ t ∂μ, ‖U (A x) t‖ ≤ δ * ‖U x t‖ := by
  suffices he : (fun t ↦ ‖U (A x) t‖ ^ 2) ≤ᵐ[μ] fun t ↦ δ ^ 2 * ‖U x t‖ ^ 2 by
    filter_upwards [he] with t ht
    exact le_of_sq_le_sq (by rwa [mul_pow]) (mul_nonneg hδ (norm_nonneg _))
  refine ae_le_of_forall_setIntegral_le (Lp.memLp _).norm.integrable_sq
    ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
  intro s hs _
  obtain ⟨y, hy, hay⟩ := h.localize x hs
  rw [integral_const_mul, integral_norm_sq _ hs hay, integral_norm_sq _ hs hy, U.norm_map,
    U.norm_map, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA y) 2

/-- If `‖A x‖ ≤ δ ‖x‖` for all `x`, with `δ ≥ 0`, then the operator norm of `M t` on the Euclidean
space is at most `δ` for almost every `t`. -/
theorem opNorm_le {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ x, ‖A x‖ ≤ δ * ‖x‖) :
    ∀ᵐ t ∂μ, ‖toEuclideanCLM (n := Q) (𝕜 := ℂ) (M t)‖ ≤ δ := by
  let d := denseSeq (EuclideanSpace ℂ Q)
  let F := fun t ↦ toEuclideanCLM (n := Q) (𝕜 := ℂ) (M t)
  have hd : ∀ᵐ t ∂μ, ∀ n, ‖F t (d n)‖ ≤ δ * ‖d n‖ := by
    refine ae_all_iff.2 fun n ↦ ?_
    obtain ⟨x, hx⟩ := U.surjective (Lp.const 2 μ (d n))
    have he : ∀ᵐ t ∂μ, U x t = d n := by rw [hx]; exact Lp.coeFn_const 2 μ _
    filter_upwards [he, h x, h.norm_le hδ hA x] with t ht ha hn
    have ha' : U (A x) t = F t (U x t) := by
      apply WithLp.ofLp_injective
      exact ha
    rwa [ha', ht] at hn
  filter_upwards [hd] with t ht
  refine (F t).opNorm_le_bound hδ fun x ↦ (denseRange_denseSeq _).induction_on x ?_ ht
  exact isClosed_le (F t).continuous.norm (continuous_const.mul continuous_norm)

end IsMatrixMultiplier

end ManyBody

end
