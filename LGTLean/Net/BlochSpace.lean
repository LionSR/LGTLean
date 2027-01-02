/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Fourier basis of `L²` functions on a torus with values in `ℂ^Q`

Let `Q` be a finite set of internal labels. The square-summable functions on `ℤ^D × Q` are
identified with `L²` of the torus `(ℝ/ℤ)^D` with values in `ℂ^Q`, where a point `t` of the torus
corresponds to the momentum `2π t`. The vector at the site `n` with the label `q` corresponds to the
function `t ↦ e^{-2πi n·t} e_q`. This file proves that these functions form a Hilbert basis.

It also contains a density argument: if two bounded linear maps `F, G` into `L²` satisfy
`(G x)(t) = M(t) (F x)(t)` almost everywhere for `x` in a set with dense span, where each `M(t)` is
a continuous linear map, then this holds for all `x`. No bound or measurability of `t ↦ M(t)` is
assumed.

## Main definitions

* `ManyBody.BlochSpace D Q`: the space `L²((ℝ/ℤ)^D; ℂ^Q)` for the normalized Haar measure
  `ManyBody.momentumMeasure D`.
* `ManyBody.BlochSpace.wave`, `ManyBody.BlochSpace.basis`: the functions `e^{-2πi n·t} e_q`, and the
  Hilbert basis that they form.

## Main results

* `ManyBody.BlochSpace.ae_eq_tsum`: pointwise convergence of an absolutely summable Fourier series.
* `ManyBody.ae_mul_of_total`: the density argument.
-/

open Filter MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

/-- The Haar probability measure on the torus `(ℝ/ℤ)^D`. -/
abbrev momentumMeasure (D : ℕ) : Measure (UnitAddTorus (Fin D)) :=
  Measure.pi (fun _ : Fin D ↦ AddCircle.haarAddCircle)

/-- The Hilbert space `L²((ℝ/ℤ)^D; ℂ^Q)` with the normalized Haar measure. -/
abbrev BlochSpace (D : ℕ) (Q : Type*) [Fintype Q] :=
  Lp (EuclideanSpace ℂ Q) 2 (momentumMeasure D)

namespace BlochSpace

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The function `t ↦ e^{-2πi n·t} e_q` for `p = (n, q)`, which represents the unit vector at the
site `n` with the internal label `q`. -/
def wave (p : (Fin D → ℤ) × Q) : BlochSpace D Q :=
  (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single p.2 (1 : ℂ))).compLp
    (mFourierLp 2 (-p.1))

/-- The element `wave p` of `L²` is almost everywhere the function `t ↦ e^{-2πi n·t} e_q`,
`p = (n, q)`. -/
theorem wave_ae (p : (Fin D → ℤ) × Q) :
    ∀ᵐ t ∂momentumMeasure D, wave p t = mFourier (-p.1) t • EuclideanSpace.single p.2 (1 : ℂ) := by
  unfold wave
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single p.2 (1 : ℂ)))
    (mFourierLp 2 (-p.1)), coeFn_mFourierLp 2 (-p.1)] with t ht ht'
  rw [ht, ht', ContinuousLinearMap.toSpanSingleton_apply]

private theorem inner_wave (p : (Fin D → ℤ) × Q) (f : BlochSpace D Q) :
    ⟪wave p, f⟫_ℂ =
      ⟪mFourierLp 2 (-p.1), (EuclideanSpace.proj (𝕜 := ℂ) p.2).compLp f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wave_ae p, coeFn_mFourierLp 2 (-p.1),
    (EuclideanSpace.proj (𝕜 := ℂ) p.2).coeFn_compLp f] with t ht ht' hf
  rw [ht, ht', hf, inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    RCLike.inner_apply, mul_comm]
  rfl

private theorem proj_wave (q : Q) (p : (Fin D → ℤ) × Q) :
    (EuclideanSpace.proj (𝕜 := ℂ) q).compLp (wave p) =
      if q = p.2 then mFourierLp 2 (-p.1) else 0 := by
  apply Lp.ext
  filter_upwards [wave_ae p, coeFn_mFourierLp 2 (-p.1),
    (EuclideanSpace.proj (𝕜 := ℂ) q).coeFn_compLp (wave p), Lp.coeFn_zero ℂ 2
      (momentumMeasure D)] with t ht ht' hf h₀
  rw [hf, ht]
  change (mFourier (-p.1) t • EuclideanSpace.single p.2 (1 : ℂ)) q = _
  by_cases h : q = p.2
  · rw [ite_eq_left h, ht']
    simp [h]
  · rw [ite_eq_right h, h₀]
    simp [h, EuclideanSpace.single]

/-- The functions `e^{-2πi n·t} e_q`, for `n ∈ ℤ^D` and `q ∈ Q`, are orthonormal. -/
theorem orthonormal_wave : Orthonormal ℂ (wave (D := D) (Q := Q)) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_wave, proj_wave]
  by_cases h : p.2 = q.2
  · rw [ite_eq_left h, orthonormal_iff_ite.1 orthonormal_mFourier]
    simp [Prod.ext_iff, h]
  · simp [h, Prod.ext_iff]

private theorem orthogonal_wave :
    (Submodule.span ℂ (Set.range (wave (D := D) (Q := Q))))ᗮ = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  have h₁ : ∀ q : Q, (EuclideanSpace.proj (𝕜 := ℂ) q).compLp f = 0 := by
    intro q
    apply mFourierBasis.repr.injective
    rw [map_zero]
    ext x
    rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
    have h := (Submodule.mem_orthogonal _ _).1 hf _
      (Submodule.subset_span (Set.mem_range_self (-x, q)))
    rw [inner_wave] at h
    simpa only [neg_neg, lp.coeFn_zero, Pi.zero_apply] using h
  change f = 0
  apply Lp.ext
  have hp : ∀ᵐ t ∂momentumMeasure D, ∀ q, (f t) q = 0 := by
    refine ae_all_iff.2 fun q ↦ ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) q).coeFn_compLp f,
      Lp.coeFn_zero ℂ 2 (momentumMeasure D)] with t ht ht'
    rw [h₁, ht'] at ht
    exact ht.symm
  filter_upwards [hp, Lp.coeFn_zero (EuclideanSpace ℂ Q) 2
    (momentumMeasure D)] with t ht ht'
  rw [ht']
  ext q
  exact ht q

/-- The Hilbert basis of `L²((ℝ/ℤ)^D; ℂ^Q)` of the functions `e^{-2πi n·t} e_q`, indexed by
`(n, q)`. -/
def basis : HilbertBasis ((Fin D → ℤ) × Q) ℂ (BlochSpace D Q) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_wave orthogonal_wave

@[simp] theorem basis_apply (p : (Fin D → ℤ) × Q) : basis p = wave p := by
  simp [basis]

/-- If the Fourier coefficients `s n` of the component `r` of `u` are absolutely summable, then
`u t r = ∑ n, e^{2πi n·t} s n` for almost every `t`. -/
theorem ae_eq_tsum (u : BlochSpace D Q) (r : Q) {s : (Fin D → ℤ) → ℂ}
    (hs : Summable s) (hc : ∀ n, ⟪wave (-n, r), u⟫_ℂ = s n) :
    ∀ᵐ t ∂momentumMeasure D, u t r = ∑' n, mFourier n t * s n := by
  let f := (EuclideanSpace.proj (𝕜 := ℂ) r).compLp u
  have he (n) : mFourierBasis.repr f n = s n := by
    rw [← hc, inner_wave, HilbertBasis.repr_apply_apply, coe_mFourierBasis, neg_neg]
  have hsum : Summable fun n ↦ s n • mFourier n := by
    refine Summable.of_norm_bounded hs.norm fun n ↦ ?_
    rw [norm_smul, mFourier_norm, mul_one]
  let F := ∑' n, s n • mFourier n
  let J : C(UnitAddTorus (Fin D), ℂ) →L[ℂ] Lp ℂ 2 (momentumMeasure D) :=
    ContinuousMap.toLp 2 (momentumMeasure D) ℂ
  have hF : J F = f := by
    have h₁ := hsum.hasSum.mapL J
    simp only [map_smul] at h₁
    have h₂ := mFourierBasis.hasSum_repr f
    simp only [he, coe_mFourierBasis] at h₂
    exact h₁.unique h₂
  have he' : f =ᵐ[momentumMeasure D] F := by
    rw [← hF]
    exact ContinuousMap.coeFn_toLp (momentumMeasure D) F
  filter_upwards [he', (EuclideanSpace.proj (𝕜 := ℂ) r).coeFn_compLp u] with t ht hq
  change f t = u t r at hq
  rw [← hq, ht]
  have h₀ := hsum.hasSum.mapL (ContinuousMap.evalCLM ℂ t)
  exact (h₀.congr_fun (fun _ ↦ mul_comm _ _)).tsum_eq.symm

end BlochSpace

/-- Let `F` and `G` be bounded linear maps from `H` to `L²(μ; E)`, let `M t` be a continuous linear
map of `E` for every `t`, and let the span of the vectors `g j` be dense. If
`(G (g j)) t = M t ((F (g j)) t)` for almost every `t`, for every `j`, then
`(G x) t = M t ((F x) t)` for almost every `t`, for every `x ∈ H`. -/
theorem ae_mul_of_total {H J T E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace T] {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : J → H} (hd : (Submodule.span ℂ (Set.range g)).topologicalClosure = ⊤)
    (F G : H →L[ℂ] Lp E 2 μ) (M : T → E →L[ℂ] E)
    (h : ∀ j, ∀ᵐ t ∂μ, G (g j) t = M t (F (g j) t))
    (x : H) : ∀ᵐ t ∂μ, G x t = M t (F x t) := by
  have hs : ∀ x ∈ Submodule.span ℂ (Set.range g), ∀ᵐ t ∂μ, G x t = M t (F x t) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact h j
    | zero =>
      rw [map_zero, map_zero]
      filter_upwards [Lp.coeFn_zero E 2 μ] with t ht
      rw [ht, Pi.zero_apply, map_zero]
    | add y z _ _ hy hz =>
      rw [map_add, map_add]
      filter_upwards [Lp.coeFn_add (G y) (G z), Lp.coeFn_add (F y) (F z), hy, hz]
        with t hG hF hy hz
      rw [hG, hF, Pi.add_apply, Pi.add_apply, map_add, hy, hz]
    | smul a y _ hy =>
      rw [map_smul, map_smul]
      filter_upwards [Lp.coeFn_smul a (G y), Lp.coeFn_smul a (F y), hy] with t hG hF hy
      rw [hG, hF, Pi.smul_apply, Pi.smul_apply, map_smul, hy]
  have hx : x ∈ (Submodule.span ℂ (Set.range g)).topologicalClosure := hd ▸ Submodule.mem_top
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨φ, hφ, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.continuous.tendsto x).comp ht)).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((G.continuous.tendsto x).comp ht).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have h₃ : ∀ᵐ t ∂μ, ∀ n, G (u n) t = M t (F (u n) t) :=
    ae_all_iff.2 fun n ↦ hs (u n) (hu n)
  filter_upwards [h₁, h₂, h₃] with t hF hG he
  exact tendsto_nhds_unique hG ((((M t).continuous.tendsto _).comp
    (hF.comp hψ.tendsto_atTop)).congr
      fun n ↦ (he (φ (ψ n))).symm)

end ManyBody

end
