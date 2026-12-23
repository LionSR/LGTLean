/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactRegularRep
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Convolution on a compact group and its right invariant finite-dimensional subspaces

This file proves the analytic step of the Peter–Weyl theorem for an arbitrary compact group `G`
with Haar measure `μ` of total mass one: **the matrix coefficients of the finite-dimensional right
invariant subspaces of `L²(G)` span a dense subspace**. Precisely, let `M` be a subspace of `L²(G)`
that contains the class of the continuous function `h ↦ ⟨u, ρ_h v⟩` for all `u`, `v` in a
finite-dimensional right invariant subspace of `L²(G)`; then only zero is orthogonal to `M`
(`LGT.CompactGroup.orthogonal_eq_bot_of_forall`).

## Proof

For a continuous function `ψ` on `G` the convolution
`(T f)(x) = ∫ conj ψ(y x⁻¹) f(y) dμ(y) = ⟨ρ_{x⁻¹} ψ, f⟩` maps `L²(G)` into the continuous functions
(`LGT.CompactGroup.convolution`). It is a compact operator, by the Arzelà–Ascoli theorem, since the
functions `T f`, `‖f‖ ≤ 1`, are bounded and equicontinuous; it commutes with the right
translations; and it is self-adjoint when `ψ(y⁻¹) = conj ψ(y)`, by Fubini's theorem for continuous
functions. By the spectral theorem its eigenspaces `V_λ`, `λ ≠ 0`, are finite-dimensional; they are
right invariant, and `v ∈ V_λ` is the class of the continuous function
`h ↦ λ⁻¹ (T v)(h) = λ⁻¹ (T ρ_h v)(1) = Σ_i λ⁻¹ (T e_i)(1) ⟨e_i, ρ_h v⟩`, with `e_i` an orthonormal
basis of `V_λ`. Hence a function `f` orthogonal to `M` is orthogonal to every `V_λ`, and `T f = 0`;
at `x = 1` this says `⟨ψ, f⟩ = 0`. Every continuous function is a combination of two functions `ψ`
with `ψ(y⁻¹) = conj ψ(y)`, so `f` is orthogonal to all continuous functions and vanishes.

No countability or separability is assumed: the Haar measure of a compact group is regular, and
Fubini's theorem is used for continuous functions only.

This file mentions no gauge theory; it belongs in QICLean or Mathlib.

## Main definitions

* `LGT.CompactGroup.innerMap` — the operator `f ↦ (x ↦ ⟨Φ x, f⟩)` of a continuous family of vectors.
* `LGT.CompactGroup.convolution` — the convolution by a continuous function.

## Main results

* `LGT.CompactGroup.isCompactOperator_innerMap` — compactness.
* `LGT.CompactGroup.convolution_rightRegular`, `LGT.CompactGroup.isSymmetric_convolutionL2`.
* `LGT.CompactGroup.orthogonal_eq_bot_of_forall` — the density criterion.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 76–101, where the two bases of the link space of
  a compact Lie group are quoted.
* F. Peter, H. Weyl, Math. Ann. 97 (1927), 737–755.
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace CompactGroup

/-! ### Operators given by a continuous family of vectors -/

section InnerMap

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The operator `f ↦ (x ↦ ⟨Φ x, f⟩)` from a Hilbert space `E` to the continuous functions on a
compact space `X`, for a continuous map `Φ : X → E`. -/
def innerMap (Φ : C(X, E)) : E →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun x ↦ inner ℂ (Φ x) f, by fun_prop⟩
      map_add' f g := by
        ext x
        simp [inner_add_right]
      map_smul' z f := by
        ext x
        simp [inner_smul_right] } ‖Φ‖ fun f ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦
      (norm_inner_le_norm _ _).trans (by gcongr; exact Φ.norm_coe_le_norm x)

/-- The operator `LGT.CompactGroup.innerMap`, by definition. -/
@[simp]
theorem innerMap_apply (Φ : C(X, E)) (f : E) (x : X) : innerMap Φ f x = inner ℂ (Φ x) f :=
  rfl

/-- **The operator `f ↦ (x ↦ ⟨Φ x, f⟩)` is compact**, by the Arzelà–Ascoli theorem: on the unit ball
the functions are bounded by `‖Φ‖`, and equicontinuous since
`|⟨Φ x, f⟩ - ⟨Φ y, f⟩| ≤ ‖Φ x - Φ y‖`. -/
theorem isCompactOperator_innerMap (Φ : C(X, E)) : IsCompactOperator (innerMap Φ) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℂ
  have hball : ∀ f ∈ Metric.ball (0 : E) 1, ‖f‖ ≤ 1 := fun f hf ↦ (mem_ball_zero_iff.1 hf).le
  have hK : IsCompact (closure (e '' (innerMap Φ '' Metric.ball 0 1))) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖Φ‖)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      change ‖(inner ℂ (Φ x) f : ℂ)‖ ≤ _
      calc _ ≤ ‖Φ x‖ * ‖f‖ := norm_inner_le_norm _ _
        _ ≤ ‖Φ‖ * 1 := by
          gcongr
          exacts [Φ.norm_coe_le_norm x, hball f hf]
        _ = ‖Φ‖ := mul_one _
    · intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.continuousAt_iff'.1 Φ.continuous.continuousAt ε hε] with y hy
      rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩⟩
      change dist (inner ℂ (Φ x) f : ℂ) (inner ℂ (Φ y) f) < ε
      rw [dist_eq_norm, ← inner_sub_left]
      calc _ ≤ ‖Φ x - Φ y‖ * ‖f‖ := norm_inner_le_norm _ _
        _ ≤ ‖Φ x - Φ y‖ * 1 := by
          gcongr
          exact hball f hf
        _ < ε := by rwa [mul_one, ← dist_eq_norm, dist_comm]
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (innerMap Φ).toLinearMap one_pos).2 ?_
  have h := hK.image e.symm.continuous
  have h2 : e.symm '' closure (e '' (innerMap Φ '' Metric.ball 0 1)) =
      closure (innerMap Φ '' Metric.ball 0 1) := by
    have hs : e.symm '' (e '' (innerMap Φ '' Metric.ball 0 1)) = innerMap Φ '' Metric.ball 0 1 := by
      rw [← Set.image_comp, show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Set.image_id]
    exact (e.symm.toHomeomorph.image_closure _).trans (congrArg closure hs)
  exact h2 ▸ h

end InnerMap

/-! ### The convolution -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- **The convolution** `(T f)(x) = ⟨ρ_{x⁻¹} ψ, f⟩ = ∫ conj ψ(y x⁻¹) f(y) dμ(y)` of `f ∈ L²(G)` with
a continuous function `ψ`, a continuous function on `G`. -/
def convolution (ψ : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] C(G, ℂ) :=
  innerMap ⟨fun x ↦ rightRegular μ x⁻¹ (ContinuousMap.toLp 2 μ ℂ ψ),
    (continuous_rightRegular_apply μ _).comp continuous_inv⟩

/-- The convolution as an inner product, by definition. -/
theorem convolution_apply (ψ : C(G, ℂ)) (f : Lp ℂ 2 μ) (x : G) :
    convolution μ ψ f x = inner ℂ (rightRegular μ x⁻¹ (ContinuousMap.toLp 2 μ ℂ ψ)) f :=
  rfl

/-- **The convolution commutes with the right translations**: `(T ρ_h f)(x) = (T f)(x h)`. -/
theorem convolution_rightRegular (ψ : C(G, ℂ)) (f : Lp ℂ 2 μ) (h x : G) :
    convolution μ ψ (rightRegular μ h f) x = convolution μ ψ f (x * h) := by
  have hx : x⁻¹ = h * (x * h)⁻¹ := by group
  rw [convolution_apply, convolution_apply, hx, map_mul]
  exact (rightRegular μ h).inner_map_map _ _

/-- The convolution of a continuous function as an integral. -/
theorem convolution_toLp (ψ f : C(G, ℂ)) (x : G) :
    convolution μ ψ (ContinuousMap.toLp 2 μ ℂ f) x = ∫ y, f y * conj (ψ (y * x⁻¹)) ∂μ := by
  rw [convolution_apply, rightRegular_toLp, ContinuousMap.inner_toLp]
  rfl

/-- The convolution as an operator on `L²(G)`. -/
def convolutionL2 (ψ : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (convolution μ ψ)

/-- The convolution on `L²(G)` is the class of the convolution. -/
theorem convolutionL2_apply (ψ : C(G, ℂ)) (f : Lp ℂ 2 μ) :
    convolutionL2 μ ψ f = ContinuousMap.toLp 2 μ ℂ (convolution μ ψ f) :=
  rfl

/-- **The convolution by a continuous function is a compact operator on `L²(G)`.** -/
theorem isCompactOperator_convolutionL2 (ψ : C(G, ℂ)) :
    IsCompactOperator (convolutionL2 μ ψ) :=
  (isCompactOperator_innerMap _).clm_comp (ContinuousMap.toLp 2 μ ℂ)

/-- The convolution on `L²(G)` commutes with the right regular representation. -/
theorem convolutionL2_rightRegular (ψ : C(G, ℂ)) (f : Lp ℂ 2 μ) (h : G) :
    convolutionL2 μ ψ (rightRegular μ h f) = rightRegular μ h (convolutionL2 μ ψ f) := by
  rw [convolutionL2_apply, convolutionL2_apply, rightRegular_toLp]
  congr 1
  ext x
  exact convolution_rightRegular μ ψ f h x

/-- **The convolution by `ψ` with `ψ(y⁻¹) = conj ψ(y)` is self-adjoint**, by Fubini's theorem for
continuous functions. -/
theorem isSymmetric_convolutionL2 {ψ : C(G, ℂ)} (hψ : ∀ y, ψ y⁻¹ = conj (ψ y)) :
    (convolutionL2 μ ψ).IsSymmetric := by
  intro f h
  change inner ℂ (convolutionL2 μ ψ f) h = inner ℂ f (convolutionL2 μ ψ h)
  refine (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.ofNat_ne_top).induction_on₂
    (p := fun f h ↦ inner ℂ (convolutionL2 μ ψ f) h = inner ℂ f (convolutionL2 μ ψ h))
    ?_ (fun f h ↦ ?_) f h
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [convolutionL2_apply, convolutionL2_apply, ContinuousMap.inner_toLp,
      ContinuousMap.inner_toLp]
    simp only [convolution_toLp, ← integral_conj, ← integral_const_mul, ← integral_mul_const,
      map_mul, Complex.conj_conj]
    rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hxy : ψ (y * x⁻¹) = conj (ψ (x * y⁻¹)) := by
      rw [← hψ]
      congr 1
      group
    simp only [hxy]
    ring

/-! ### The eigenspaces -/

/-- **An eigenvector of the convolution is a combination of matrix coefficients of its
eigenspace**: for `T v = z v`, `z ≠ 0`, and an orthonormal basis `e_i` of the eigenspace `V`,
`v` is the class of every continuous function `F` with
`F(h) = Σ_i z⁻¹ (T e_i)(1) ⟨e_i, ρ_h v⟩`, since
`v(h) = z⁻¹ (T v)(h) = z⁻¹ (T ρ_h v)(1)`. -/
theorem eq_toLp_of_mem_eigenspace {ψ : C(G, ℂ)} {z : ℂ} (hz : z ≠ 0) {v : Lp ℂ 2 μ}
    (hv : convolutionL2 μ ψ v = z • v) {V : Submodule ℂ (Lp ℂ 2 μ)} {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℂ V) (hV : ∀ h, rightRegular μ h v ∈ V) {F : C(G, ℂ)}
    (hF : ∀ h, F h = ∑ i, z⁻¹ * convolution μ ψ (e i) 1 * inner ℂ (e i : Lp ℂ 2 μ)
      (rightRegular μ h v)) : v = ContinuousMap.toLp 2 μ ℂ F := by
  have hF' : F = z⁻¹ • convolution μ ψ v := by
    ext h
    have hexp : rightRegular μ h v =
        ∑ i, inner ℂ (e i : Lp ℂ 2 μ) (rightRegular μ h v) • (e i : Lp ℂ 2 μ) := by
      have h1 := congrArg (Submodule.subtype V) (e.sum_repr' ⟨_, hV h⟩)
      rw [map_sum] at h1
      exact h1.symm
    have h1 : convolution μ ψ v h = convolution μ ψ (rightRegular μ h v) 1 := by
      rw [convolution_rightRegular, one_mul]
    rw [hF, ContinuousMap.smul_apply, h1]
    conv_rhs => rw [hexp]
    simp only [map_sum, map_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hF', map_smul, ← convolutionL2_apply, hv, inv_smul_smul₀ hz]

/-- **The density criterion.** Let `M` be a subspace of `L²(G)` such that, for every
finite-dimensional right invariant subspace `V` of `L²(G)` and all `u, v ∈ V`, the matrix
coefficient `F(h) = ⟨u, ρ_h v⟩` is continuous and has its class in `M`. Then only zero is orthogonal
to `M`. This is the analytic half of the Peter–Weyl theorem. -/
theorem orthogonal_eq_bot_of_forall (M : Submodule ℂ (Lp ℂ 2 μ))
    (hM : ∀ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V →
      (∀ h, ∀ v ∈ V, rightRegular μ h v ∈ V) → ∀ u ∈ V, ∀ v ∈ V, ∃ F : C(G, ℂ),
        ContinuousMap.toLp 2 μ ℂ F ∈ M ∧ ∀ h, F h = inner ℂ u (rightRegular μ h v)) :
    Mᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  -- the convolutions by symmetric functions annihilate `f`
  have hsym : ∀ ψ : C(G, ℂ), (∀ y, ψ y⁻¹ = conj (ψ y)) →
      inner ℂ (ContinuousMap.toLp 2 μ ℂ ψ) f = 0 := by
    intro ψ hψ
    set T := convolutionL2 μ ψ with hT
    have hTc : IsCompactOperator T := isCompactOperator_convolutionL2 μ ψ
    have hTs : T.IsSymmetric := isSymmetric_convolutionL2 μ hψ
    have heig : ∀ z : ℂ, z ≠ 0 → Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 μ)) z ≤ M := by
      intro z hz v hv
      set V := Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 μ)) z
      have hfin : FiniteDimensional ℂ V :=
        ContinuousLinearMap.finite_dimensional_eigenspace hTc z hz
      have hinv : ∀ h, ∀ v ∈ V, rightRegular μ h v ∈ V := by
        intro h v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        change convolutionL2 μ ψ v = z • v at hv
        change convolutionL2 μ ψ _ = z • _
        rw [convolutionL2_rightRegular, hv, map_smul]
      let e := stdOrthonormalBasis ℂ V
      choose F hFM hF using fun i ↦ hM V hfin hinv (e i) (e i).2 v hv
      have hv' : v = ContinuousMap.toLp 2 μ ℂ
          (∑ i, (z⁻¹ * convolution μ ψ (e i) 1) • F i) := by
        refine eq_toLp_of_mem_eigenspace μ (ψ := ψ) hz (Module.End.mem_eigenspace_iff.1 hv) e
          (fun h ↦ hinv h v hv) fun h ↦ ?_
        simp [hF]
      rw [hv', map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hFM i)
    have hTf : T f = 0 := by
      have h : T f ∈ (⨆ z, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 μ)) z)ᗮ := by
        rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
        intro z
        rw [Submodule.mem_orthogonal]
        intro v hv
        have h1 : inner ℂ v (T f) = inner ℂ (T v) f := (hTs v f).symm
        have h2 : T v = z • v := Module.End.mem_eigenspace_iff.1 hv
        rw [h1, h2, inner_smul_left]
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        · rw [(Submodule.mem_orthogonal M f).1 hf v (heig z hz hv), mul_zero]
      rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs] at h
      exact (Submodule.mem_bot ℂ).1 h
    have h0 : convolution μ ψ f = 0 :=
      ContinuousMap.toLp_injective μ (𝕜 := ℂ) (p := 2) (by rw [map_zero]; exact hTf)
    have h1 := congrArg (fun F : C(G, ℂ) ↦ F 1) h0
    simpa [convolution_apply] using h1
  -- every continuous function is a combination of two symmetric ones
  have hall : ∀ ψ : C(G, ℂ), inner ℂ (ContinuousMap.toLp 2 μ ℂ ψ) f = 0 := by
    intro ψ
    let ψ' : C(G, ℂ) := ⟨fun y ↦ conj (ψ y⁻¹), by fun_prop⟩
    have h1 := hsym (ψ + ψ') fun y ↦ by simp [ψ', add_comm]
    have h2 := hsym (Complex.I • (ψ - ψ')) fun y ↦ by simp [ψ']; ring
    rw [map_smul, inner_smul_left, map_sub, inner_sub_left] at h2
    rw [map_add, inner_add_left] at h1
    have hI : conj Complex.I ≠ 0 := by simp
    have h3 := (mul_eq_zero.1 h2).resolve_left hI
    linear_combination (h1 + h3) / 2
  have hd := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.ofNat_ne_top
  exact (Submodule.mem_bot ℂ).2
    (hd.eq_zero_of_inner_right (𝕜 := ℂ) hall)

end CompactGroup

end LGT

end
