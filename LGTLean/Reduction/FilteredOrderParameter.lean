/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilterTail
import LGTLean.Net.FilteredFlow
import LGTLean.Reduction.CoarseHeight
import LGTLean.Reduction.ConfigClusteringOn
import LGTLean.Reduction.DegenerateGroundSpace
import LGTLean.Reduction.InfiniteVolume

/-!
# The filtered order parameter of an unbounded Hamiltonian

Let `H = d + T` on `ℓ²(X)`, with a function `d` that may be unbounded and a bounded self-adjoint
`T`, have a gap `Δ` on a closed subspace `K` above finitely many nearly degenerate states `Ψ_j` with
energies in `[E₀, E₀ + δ]` (`LGT.FluxTail.IsGappedGroundSpaceOn`). For a gauge theory `K` is the
space of the gauge-invariant states. Let `W` be the span of the `Ψ_j`, `A` a bounded operator that
maps `K` to `K`, and `f` the filter of QICLean of width `s < Δ - δ`. The filtered operators are
those of `LGTLean/Net/FilteredFlow.lean`, for the evolution `e^{-itH}` of `LGTLean/Net/Leakage`,
which is the one of `LGT.propagator` (`LGT.conj_perturb_eq_heisenberg`).

* `LGT.FluxTail.IsGappedGroundSpaceOn.gap_of_forall_eq`: the gap for all vectors in the domain of
  `H`, from the gap for the finitely supported ones.
* `LGT.FluxTail.IsGappedGroundSpaceOn.filter_mem`: **`Ã = ∫ f(t) e^{itH} A e^{-itH} dt` maps `W` to
  `W`**, exactly and without a cutoff of `d`.
* `LGT.localFilter`: the filtered operator `Ã_F = ∫ f(t) e^{itH_F} A e^{-itH_F} dt` with
  `H_F = d + ∑_{k ∈ F} h_k`, for a finite set `F` of the local terms of `T`. It is a local operator
  (`LGT.localFilter_mem_region`) and has the symmetries of `A` and of the terms
  (`LGT.commute_localFilter`).
* `LGT.norm_filter_sub_localFilter_le`: **`‖Ã - Ã_F‖ ≤ ‖A‖ C e^{-c R^α}`** if `F` consists of the
  terms that are reached from the sites of `A` in fewer than `R` steps. The on-site energies `d` do
  not enter the constants, and neither does the number of the terms.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open FluxTail UniformTrotter

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-! ### The evolution as a unitary group -/

theorem isSymmetric_of_isSelfAdjoint (hT : IsSelfAdjoint T) :
    (T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT

variable (d) in
/-- The unitary group `e^{-itH}` of `H = d + T`. -/
abbrev diagonalAddFlow (hT : IsSelfAdjoint T) : UnitaryFlow ℓ²(X, ℂ) :=
  (diagonalFlow d).perturb T (isSymmetric_of_isSelfAdjoint hT)

/-- The Heisenberg picture of the unitary group is `LGT.heisenberg`. -/
theorem conj_perturb_eq_heisenberg (hT : IsSelfAdjoint T) (t : ℝ)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : (diagonalAddFlow d hT).conj t A = heisenberg d hT t A := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [UnitaryFlow.conj_apply, heisenberg_apply_apply,
    propagator_eq_perturb d hT (isSymmetric_of_isSelfAdjoint hT),
    propagator_eq_perturb d hT (isSymmetric_of_isSelfAdjoint hT)]

/-- **The generator is `d + T`** on the vectors `x` with `d x + T x` in `ℓ²(X)`. -/
theorem mem_graph_diagonalAddFlow (hT : IsSelfAdjoint T) {x y : ℓ²(X, ℂ)} :
    (x, y) ∈ (diagonalAddFlow d hT).generator.graph ↔ ∀ k, y k = d k * x k + T x k := by
  have h1 : ∀ t ψ, diagonalAddFlow d hT t ψ = propagator d hT t ψ := fun t ψ ↦
    (propagator_eq_perturb d hT (isSymmetric_of_isSelfAdjoint hT) t ψ).symm
  rw [UnitaryFlow.mem_graph_generator, UnitaryFlow.mem_generatorGraph]
  simp only [h1]
  refine ⟨fun h ↦ eq_domain_of_hasDerivAt_propagator hT h, fun h ↦ ?_⟩
  have h2 := hasDerivAt_propagator hT h 0
  rwa [propagator_zero] at h2

/-- A closed subspace that is invariant under `T` and the phases of `d` is invariant under the
evolution. -/
theorem preserves_diagonalAddFlow (hT : IsSelfAdjoint T) {K : Submodule ℂ ℓ²(X, ℂ)}
    [K.HasOrthogonalProjection] (hTK : ∀ ψ ∈ K, T ψ ∈ K) (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) :
    (diagonalAddFlow d hT).Preserves K := by
  intro t ψ hψ
  have hstar : ∀ s, star (phase d s : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = phase d (-s) := fun s ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [inner_phase_left, neg_neg]
  have h1 := map_propagator (S := K.starProjection) hT (fun s ψ ↦
      congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) (commute_starProjection_of_mapsTo (hdK s)
        (by rw [hstar]; exact hdK (-s))).eq)
    (fun ψ ↦ congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) (commute_starProjection_of_mapsTo hTK
        (by rwa [hT.star_eq])).eq) t ψ
  rw [K.starProjection_eq_self_iff.2 hψ, propagator_eq_perturb d hT
    (isSymmetric_of_isSelfAdjoint hT)] at h1
  exact K.starProjection_eq_self_iff.1 h1

/-! ### The gap on the domain of the Hamiltonian -/

namespace FluxTail

/-- The energy of the diagonal part as an inner product. -/
theorem tsum_diag_eq_inner {x v : ℓ²(X, ℂ)} (h : ∀ k, v k = d k * x k) :
    ∑' k, d k * ‖x k‖ ^ 2 = (⟪x, v⟫_ℂ).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  refine tsum_congr fun k ↦ ?_
  rw [h, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A finitely supported vector is in the domain of `d`. -/
theorem exists_diag_of_finite {z : ℓ²(X, ℂ)} (hz : (Function.support z).Finite) :
    ∃ v : ℓ²(X, ℂ), ∀ k, v k = d k * z k := by
  classical
  refine ⟨mulOp (fun k ↦ if k ∈ hz.toFinset then d k else 0) (∑ k ∈ hz.toFinset, |d k|)
    (fun k ↦ ?_) z, fun k ↦ ?_⟩
  · split_ifs with h
    · exact Finset.single_le_sum (f := fun k ↦ |d k|) (fun _ _ ↦ abs_nonneg _) h
    · rw [abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · change ((if k ∈ hz.toFinset then d k else 0 : ℝ) : ℂ) * z k = _
    split_ifs with h
    · rfl
    · have h1 : z k = 0 := by simpa using h
      rw [h1, mul_zero, mul_zero]

namespace IsGappedGroundSpaceOn

variable {J : Type*} [Finite J] {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ}
  {E₀ δ Δ : ℝ} (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) {B : ℕ → Set X}
  (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
  (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

include h hB hmono hex hBK

/-- **Finitely supported vectors dual to the low states.** -/
theorem exists_dual [DecidableEq J] : ∃ z : J → ℓ²(X, ℂ), (∀ j, z j ∈ K) ∧
    (∀ j, (Function.support (z j)).Finite) ∧ ∀ i j, ⟪Ψ i, z j⟫_ℂ = if i = j then 1 else 0 := by
  have _ := Fintype.ofFinite J
  let F : Submodule ℂ ℓ²(X, ℂ) :=
    { carrier := {y | y ∈ K ∧ (Function.support y).Finite}
      zero_mem' := ⟨K.zero_mem, by
        rw [lp.coeFn_zero, Function.support_zero]
        exact Set.finite_empty⟩
      add_mem' := fun {a b} ha hb ↦ ⟨K.add_mem ha.1 hb.1, (ha.2.union hb.2).subset
        (Function.support_add a b)⟩
      smul_mem' := fun c a ha ↦ ⟨K.smul_mem c ha.1, ha.2.subset
        (Function.support_const_smul_subset c a)⟩ }
  let L : ℓ²(X, ℂ) →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun i ↦ innerₛₗ ℂ (Ψ i)
  have hL : ∀ y i, L y i = ⟪Ψ i, y⟫_ℂ := fun _ _ ↦ rfl
  have hsurj : F.map L = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set χ := ∑ i, starRingEnd ℂ (φ (Pi.single i 1)) • Ψ i with hχ
    have h1 : ∀ y, ⟪χ, y⟫_ℂ = φ (L y) := fun y ↦ by
      rw [hχ, sum_inner, φ.pi_apply_eq_sum_univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, Complex.conj_conj, hL, smul_eq_mul, mul_comm]
      congr 2
      funext j
      rw [Pi.single_apply]
      simp only [eq_comm]
    have hχK : χ ∈ K := K.sum_mem fun i _ ↦ K.smul_mem _ (h.mem i)
    have h2 : ∀ M, ⟪χ, cut (B M) χ⟫_ℂ = 0 := fun M ↦ by
      rw [h1]
      refine hφ (Submodule.mem_map_of_mem ⟨hBK M χ hχK, (hB M).subset fun x hx ↦ ?_⟩)
      exact by_contra fun h0 ↦ hx (cut_apply_of_notMem h0 _)
    have h3 : χ = 0 := by
      have h4 := tendsto_const_nhds.inner (𝕜 := ℂ) (x := χ)
        (tendsto_cut_of_monotone hB hmono hex χ)
      simp only [h2] at h4
      exact inner_self_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h4).symm
    refine hφ0 (LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_)
    have h4 : ⟪Ψ i, χ⟫_ℂ = starRingEnd ℂ (φ (Pi.single i 1)) :=
      h.orthonormal.inner_right_fintype _ i
    rw [h3, inner_zero_right] at h4
    simpa using h4.symm
  have h5 : ∀ j, ∃ y ∈ F, L y = Pi.single j 1 := fun j ↦ by
    have h6 : (Pi.single j 1 : J → ℂ) ∈ F.map L := hsurj ▸ Submodule.mem_top
    exact h6
  choose z hzF hz using h5
  exact ⟨z, fun j ↦ (hzF j).1, fun j ↦ (hzF j).2, fun i j ↦ by rw [← hL, hz, Pi.single_apply]⟩

/-- **The gap for the vectors in the domain of the Hamiltonian.** Let `y = d x + T x` be in `ℓ²(X)`,
and let `x` lie in `K` and be orthogonal to all `Ψ_j`. Then `(E₀ + Δ) ‖x‖² ≤ ⟨x, y⟩`. -/
theorem gap_of_forall_eq {x y : ℓ²(X, ℂ)} (hy : ∀ k, y k = d k * x k + T x k) (hx : x ∈ K)
    (hxΨ : ∀ j, ⟪Ψ j, x⟫_ℂ = 0) : (E₀ + Δ) * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  classical
  have _ := Fintype.ofFinite J
  obtain ⟨z, hzK, hzfin, hz⟩ := h.exists_dual hB hmono hex hBK
  choose η hη using fun j ↦ exists_diag_of_finite (d := d) (hzfin j)
  set ρ := y - T x with hρ
  have hρx : ∀ k, ρ k = d k * x k := fun k ↦ by
    change y k - T x k = _
    rw [hy, add_sub_cancel_right]
  set c : ℕ → J → ℂ := fun M j ↦ ⟪Ψ j, cut (B M) x⟫_ℂ with hc
  have hxlim := tendsto_cut_of_monotone hB hmono hex x
  have hρlim := tendsto_cut_of_monotone hB hmono hex ρ
  have hclim : ∀ j, Tendsto (fun M ↦ c M j) atTop (𝓝 0) := fun j ↦ by
    have h1 := tendsto_const_nhds.inner (𝕜 := ℂ) (x := Ψ j) hxlim
    rwa [hxΨ j] at h1
  set u : ℕ → ℓ²(X, ℂ) := fun M ↦ cut (B M) x - ∑ j, c M j • z j with hu
  set v : ℕ → ℓ²(X, ℂ) := fun M ↦ cut (B M) ρ - ∑ j, c M j • η j with hv
  have hulim : Tendsto u atTop (𝓝 x) := by
    have h1 := hxlim.sub (tendsto_finsetSum Finset.univ fun j _ ↦ (hclim j).smul_const (z j))
    simpa using h1
  have hvlim : Tendsto v atTop (𝓝 ρ) := by
    have h1 := hρlim.sub (tendsto_finsetSum Finset.univ fun j _ ↦ (hclim j).smul_const (η j))
    simpa using h1
  have huv : ∀ M k, v M k = d k * u M k := fun M k ↦ by
    simp only [hu, hv, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, hη, mul_sub, Finset.mul_sum]
    congr 1
    · by_cases hk : k ∈ B M
      · rw [cut_apply_of_mem hk, cut_apply_of_mem hk, hρx]
      · rw [cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∀ M, (E₀ + Δ) * ‖u M‖ ^ 2 ≤ (⟪u M, v M⟫_ℂ).re + (⟪u M, T (u M)⟫_ℂ).re := fun M ↦ by
    rw [← tsum_diag_eq_inner (huv M)]
    refine h.gap (u M) (K.sub_mem (hBK M x hx) (K.sum_mem fun j _ ↦ K.smul_mem _ (hzK j))) ?_ ?_
    · refine ((hB M).union (Set.finite_iUnion hzfin)).subset fun k hk ↦ ?_
      by_contra h0
      rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h0
      refine hk ?_
      simp only [hu, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
        Pi.smul_apply, cut_apply_of_notMem h0.1, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [Function.notMem_support.1 (h0.2 j), smul_zero]
    · intro i
      simp only [hu, inner_sub_right, inner_sum, inner_smul_right, hz]
      simp [hc]
  have h2 := le_of_tendsto_of_tendsto' ((hulim.norm.pow 2).const_mul (E₀ + Δ))
    (((Complex.continuous_re.tendsto _).comp (hulim.inner hvlim)).add
      ((Complex.continuous_re.tendsto _).comp (hulim.inner ((T.continuous.tendsto _).comp hulim))))
    h1
  refine h2.trans (le_of_eq ?_)
  rw [← Complex.add_re, ← inner_add_right, hρ, sub_add_cancel]

/-- **A filtered vector is a low state**, exactly and without a cutoff of the unbounded part `d` of
the Hamiltonian: `∫ f(t) e^{it(H - E₁)} b dt` is in the span of the `Ψ_j` for every `b` in `K`, if
the width `s` of the filter satisfies `E₁ + s < E₀ + Δ`. The hypotheses on `K` say that it is closed
and invariant under `T`, the phases of `d` and the restrictions to finite sets that exhaust `X`. -/
theorem filterVec_mem [K.HasOrthogonalProjection] (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) {E₁ : ℝ}
    (hsΔ : E₁ + s < E₀ + Δ) {b : ℓ²(X, ℂ)} (hb : b ∈ K) :
    (diagonalAddFlow d hT).filterVec (spectralKernel p s) E₁ b ∈
      Submodule.span ℂ (Set.range Ψ) := by
  set V := diagonalAddFlow d hT with hV
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have hfin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  have hWK : W ≤ K := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h.mem j
  have hgraph : ∀ j, (Ψ j, (E j : ℂ) • Ψ j) ∈ V.generator.graph := fun j ↦
    (mem_graph_diagonalAddFlow hT).2 fun k ↦ (h.eigen j k).symm
  have hVW : V.Preserves W := fun t x hx ↦ by
    have h1 : W ≤ W.comap (V t).toLinearMap := by
      nth_rw 1 [hW]
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change V t (Ψ j) ∈ W
      rw [V.apply_of_mem_graph (hgraph j)]
      exact W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    exact h1 hx
  have hKc : IsClosed (K : Set ℓ²(X, ℂ)) := by
    rw [← K.orthogonal_orthogonal]
    exact Submodule.isClosed_orthogonal _
  refine V.filterVec_mem_of_gap hp hs hKc hWK (preserves_diagonalAddFlow hT hTK hdK) hVW
    (fun x y hxy hx hxW ↦ ?_) hsΔ hb
  exact h.gap_of_forall_eq hB hmono hex hBK ((mem_graph_diagonalAddFlow hT).1 hxy) hx fun i ↦
    (Submodule.mem_orthogonal _ _).1 hxW _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The filtered order parameter maps the low states to low states**, exactly and without a cutoff
of the unbounded part `d` of the Hamiltonian. The hypotheses on `K` say that it is closed and
invariant under `A`, `T`, the phases of `d` and the restrictions to finite sets that exhaust `X`. -/
theorem filter_mem [K.HasOrthogonalProjection] (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    (hsΔ : s < Δ - δ) {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hAK : ∀ ψ ∈ K, A ψ ∈ K) {φ : ℓ²(X, ℂ)}
    (hφ : φ ∈ Submodule.span ℂ (Set.range Ψ)) :
    (diagonalAddFlow d hT).filter (integrable_spectralKernel hp hs) A φ ∈
      Submodule.span ℂ (Set.range Ψ) := by
  set V := diagonalAddFlow d hT with hV
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have h1 : W ≤ W.comap (V.filter (integrable_spectralKernel hp hs) A :
      ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) := by
    nth_rw 1 [hW]
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change V.filter (integrable_spectralKernel hp hs) A (Ψ j) ∈ W
    rw [V.filter_apply_of_mem_graph _ A
      ((mem_graph_diagonalAddFlow hT).2 fun k ↦ (h.eigen j k).symm)]
    exact h.filterVec_mem hB hmono hex hBK hT hTK hdK hp hs (by linarith [h.energy_le j])
      (hAK _ (h.mem j))
  exact h1 hφ

end IsGappedGroundSpaceOn

end FluxTail

/-! ### The terms in a ball -/

section Local

variable {V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Y Z : Finset V}
  (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))

variable (d) in
/-- **The filtered operator of the terms in `F`**, `∫ f(t) e^{itH_F} A e^{-itH_F} dt` with
`H_F = d + ∑_{k ∈ F} h_k`. -/
def localFilter {f : ℝ → ℝ} (hf : Integrable f) (F : Finset K) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  (diagonalAddFlow d (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F)).filter hf A

variable {f : ℝ → ℝ} (hf : Integrable f)

theorem norm_localFilter_le (F : Finset K) : ‖localFilter d hΦ hf F A‖ ≤ (∫ t, |f t|) * ‖A‖ :=
  UnitaryFlow.norm_filter_le _ hf A

theorem isSelfAdjoint_localFilter (F : Finset K) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (localFilter d hΦ hf F A) :=
  UnitaryFlow.isSelfAdjoint_filter _ hf hA

/-- **The filtered operator is local**, if the region algebras are commutants: it is localized in
every region that contains the sites of `A` and the supports of the terms of `F`. -/
theorem localFilter_mem_region (h𝔄 : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d) {F : Finset K}
    (hF : ∀ k ∈ F, S k ⊆ Z) (hYZ : Y ⊆ Z) (hA : A ∈ 𝔄.region Y) :
    localFilter d hΦ hf F A ∈ 𝔄.region Z :=
  h𝔄.mem_of_commute fun C hC ↦ UnitaryFlow.commute_filter _ hf A fun t ↦ by
    rw [conj_perturb_eq_heisenberg]
    exact hC _ (localDynamics_mem_region hΦ h𝔄 hd hF hYZ hA t)

/-- **The symmetries**: an operator that commutes with `A`, with the terms of `F` and with the
phases of `d` commutes with the filtered operator. -/
theorem commute_localFilter {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {F : Finset K}
    (hd : ∀ s, Commute C (phase d s)) (hC : ∀ k ∈ F, Commute C (Φ.term k)) (hA : Commute C A) :
    Commute C (localFilter d hΦ hf F A) :=
  UnitaryFlow.commute_filter _ hf A fun t ↦ by
    rw [conj_perturb_eq_heisenberg]
    exact semiconjBy_heisenberg _ hd (Commute.sum_right _ _ _ hC) hA t

/-- `x^n / n! ≤ e^{e x - n}`. -/
theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / n.factorial ≤ Real.exp (Real.exp 1 * x - n) := by
  have h1 := Real.pow_div_factorial_le_exp (Real.exp 1 * x) (by positivity) n
  rw [mul_pow, ← Real.exp_natCast_mul, mul_one] at h1
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  calc x ^ n / n.factorial * Real.exp n = Real.exp n * x ^ n / n.factorial := by ring
    _ ≤ _ := h1

/-- The growth rate in `LGT.norm_filter_sub_localFilter_le`. -/
def filterSpeed (n q : ℕ) (J : ℝ) : ℝ :=
  Real.exp 1 * (2 * (q * n) ^ 2 * J + J) + 1

theorem filterSpeed_pos {J : ℝ} (hJ : 0 ≤ J) (n q : ℕ) : 0 < filterSpeed n q J := by
  unfold filterSpeed
  positivity

/-- The evolutions with all terms and with those in a ball, in the form needed for the filter. -/
theorem norm_localDynamics_sub_ball_le_min [DecidableEq K] [IsLocallyFinite S] {n q : ℕ} {J : ℝ}
    (hU : Φ.IsUniform n q J) (hd : IsOnSite 𝔄 d) (hA : A ∈ 𝔄.region Y) {R : ℕ} {F : Finset K}
    (hF : ball S Y R ⊆ F) (t : ℝ) :
    ‖localDynamics d hU.isSelfAdjoint_term F t A -
        localDynamics d hU.isSelfAdjoint_term (ball S Y R) t A‖ ≤
      ‖A‖ * min 2 (2 * (Y.card * n) * Real.exp (filterSpeed n q J * |t| - 1 * R)) := by
  have hJ := hU.bound_nonneg
  rw [mul_min_of_nonneg _ _ (norm_nonneg _)]
  refine le_min ?_ ?_
  · refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_localDynamics, norm_localDynamics]
    ring
  · refine (norm_localDynamics_sub_ball_le_of_isUniform hU hd hA hF t).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    set a := 2 * ((q : ℝ) * n) ^ 2 * J with ha
    have ha0 : 0 ≤ a := by positivity
    have h1 : J * |t| * ((2 * ((q : ℝ) * n) ^ 2 * (J * |t|)) ^ R / (R + 1).factorial) ≤
        Real.exp (filterSpeed n q J * |t| - 1 * R) := by
      calc _ = J * |t| * (a * |t|) ^ R / (R + 1).factorial := by rw [ha]; ring
        _ ≤ ((a + J) * |t|) * ((a + J) * |t|) ^ R / (R + 1).factorial := by
            gcongr <;> linarith
        _ = ((a + J) * |t|) ^ (R + 1) / (R + 1).factorial := by rw [pow_succ']
        _ ≤ Real.exp (Real.exp 1 * ((a + J) * |t|) - (R + 1 : ℕ)) :=
            pow_div_factorial_le_exp (by positivity) _
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            have h2 := abs_nonneg t
            rw [filterSpeed, ← ha]
            push_cast
            nlinarith
    calc _ = 2 * (Y.card * n) *
          (J * |t| * ((2 * ((q : ℝ) * n) ^ 2 * (J * |t|)) ^ R / (R + 1).factorial)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The order parameter is nearly local.** Let `T = ∑_k h_k` be a sum of terms of norm at most `J`
with at most `q` sites in every support, every site belonging to at most `n` supports, let `d` be
on-site and `A` localized in `Y`. Then the filtered operator of `H = d + T` differs from the one
with the terms that are reached from `Y` in fewer than `R` steps by at most `‖A‖ C e^{-c R^α}`. The
constants depend on the filter, `|Y|`, `n`, `q` and `J`, and not on `d` or the number of terms. -/
theorem norm_filter_sub_localFilter_le [DecidableEq K] [IsLocallyFinite S] {n q : ℕ} {J : ℝ}
    (hU : Φ.IsUniform n q J) (hd : IsOnSite 𝔄 d) (hA : A ∈ 𝔄.region Y) {R : ℕ} {F : Finset K}
    (hF : ball S Y R ⊆ F) {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    ‖localFilter d hU.isSelfAdjoint_term (integrable_spectralKernel hp hs) F A -
        localFilter d hU.isSelfAdjoint_term (integrable_spectralKernel hp hs) (ball S Y R) A‖ ≤
      ‖A‖ * (filterLocalityConst p s (2 * (Y.card * n)) 1 *
        Real.exp (-(filterLocalityRate p s (filterSpeed n q J) 1 *
          (R : ℝ) ^ kernelExponent p))) := by
  have hC : (0 : ℝ) ≤ 2 * (Y.card * n) := by positivity
  have hint := integrable_abs_spectralKernel_mul_min hp hs hC (filterSpeed n q J) 1 R
  have e1 : ∀ t : ℝ, |spectralKernel p s t| * (‖A‖ * min 2 (2 * (Y.card * n) *
      Real.exp (filterSpeed n q J * |t| - 1 * R))) = ‖A‖ * (|spectralKernel p s t| *
        min 2 (2 * (Y.card * n) * Real.exp (filterSpeed n q J * |t| - 1 * R))) := fun t ↦ by ring
  refine (UnitaryFlow.norm_filter_sub_filter_le _ (integrable_spectralKernel hp hs) A _
    (φ := fun t ↦ ‖A‖ * min 2 (2 * (Y.card * n) * Real.exp (filterSpeed n q J * |t| - 1 * R)))
    (fun t ↦ ?_) ?_).trans ?_
  · rw [conj_perturb_eq_heisenberg, conj_perturb_eq_heisenberg]
    exact norm_localDynamics_sub_ball_le_min hU hd hA hF t
  · simp only [e1]
    exact hint.const_mul _
  · simp only [e1]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_spectralKernel_mul_le hp hs hC
      (filterSpeed_pos hU.bound_nonneg n q) one_pos (Nat.cast_nonneg R)) (norm_nonneg _)

end Local

end LGT

end
