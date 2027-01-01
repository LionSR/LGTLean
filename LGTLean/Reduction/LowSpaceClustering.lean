/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PoissonFilter
import LGTLean.Net.RelativeFlow
import LGTLean.Reduction.FilteredOrderParameter

/-!
# Clustering relative to a space of nearly degenerate states

Let `H = d + T`, with an on-site energy `d` that may be unbounded, have a gap `Δ` on a closed
subspace `K` above finitely many states `Ψ_j` with energies in `[E₀, E₀ + δ]`, and let `P` be the
projection onto their span. For local operators `A`, `B` that are far apart and map `K` to `K`,

`|⟨Ψ_i, A (1 - P) B Ψ_j⟩| ≤ ‖A‖ ‖B‖ C (|Y| + 1) e^{-c R^α}`

(`LGT.FluxTail.IsGappedGroundSpaceOn.norm_inner_mul_highPart_le_exp`), if `2 δ < Δ`. **The splitting
`δ` need not be small.** For one state this is the decay of the correlations; for several states
`⟨Ψ_i, A P B Ψ_j⟩` remains.

*Proof.* The function `⟨Ψ_i, A(t) (1 - P) B Ψ_j⟩` of the time has only negative frequencies, below
`-(Δ - δ)`, while the frequencies of `⟨Ψ_i, A(t) P B Ψ_j⟩` and of `⟨Ψ_i, B A(t) Ψ_j⟩` are at least
`-δ`. With a filter and a shift by a frequency in between they lie in different half lines, and
`LGTLean/Net/PoissonFilter.lean` bounds the first one at `t = 0` by the commutator `[A(t), B]`.

The statement is that of arXiv:2001.06458v3, `prop:clustering` (lines 356–364), for spins with
bounded terms. Here the energy may be unbounded, and the gap is needed on `K` only.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open FluxTail UniformTrotter

namespace FluxTail

variable {X J : Type*} [Fintype J] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ} {E₀ δ Δ : ℝ}

/-- **The part of a vector orthogonal to the low states.** -/
def highPart (Ψ : J → ℓ²(X, ℂ)) (b : ℓ²(X, ℂ)) : ℓ²(X, ℂ) := b - ∑ k, ⟪Ψ k, b⟫_ℂ • Ψ k

namespace IsGappedGroundSpaceOn

variable (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)

include h

theorem inner_highPart (k : J) (b : ℓ²(X, ℂ)) : ⟪Ψ k, highPart Ψ b⟫_ℂ = 0 := by
  rw [highPart, inner_sub_right, h.orthonormal.inner_right_fintype, sub_self]

theorem highPart_mem {b : ℓ²(X, ℂ)} (hb : b ∈ K) : highPart Ψ b ∈ K :=
  K.sub_mem hb (K.sum_mem fun k _ ↦ K.smul_mem _ (h.mem k))

theorem norm_highPart_le (b : ℓ²(X, ℂ)) : ‖highPart Ψ b‖ ≤ ‖b‖ := by
  have h1 : ⟪highPart Ψ b, b⟫_ℂ = ⟪highPart Ψ b, highPart Ψ b⟫_ℂ := by
    conv_rhs => rw [highPart, inner_sub_right]
    rw [← highPart, inner_sum, Finset.sum_eq_zero fun k _ ↦ ?_, sub_zero]
    rw [inner_smul_right, inner_eq_zero_symm.1 (h.inner_highPart k b), mul_zero]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (highPart Ψ b) b
  rw [h1, inner_self_eq_norm_sq_to_K, norm_pow] at h2
  have h3 : ‖((‖highPart Ψ b‖ : ℝ) : ℂ)‖ = ‖highPart Ψ b‖ := by
    rw [Complex.norm_real, norm_norm]
  rcases eq_or_lt_of_le (norm_nonneg (highPart Ψ b)) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    calc _ = ‖((‖highPart Ψ b‖ : ℝ) : ℂ)‖ ^ 2 := by rw [h3, sq]
      _ ≤ _ := h2

theorem norm_sub_highPart_le (x : ℓ²(X, ℂ)) : ‖x - highPart Ψ x‖ ≤ ‖x‖ := by
  have h1 : ⟪x - highPart Ψ x, highPart Ψ x⟫_ℂ = 0 := by
    conv_lhs => rw [highPart, sub_sub_cancel]
    rw [← highPart, sum_inner]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [inner_smul_left, h.inner_highPart, mul_zero]
  have h2 := norm_add_sq (𝕜 := ℂ) (x - highPart Ψ x) (highPart Ψ x)
  rw [sub_add_cancel, h1] at h2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h2]
  simp only [map_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
  (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

include hB hmono hex hBK

/-- A filtered vector vanishes if the filter does not contain the energies of the low states that
occur in it, and lies below the gap. -/
theorem filterVec_eq_zero [K.HasOrthogonalProjection] (hT : IsSelfAdjoint T)
    (hTK : ∀ ψ ∈ K, T ψ ∈ K) (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hs : 0 < s) {E₁ : ℝ} (hsΔ : E₁ + s < E₀ + Δ) {b : ℓ²(X, ℂ)} (hb : b ∈ K)
    (h0 : ∀ k, s ≤ |E k - E₁| ∨ ⟪Ψ k, b⟫_ℂ = 0) :
    (diagonalAddFlow d hT).filterVec (spectralKernel p s) E₁ b = 0 := by
  have h1 := h.filterVec_mem hB hmono hex hBK hT hTK hdK hp hs hsΔ hb
  set u := (diagonalAddFlow d hT).filterVec (spectralKernel p s) E₁ b
  have h2 : ∀ k, ⟪Ψ k, u⟫_ℂ = 0 := fun k ↦ by
    rw [UnitaryFlow.inner_filterVec_of_mem_graph _ hp hs
      ((mem_graph_diagonalAddFlow hT).2 fun x ↦ (h.eigen k x).symm)]
    rcases h0 k with h3 | h3
    · rw [spectralCutoff_eq_zero_of_le_abs p h3, Complex.ofReal_zero, zero_mul]
    · rw [h3, mul_zero]
  have h3 : u ∈ (Submodule.span ℂ (Set.range Ψ))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h2 k
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul a v _ hv => rw [inner_smul_left, hv, mul_zero]
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h3 u h1)

/-- **The matrix elements through the high states**, from the commutators with the evolved
operator. -/
theorem norm_inner_mul_highPart_le [K.HasOrthogonalProjection] (hT : IsSelfAdjoint T)
    (hTK : ∀ ψ ∈ K, T ψ ∈ K) (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hs : 0 < s) (hsΔ : 2 * δ + 2 * s < Δ) {A O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hAK : ∀ ψ ∈ K, A ψ ∈ K) (hOK : ∀ ψ ∈ K, O ψ ∈ K) {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t)
    (hφ : ∀ t, ‖(diagonalAddFlow d hT).conj t A * O - O * (diagonalAddFlow d hT).conj t A‖ ≤
      |t| * φ t) (hint : Integrable fun t ↦ |spectralKernel p s t| * φ t) (i j : J) :
    2 * Real.pi * |spectralKernel p s 0| * ‖⟪Ψ i, A (highPart Ψ (O (Ψ j)))⟫_ℂ‖ ≤
      ∫ t, |spectralKernel p s t| * φ t := by
  set V := diagonalAddFlow d hT with hV
  set f := spectralKernel p s with hf
  have hfint : Integrable f := integrable_spectralKernel hp hs
  have hfc : Continuous f := continuous_spectralKernel hp hs
  have hgraph : ∀ k, (Ψ k, (E k : ℂ) • Ψ k) ∈ V.generator.graph := fun k ↦
    (mem_graph_diagonalAddFlow hT).2 fun x ↦ (h.eigen k x).symm
  have hn : ∀ k, ‖Ψ k‖ = 1 := h.orthonormal.1
  have hcont : ∀ (C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (x y : ℓ²(X, ℂ)),
      Continuous fun t ↦ ⟪x, C (V.conj t A y)⟫_ℂ := fun C x y ↦
    continuous_const.inner (C.continuous.comp
      (V.continuous_comp continuous_neg (A.continuous.comp (V.continuous y))))
  have hbd : ∀ t y, ‖V.conj t A y‖ ≤ ‖A‖ * ‖y‖ := fun t y ↦ V.norm_conj_apply_le t y
  set m : ℝ := s + δ with hm
  set y := highPart Ψ (O (Ψ j)) with hy
  set y₀ := ∑ k, ⟪Ψ k, O (Ψ j)⟫_ℂ • Ψ k with hy₀
  have hyy : O (Ψ j) = y + y₀ := by rw [hy, highPart, sub_add_cancel]
  have hyK : y ∈ K := h.highPart_mem (hOK _ (h.mem j))
  have hph : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  -- the frequencies of the low states
  have hlow : ∀ (x : ℓ²(X, ℂ)) (k : J) (r : ℝ), 0 ≤ r →
      ∫ t, (f t : ℂ) * (Complex.exp ((m * t : ℝ) * Complex.I) * ⟪x, V.conj t A (Ψ k)⟫_ℂ) *
        Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I) = 0 := fun x k r hr ↦ by
    have h1 : V.filterVec f (E k - m - r) (A (Ψ k)) = 0 := by
      refine h.filterVec_eq_zero hB hmono hex hBK hT hTK hdK hp hs ?_ (hAK _ (h.mem k)) fun l ↦
        Or.inl ?_
      · have := h.energy_le k
        have h2 : 0 ≤ δ := by linarith [h.le_energy k]
        linarith
      · refine le_trans ?_ (le_abs_self _)
        linarith [h.energy_le k, h.le_energy l]
    have h2 := ((integral_inner (V.integrable_filterVec hfint (E k - m - r) (A (Ψ k))) x).trans
      (congrArg (fun v ↦ ⟪x, v⟫_ℂ) h1)).trans (inner_zero_right _)
    rw [← h2]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [UnitaryFlow.conj_apply, V.apply_of_mem_graph (hgraph k), map_smul, map_smul,
      inner_smul_right, inner_smul_right]
    have h3 : Complex.exp (-(t * ((E k - m - r : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((m * t : ℝ) * Complex.I) * Complex.exp (-(t * E k) * Complex.I) *
          Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h3]
    ring
  -- the frequencies of the high states
  have hhigh : ∀ r : ℝ, 0 ≤ r →
      ∫ t, (f t : ℂ) * (Complex.exp ((m * t : ℝ) * Complex.I) * ⟪Ψ i, V.conj t A y⟫_ℂ) *
        Complex.exp (-((1 * t * r : ℝ) : ℂ) * Complex.I) = 0 := fun r hr ↦ by
    have h1 : V.filterVec f (E i + m - r) y = 0 :=
      h.filterVec_eq_zero hB hmono hex hBK hT hTK hdK hp hs
        (by linarith [h.energy_le i]) hyK fun l ↦ Or.inr (h.inner_highPart l _)
    have h2 := ((integral_inner (V.integrable_filterVec hfint (E i + m - r) y)
      (star A (Ψ i))).trans (congrArg (fun v ↦ ⟪star A (Ψ i), v⟫_ℂ) h1)).trans (inner_zero_right _)
    rw [← integral_neg_eq_self] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [UnitaryFlow.conj_apply, ← V.inner_apply_left, V.apply_of_mem_graph (hgraph i),
      inner_smul_left, inner_smul_right, neg_neg, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, hf, spectralKernel_neg, ← Complex.exp_conj]
    have h3 : Complex.exp (-(((-t : ℝ) : ℂ) * ((E i + m - r : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((m * t : ℝ) * Complex.I) *
          Complex.exp ((starRingEnd ℂ) (-(t * E i) * Complex.I)) *
            Complex.exp (-((1 * t * r : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [h3]
    ring
  -- the two functions of the time
  set F : ℝ → ℂ := fun t ↦ Complex.exp ((m * t : ℝ) * Complex.I) * ⟪Ψ i, V.conj t A y⟫_ℂ with hF
  set F₀ : ℝ → ℂ := fun t ↦ Complex.exp ((m * t : ℝ) * Complex.I) * (⟪Ψ i, V.conj t A y₀⟫_ℂ -
    ⟪Ψ i, O (V.conj t A (Ψ j))⟫_ℂ) with hF₀
  have hexpc : Continuous fun t : ℝ ↦ Complex.exp ((m * t : ℝ) * Complex.I) := by fun_prop
  have hFc : Continuous F := hexpc.mul (hcont 1 (Ψ i) y)
  have hF₀c : Continuous F₀ := hexpc.mul ((hcont 1 (Ψ i) y₀).sub (hcont O (Ψ i) (Ψ j)))
  set M : ℝ := ‖A‖ * ‖y‖ + (‖A‖ * ‖y₀‖ + ‖O‖ * ‖A‖) with hMdef
  have hin : ∀ x, ‖⟪Ψ i, x⟫_ℂ‖ ≤ ‖x‖ := fun x ↦
    (norm_inner_le_norm _ _).trans (by rw [hn, one_mul])
  have hFM : ∀ t, ‖F t‖ ≤ M := fun t ↦ by
    rw [hF]
    dsimp only
    rw [norm_mul, hph, one_mul]
    refine ((hin _).trans (hbd t y)).trans (le_add_of_nonneg_right (by positivity))
  have hF₀M : ∀ t, ‖F₀ t‖ ≤ M := fun t ↦ by
    rw [hF₀]
    dsimp only
    rw [norm_mul, hph, one_mul]
    refine ((norm_sub_le _ _).trans (add_le_add ((hin _).trans (hbd t y₀)) ((hin _).trans
      ((O.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbd t (Ψ j)) (norm_nonneg _)))))).trans ?_
    rw [hn, mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have hf0 : ∀ t, |f t| ≤ kernelMomentBound p s 0 := fun t ↦ by
    have h1 := one_add_abs_pow_mul_abs_spectralKernel_le_kernelMomentBound hp hs 0 t
    rwa [pow_zero, one_mul] at h1
  have hF₀0 : ∀ r : ℝ, 0 ≤ r → ∫ t, (f t : ℂ) * F₀ t *
      Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I) = 0 := fun r hr ↦ by
    have hI : ∀ x k, Integrable fun t : ℝ ↦ (f t : ℂ) * (Complex.exp ((m * t : ℝ) * Complex.I) *
        ⟪x, V.conj t A (Ψ k)⟫_ℂ) * Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I) :=
      fun x k ↦ by
        refine (integrable_mul_bounded hfint (F := fun t ↦ (Complex.exp ((m * t : ℝ) * Complex.I) *
          ⟪x, V.conj t A (Ψ k)⟫_ℂ) * Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I))
          (M := ‖x‖ * ‖A‖) ((hexpc.mul (hcont 1 x (Ψ k))).mul (by fun_prop)) fun t ↦ ?_).congr
            (.of_forall fun t ↦ (mul_assoc _ _ _).symm)
        rw [norm_mul, norm_mul, hph, one_mul, ← Complex.ofReal_neg, hph, mul_one]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (hbd t _).trans (by rw [hn, mul_one])
    have h1 : ∀ t : ℝ, (f t : ℂ) * F₀ t * Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I) =
        (∑ k, ⟪Ψ k, O (Ψ j)⟫_ℂ * ((f t : ℂ) * (Complex.exp ((m * t : ℝ) * Complex.I) *
          ⟪Ψ i, V.conj t A (Ψ k)⟫_ℂ) * Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I))) -
        (f t : ℂ) * (Complex.exp ((m * t : ℝ) * Complex.I) *
          ⟪star O (Ψ i), V.conj t A (Ψ j)⟫_ℂ) *
            Complex.exp (-((-1 * t * r : ℝ) : ℂ) * Complex.I) := fun t ↦ by
      rw [hF₀]
      dsimp only
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hy₀,
        map_sum, inner_sum]
      simp only [map_smul, inner_smul_right]
      rw [mul_sub, mul_sub, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [h1]
    rw [integral_sub (integrable_finsetSum _ fun k _ ↦ (hI _ k).const_mul _) (hI _ j),
      integral_finsetSum _ fun k _ ↦ (hI _ k).const_mul _, hlow _ j r hr, sub_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, hlow _ k r hr, mul_zero]
  have hmain := norm_mul_le_of_one_sided hfint hfc hf0 hFc hFM hF₀c hF₀M hhigh hF₀0 (ψ := φ)
    (fun t ↦ ?_) hφ0 hint
  · have h1 : F 0 = ⟪Ψ i, A y⟫_ℂ := by
      rw [hF]
      dsimp only
      rw [UnitaryFlow.conj_apply, neg_zero, V.map_zero, V.map_zero, mul_zero, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, one_mul]
    rwa [h1] at hmain
  · have h1 : F t + F₀ t = Complex.exp ((m * t : ℝ) * Complex.I) *
        ⟪Ψ i, (V.conj t A * O - O * V.conj t A) (Ψ j)⟫_ℂ := by
      rw [hF, hF₀]
      dsimp only
      rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hyy, map_add, inner_sub_right,
        inner_add_right]
      ring
    rw [h1, norm_mul, hph, one_mul]
    refine (hin _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [hn, mul_one]
    exact hφ t

end IsGappedGroundSpaceOn

end FluxTail

/-! ### Local operators -/

section Local

variable {X V K : Type*} {d : X → ℝ} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
  {S : K → Finset V} {Φ : 𝔄.Interaction S} {Y Z : Finset V} {A O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The evolution of a local operator nearly commutes with a distant one, with a bound that vanishes
linearly at the time zero. -/
theorem norm_commutator_localDynamics_le [DecidableEq V] [DecidableEq K] [IsLocallyFinite S]
    {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J) (h𝔄 : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d)
    (hA : A ∈ 𝔄.region Y) (hO : O ∈ 𝔄.region Z) {R : ℕ} {F : Finset K} (hF : ball S Y R ⊆ F)
    (hYZ : Disjoint (Y ∪ (ball S Y R).biUnion S) Z) (t : ℝ) :
    ‖localDynamics d hU.isSelfAdjoint_term F t A * O -
        O * localDynamics d hU.isSelfAdjoint_term F t A‖ ≤
      |t| * (2 * ‖A‖ * ‖O‖ *
        (min 2 (2 * (Y.card * n) * Real.exp (filterSpeed n q J * |t| - 1 * R)) +
          2 * (Y.card * n) * Real.exp (filterSpeed n q J) * Real.exp (-R))) := by
  have hJ := hU.bound_nonneg
  set D := localDynamics d hU.isSelfAdjoint_term F t A
  set D' := localDynamics d hU.isSelfAdjoint_term (ball S Y R) t A
  have h1 : D' * O = O * D' := (𝔄.commute_of_disjoint hYZ
    (localDynamics_mem_region hU.isSelfAdjoint_term h𝔄 hd
      (fun k hk ↦ (Finset.subset_biUnion_of_mem S hk).trans Finset.subset_union_right)
        Finset.subset_union_left hA t) hO).eq
  have h2 : ‖D * O - O * D‖ ≤ 2 * ‖O‖ * ‖D - D'‖ := by
    have h3 : D * O - O * D = (D - D') * O - O * (D - D') := by
      rw [sub_mul, mul_sub, h1]
      abel
    rw [h3]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
    ring
  refine h2.trans ?_
  set w := filterSpeed n q J with hw
  set m : ℝ := min 2 (2 * (Y.card * n) * Real.exp (w * |t| - 1 * R)) with hm
  set e : ℝ := 2 * (Y.card * n) * Real.exp w * Real.exp (-R) with he
  have hm0 : 0 ≤ m := by positivity
  have he0 : 0 ≤ e := by positivity
  have h4 : ‖D - D'‖ ≤ ‖A‖ * (|t| * (m + e)) := by
    rcases le_total 1 |t| with ht | ht
    · refine (norm_localDynamics_sub_ball_le_min hU hd hA hF t).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc m ≤ 1 * (m + e) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
    · refine (norm_localDynamics_sub_ball_le_of_isUniform hU hd hA hF t).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      set a := 2 * ((q : ℝ) * n) ^ 2 * J with ha
      have ha0 : 0 ≤ a := by positivity
      have h5 : J * ((2 * ((q : ℝ) * n) ^ 2 * (J * |t|)) ^ R / (R + 1).factorial) ≤
          Real.exp w * Real.exp (-R) := by
        have h6 : 2 * ((q : ℝ) * n) ^ 2 * (J * |t|) ≤ a + J := by
          calc _ = a * |t| := by rw [ha]; ring
            _ ≤ a * 1 := mul_le_mul_of_nonneg_left ht ha0
            _ ≤ _ := by linarith
        calc _ ≤ (a + J) * ((a + J) ^ R / (R + 1).factorial) := by
              gcongr
              linarith
          _ = (a + J) ^ (R + 1) / (R + 1).factorial := by rw [pow_succ']; ring
          _ ≤ Real.exp (Real.exp 1 * (a + J) - (R + 1 : ℕ)) :=
              pow_div_factorial_le_exp (by positivity) _
          _ ≤ _ := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              rw [hw, filterSpeed, ← ha]
              push_cast
              linarith
      calc _ = |t| * (2 * (Y.card * n) *
            (J * ((2 * ((q : ℝ) * n) ^ 2 * (J * |t|)) ^ R / (R + 1).factorial))) := by ring
        _ ≤ |t| * (2 * (Y.card * n) * (Real.exp w * Real.exp (-R))) := by gcongr
        _ = |t| * e := by rw [he]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  calc 2 * ‖O‖ * ‖D - D'‖ ≤ 2 * ‖O‖ * (‖A‖ * (|t| * (m + e))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- The constant of the clustering. -/
def lowConst (p : ℕ) (s : ℝ) (n q : ℕ) (J : ℝ) : ℝ :=
  2 * (filterLocalityConst p s (2 * n) 1 + 2 * n * Real.exp (filterSpeed n q J) * filterL1 p s) /
    (2 * Real.pi * |spectralKernel p s 0|)

/-- The rate of the clustering. -/
def lowRate (p : ℕ) (s : ℝ) (n q : ℕ) (J : ℝ) : ℝ :=
  min (filterLocalityRate p s (filterSpeed n q J) 1) 1

theorem lowConst_nonneg {p : ℕ} {s : ℝ} (hs : 0 < s) (n q : ℕ) (J : ℝ) :
    0 ≤ lowConst p s n q J := by
  have h1 := filterLocalityConst_nonneg p hs (by positivity : (0 : ℝ) ≤ 2 * n) 1
  have h2 := filterL1_nonneg p s
  unfold lowConst
  positivity

theorem lowRate_pos {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) (n q : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    0 < lowRate p s n q J :=
  lt_min (filterLocalityRate_pos hp hs (filterSpeed_pos hJ n q) one_pos) one_pos

variable [Fintype K] {I : Type*} [Fintype I] {𝒦 : Submodule ℂ ℓ²(X, ℂ)} {Ψ : I → ℓ²(X, ℂ)}
  {E : I → ℝ} {E₀ δ Δ : ℝ}

/-- **Clustering relative to the space of the low states.** Let `H = d + ∑_k h_k` have a gap `Δ` on
`𝒦` above the states `Ψ_i` with energies in `[E₀, E₀ + δ]`, `2 δ + 2 s < Δ`. Let `A` and `O` map `𝒦`
to `𝒦`, `A` be localized in `Y`, and let `O` commute with the sites that are reached from `Y` in
fewer than `R` steps. Then the matrix elements of `A O` through the states orthogonal to all `Ψ_k`
are small. The constants depend on `s` and the bounds of the local terms only. -/
theorem FluxTail.IsGappedGroundSpaceOn.norm_inner_mul_highPart_le_exp [DecidableEq V]
    [DecidableEq K] {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J)
    (h : IsGappedGroundSpaceOn 𝒦 d (Φ.hamiltonianOn Finset.univ) Ψ E E₀ δ Δ) {B : ℕ → Set X}
    (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
    (hBK : ∀ M, ∀ ψ ∈ 𝒦, cut (B M) ψ ∈ 𝒦) [𝒦.HasOrthogonalProjection]
    (hTK : ∀ ψ ∈ 𝒦, Φ.hamiltonianOn Finset.univ ψ ∈ 𝒦) (hdK : ∀ s, ∀ ψ ∈ 𝒦, phase d s ψ ∈ 𝒦)
    {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) (hsΔ : 2 * δ + 2 * s < Δ)
    (h𝔄 : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d) (hA : A ∈ 𝔄.region Y) (hO : O ∈ 𝔄.region Z)
    (hAK : ∀ ψ ∈ 𝒦, A ψ ∈ 𝒦) (hOK : ∀ ψ ∈ 𝒦, O ψ ∈ 𝒦) {R : ℕ}
    (hYZ : Disjoint (Y ∪ (ball S Y R).biUnion S) Z) (i j : I) :
    ‖⟪Ψ i, A (highPart Ψ (O (Ψ j)))⟫_ℂ‖ ≤ ‖A‖ * ‖O‖ * (Y.card + 1) * (lowConst p s n q J *
      Real.exp (-(lowRate p s n q J * (R : ℝ) ^ kernelExponent p))) := by
  have hJ := hU.bound_nonneg
  set w := filterSpeed n q J with hw
  set f := spectralKernel p s with hf
  have hf0 : 0 < 2 * Real.pi * |f 0| := by
    have := abs_pos.2 (spectralKernel_zero_pos hp hs).ne'
    positivity
  have hC : (0 : ℝ) ≤ 2 * (Y.card * n) := by positivity
  set e : ℝ := 2 * (Y.card * n) * Real.exp w * Real.exp (-R) with he
  have hint := integrable_abs_spectralKernel_mul_min hp hs hC w 1 R
  have hint' : Integrable fun t ↦ |f t| * e := (integrable_spectralKernel hp hs).abs.mul_const e
  have hexp : ∀ t : ℝ, |f t| * (2 * ‖A‖ * ‖O‖ * (min 2 (2 * (Y.card * n) *
      Real.exp (w * |t| - 1 * R)) + e)) = 2 * ‖A‖ * ‖O‖ * (|f t| * min 2 (2 * (Y.card * n) *
        Real.exp (w * |t| - 1 * R)) + |f t| * e) := fun t ↦ by ring
  have h1 := h.norm_inner_mul_highPart_le hB hmono hex hBK
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hU.isSelfAdjoint_term Finset.univ) hTK hdK
    hp hs hsΔ hAK hOK (φ := fun t ↦ 2 * ‖A‖ * ‖O‖ * (min 2 (2 * (Y.card * n) *
      Real.exp (w * |t| - 1 * R)) + e)) (fun t ↦ by positivity) (fun t ↦ by
      rw [conj_perturb_eq_heisenberg]
      exact norm_commutator_localDynamics_le hU h𝔄 hd hA hO (Finset.subset_univ _) hYZ t)
    (by simp only [← hf, hexp]; exact (hint.add hint').const_mul _) i j
  simp only [← hf, hexp] at h1
  rw [integral_const_mul, integral_add hint hint', integral_mul_const] at h1
  have h2 := integral_abs_spectralKernel_mul_le hp hs hC (filterSpeed_pos hJ n q) one_pos
    (Nat.cast_nonneg (α := ℝ) R)
  set α := kernelExponent p with hα
  set x := Real.exp (-(lowRate p s n q J * (R : ℝ) ^ α)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hRα0 : 0 ≤ (R : ℝ) ^ α := by positivity
  have h3 : Real.exp (-(filterLocalityRate p s w 1 * (R : ℝ) ^ α)) ≤ x :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hRα0))
  have h4 : Real.exp (-(R : ℝ)) ≤ x := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h5 : (R : ℝ) ^ α ≤ R := by
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · subst h0
        rw [Nat.cast_zero, Real.zero_rpow (kernelExponent_pos hp).ne']
      · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h0)
          (kernelExponent_le_one p)).trans (Real.rpow_one _).le
    calc _ ≤ 1 * (R : ℝ) ^ α := mul_le_mul_of_nonneg_right (min_le_right _ _) hRα0
      _ ≤ _ := by rwa [one_mul]
  have hY : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  have hL := filterL1_nonneg p s
  have h6 : filterLocalityConst p s (2 * (Y.card * n)) 1 ≤
      (Y.card + 1) * filterLocalityConst p s (2 * n) 1 := by
    have h7 := filterTailConst_nonneg p hs
    have h8 : (0 : ℝ) ≤ 2 * n * Real.exp (1 / 2) * filterL1 p s := by positivity
    simp only [filterLocalityConst]
    nlinarith [mul_nonneg hY h7]
  have h9 := filterLocalityConst_nonneg p hs (by positivity : (0 : ℝ) ≤ 2 * n) 1
  have h10 : 2 * Real.pi * |f 0| * ‖⟪Ψ i, A (highPart Ψ (O (Ψ j)))⟫_ℂ‖ ≤
      ‖A‖ * ‖O‖ * (Y.card + 1) * (2 * (filterLocalityConst p s (2 * n) 1 +
        2 * n * Real.exp w * filterL1 p s)) * x := by
    refine h1.trans ?_
    calc _ ≤ 2 * ‖A‖ * ‖O‖ * ((Y.card + 1) * filterLocalityConst p s (2 * n) 1 * x +
          filterL1 p s * (2 * ((Y.card + 1) * n) * Real.exp w * x)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (h2.trans ?_) ?_) (by positivity)
          · exact mul_le_mul h6 h3 (Real.exp_nonneg _) (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ hL
            rw [he]
            gcongr
            linarith
      _ = _ := by ring
  rw [mul_comm, ← le_div_iff₀ hf0] at h10
  refine h10.trans (le_of_eq ?_)
  rw [lowConst]
  ring

end Local

end LGT

end
