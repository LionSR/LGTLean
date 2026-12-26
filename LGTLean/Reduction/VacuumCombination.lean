/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilteredIntertwiner
import LGTLean.Reduction.DiagonalLowStates
import LGTLean.Reduction.FilteredOrderParameter
import LGTLean.Reduction.OperatorEntropy

/-!
# All low states from the ground states selected by local terms

Let `H = d + T` have a gap on `K` above finitely many nearly degenerate states with the span `W`,
and let `χ_j` be unit vectors in `K` near the vectors `v_j` of an orthonormal basis of `W`, for
example the ground states of `H + h_j` for terms `h_j` that select one vacuum. The filtered vectors
`u_j = ∫ f(t) e^{it(H - E₀)} χ_j dt` are in `W` and near `v_j` up to phases.

* `LGT.FluxTail.IsGappedGroundSpaceOn.exists_eq_sum_smul_filterVec`: **every unit vector of `W` is
  `∑_j z_j u_j` with `∑_j |z_j|² ≤ 4`.**
* `LGT.BoxEntropy.configEntropy_sum_smul_le_of_norm_le`: the entropy of such a combination is at
  most a constant times the sum of the entropies of the `u_j`, plus a constant.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody SpectralFilter LGT.UniformTrotter
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace FluxTail

variable {X J : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} [Fintype J] [DecidableEq J]
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ} {E₀ δ Δ : ℝ}

/-- The filtered vector is near the vector, if this is near a low state. -/
theorem IsGappedGroundSpaceOn.norm_sq_filterVec_sub_le (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)
    (hT : IsSelfAdjoint T) {s κ₀ : ℝ} (hs : 0 < s)
    (hκ : ∀ j, |spectralCutoff 1 s (E j - E₀) - 1| ≤ κ₀) {χ v : ℓ²(X, ℂ)} (hχ : ‖χ‖ = 1)
    (hv : v ∈ Submodule.span ℂ (Set.range Ψ))
    (hu : (diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ χ ∈
      Submodule.span ℂ (Set.range Ψ)) :
    ‖(diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ χ - v‖ ^ 2 ≤
      2 * κ₀ ^ 2 + 2 * ‖χ - v‖ ^ 2 := by
  set u := (diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ χ with hudef
  have hnorm : ∀ x ∈ Submodule.span ℂ (Set.range Ψ), ‖x‖ ^ 2 = ∑ j, ‖⟪Ψ j, x⟫_ℂ‖ ^ 2 :=
    fun x hx ↦ by
      conv_lhs => rw [eq_sum_inner_of_mem_span h.orthonormal hx]
      exact norm_sq_sum_smul_of_orthonormal h.orthonormal _
  have hcomp : ∀ j, ⟪Ψ j, u⟫_ℂ = (spectralCutoff 1 s (E j - E₀) : ℂ) * ⟪Ψ j, χ⟫_ℂ := fun j ↦
    UnitaryFlow.inner_filterVec_of_mem_graph _ le_rfl hs
      ((mem_graph_diagonalAddFlow hT).2 fun k ↦ (h.eigen j k).symm) χ
  rw [hnorm _ (Submodule.sub_mem _ hu hv)]
  have hκ0 : ∀ j, ‖(spectralCutoff 1 s (E j - E₀) : ℂ) - 1‖ ^ 2 ≤ κ₀ ^ 2 := fun j ↦ by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hκ j) 2
  have hj : ∀ j, ‖⟪Ψ j, u - v⟫_ℂ‖ ^ 2 ≤
      2 * κ₀ ^ 2 * ‖⟪Ψ j, χ⟫_ℂ‖ ^ 2 + 2 * ‖⟪Ψ j, χ - v⟫_ℂ‖ ^ 2 := fun j ↦ by
    have h1 : ⟪Ψ j, u - v⟫_ℂ = ((spectralCutoff 1 s (E j - E₀) : ℂ) - 1) * ⟪Ψ j, χ⟫_ℂ +
        ⟪Ψ j, χ - v⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, hcomp]
      ring
    rw [h1]
    have h2 := norm_add_le (((spectralCutoff 1 s (E j - E₀) : ℂ) - 1) * ⟪Ψ j, χ⟫_ℂ)
      ⟪Ψ j, χ - v⟫_ℂ
    have h3 := mul_le_mul_of_nonneg_right (hκ0 j) (sq_nonneg ‖⟪Ψ j, χ⟫_ℂ‖)
    rw [norm_mul] at h2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖(spectralCutoff 1 s (E j - E₀) : ℂ) - 1‖ * ‖⟪Ψ j, χ⟫_ℂ‖ -
      ‖⟪Ψ j, χ - v⟫_ℂ‖)]
  have hb1 := h.orthonormal.sum_inner_products_le (s := Finset.univ) χ
  have hb2 := h.orthonormal.sum_inner_products_le (s := Finset.univ) (χ - v)
  rw [hχ, one_pow] at hb1
  calc _ ≤ ∑ j, (2 * κ₀ ^ 2 * ‖⟪Ψ j, χ⟫_ℂ‖ ^ 2 + 2 * ‖⟪Ψ j, χ - v⟫_ℂ‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hj j
    _ = 2 * κ₀ ^ 2 * ∑ j, ‖⟪Ψ j, χ⟫_ℂ‖ ^ 2 + 2 * ∑ j, ‖⟪Ψ j, χ - v⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * κ₀ ^ 2 * 1 + 2 * ‖χ - v‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Every low state is a combination of the filtered vectors** `u_j`, with bounded coefficients,
if the `χ_j` are near an orthonormal basis `v_j` of the space of low states. -/
theorem IsGappedGroundSpaceOn.exists_eq_sum_smul_filterVec
    (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) (hT : IsSelfAdjoint T) {s κ₀ θ : ℝ} (hs : 0 < s)
    (hκ : ∀ j, |spectralCutoff 1 s (E j - E₀) - 1| ≤ κ₀) {q : ℕ} (hq : Fintype.card J ≤ q)
    (hκ₀ : κ₀ ^ 2 ≤ 1 / (32 * (q + 1))) (hθ : θ ≤ 1 / (32 * (q + 1))) {χ v : J → ℓ²(X, ℂ)}
    (hχ : ∀ j, ‖χ j‖ = 1) (hv : Orthonormal ℂ v)
    (hvΨ : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ))
    (hχv : ∀ j, 1 - ‖⟪v j, χ j⟫_ℂ‖ ^ 2 ≤ θ)
    (hu : ∀ j, (diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ (χ j) ∈
      Submodule.span ℂ (Set.range Ψ)) :
    (∀ j, ‖(diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ (χ j)‖ ≤ 2) ∧
      ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∃ z : J → ℂ, ∑ j, ‖z j‖ ^ 2 ≤ 4 ∧
        w = ∑ j, z j • (diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ (χ j) := by
  set u : J → ℓ²(X, ℂ) := fun j ↦ (diagonalAddFlow d hT).filterVec (spectralKernel 1 s) E₀ (χ j)
    with hudef
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hθ1 : θ ≤ 1 / 32 := hθ.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  -- the phases
  have hphase : ∀ j, ∃ η : ℂ, ‖η‖ = 1 ∧ ‖χ j - η • v j‖ ^ 2 ≤ 2 * θ := fun j ↦ by
    set a := ⟪v j, χ j⟫_ℂ with ha
    have ha1 : ‖a‖ ≤ 1 := by
      refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [hv.1 j, hχ j, one_mul]
    have ha0 : a ≠ 0 := fun h0 ↦ by
      have h1 := hχv j
      rw [← ha, h0, norm_zero] at h1
      norm_num at h1
      linarith
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha0
    refine ⟨(‖a‖ : ℂ)⁻¹ * a, by
      rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn], ?_⟩
    have h1 : ‖((‖a‖ : ℂ)⁻¹ * a) • v j‖ = 1 := by
      rw [norm_smul, hv.1 j, mul_one, norm_mul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ hn]
    have h2 : ⟪χ j, ((‖a‖ : ℂ)⁻¹ * a) • v j⟫_ℂ = (‖a‖ : ℂ) := by
      rw [inner_smul_right, ← inner_conj_symm, ← ha, mul_assoc, Complex.mul_conj']
      have hn' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      field_simp
    have h3 := norm_sub_sq (𝕜 := ℂ) (χ j) (((‖a‖ : ℂ)⁻¹ * a) • v j)
    rw [h2, h1, hχ j] at h3
    have h4 : RCLike.re (‖a‖ : ℂ) = ‖a‖ := Complex.ofReal_re _
    rw [h4] at h3
    have h5 := hχv j
    nlinarith [norm_nonneg a]
  choose η hη hηχ using hphase
  have hvW : ∀ j, v j ∈ Submodule.span ℂ (Set.range Ψ) := fun j ↦
    hvΨ ▸ Submodule.subset_span ⟨j, rfl⟩
  have hηη : ∀ j, starRingEnd ℂ (η j) * η j = 1 := fun j ↦ by
    rw [Complex.conj_mul', hη, Complex.ofReal_one, one_pow]
  set σ := √(1 / (4 * (q + 1))) with hσ
  have hσ2 : σ ^ 2 = 1 / (4 * (q + 1)) := Real.sq_sqrt (by positivity)
  have hnear : ∀ j, ‖u j - η j • v j‖ ≤ σ := fun j ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := h.norm_sq_filterVec_sub_le hT hs hκ (hχ j) (Submodule.smul_mem _ (η j) (hvW j))
      (hu j)
    refine h1.trans ?_
    have h2 := hηχ j
    have h3 : (1 : ℝ) / (4 * (q + 1)) = 8 * (1 / (32 * (q + 1))) := by field_simp; norm_num
    have h4 : (0 : ℝ) ≤ 1 / (32 * (q + 1)) := by positivity
    rw [h3]
    linarith
  have hσ1 : σ ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨fun j ↦ ?_, fun w hw hw1 ↦ ?_⟩
  · have h1 := norm_add_le (u j - η j • v j) (η j • v j)
    rw [sub_add_cancel, norm_smul, hη, hv.1 j, one_mul] at h1
    linarith [hnear j]
  · have hspan : w ∈ Submodule.span ℂ (Set.range v) := hvΨ ▸ hw
    have hnear' : ∀ j, ‖starRingEnd ℂ (η j) • u j - v j‖ ≤ σ := fun j ↦ by
      have h1 : starRingEnd ℂ (η j) • u j - v j = starRingEnd ℂ (η j) • (u j - η j • v j) := by
        rw [smul_sub, smul_smul, hηη, one_smul]
      rw [h1, norm_smul, RCLike.norm_conj, hη, one_mul]
      exact hnear j
    have hqσ : (Fintype.card J : ℝ) * σ ^ 2 ≤ 1 / 4 := by
      have h1 : (Fintype.card J : ℝ) ≤ q := by exact_mod_cast hq
      rw [hσ2, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨z, hz, hzw⟩ := exists_eq_sum_smul hv
      (fun j ↦ Submodule.smul_mem _ (starRingEnd ℂ (η j)) (hvΨ ▸ hu j)) hnear' hqσ hspan hw1
    refine ⟨fun j ↦ z j * starRingEnd ℂ (η j), ?_, ?_⟩
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hz
      rw [norm_mul, RCLike.norm_conj, hη, mul_one]
    · rw [hzw]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _

end FluxTail

namespace BoxEntropy

variable {E κ : Type*} [Fintype E] [DecidableEq E]

/-- **The entropy of a combination of at most `q` vectors** `y_j`, `‖y_j‖ ≤ 2`, with coefficients
`∑_j |z_j|² ≤ 4`. -/
theorem configEntropy_sum_smul_le_of_norm_le {J : Type*} [Fintype J] {q : ℕ}
    (hq : Fintype.card J ≤ q) {z : J → ℂ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ 4) (y : J → ConfigL2 E κ)
    (hy : ∀ j, ‖y j‖ ≤ 2) (B : Finset E) :
    configEntropy (∑ j, z j • y j : ConfigL2 E κ) B ≤
      ENNReal.ofReal (4 * q) * ∑ j, configEntropy (y j) B +
        ENNReal.ofReal (2 * (q * (16 * q)) + (q * (16 * q)) ^ 2) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (configEntropy_zero B).trans_le zero_le
  have hJ0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hJq : (Fintype.card J : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := J))).trans hq
  have hzj : ∀ j, ‖z j‖ ^ 2 ≤ 4 := fun j ↦
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ j)).trans hz
  have hz2 : ∀ j, ‖z j‖ ≤ 2 := fun j ↦ abs_le_of_sq_le_sq' (by
    have := hzj j; linarith) zero_le_two |>.2
  have h1 := configEntropy_sum_le (J := J) (w := fun _ ↦ (Fintype.card J : ℝ)⁻¹) (n := fun _ ↦ 4)
    (fun _ ↦ inv_pos.2 hJ0) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hJ0.ne'])
    (fun j ↦ z j • y j) (fun j ↦ by
      rw [norm_smul]
      calc ‖z j‖ * ‖y j‖ ≤ 2 * 2 := mul_le_mul (hz2 j) (hy j) (norm_nonneg _) zero_le_two
        _ = 4 := by norm_num) B
  refine h1.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : configEntropy (z j • y j : ConfigL2 E κ) B =
        ENNReal.ofReal (‖z j‖ ^ 2) * configEntropy (y j) B := configEntropy_smul (z j) (y j) B
    rw [h2, ← mul_assoc, inv_inv, ← ENNReal.ofReal_mul hJ0.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_comm]
    exact mul_le_mul (hzj j) hJq hJ0.le (by norm_num)
  · simp only [inv_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (Fintype.card J : ℝ) * 4 ^ 2 ≤ 16 * q := by linarith
    have h4 : √((Fintype.card J : ℝ) * 4 ^ 2) ≤ 16 * q := by
      refine (Real.sqrt_le_sqrt h3).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      nlinarith
    gcongr

end BoxEntropy

end LGT

end
