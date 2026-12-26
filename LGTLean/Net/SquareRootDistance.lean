/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The distance of two states by the overlap of their square roots

Let `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` and `σ = ∑_i q_i |φ_i⟩⟨φ_i|` be states of a Hilbert space, with
orthonormal vectors `ψ_k` and finitely many orthonormal vectors `φ_i` in the closed span of the
`ψ_k`. The overlap of the square roots is

`tr (ρ^{1/2} σ^{1/2}) = ∑_{k, i} (p_k q_i)^{1/2} |⟨ψ_k, φ_i⟩|²`.

If it is at least `1 - δ`, then `|tr (ρ O) - tr (σ O)| ≤ 2 ‖O‖ (2 δ)^{1/2}` for every bounded
operator `O` (`ManyBody.norm_expectation_sub_le_of_overlap`). This is a bound of the trace distance;
trace class operators are not used.

*Proof.* `‖ρ - σ‖₁ ≤ ‖ρ^{1/2} - σ^{1/2}‖₂ ‖ρ^{1/2} + σ^{1/2}‖₂`, and the square of the first norm is
twice one minus the overlap. The Hilbert–Schmidt norms are written in the vectors `ψ_k`.

The file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {η ι : Type*} [Fintype ι]
  {ψ : η → 𝓗} {φ : ι → 𝓗}

/-- A vector whose components in an orthonormal family have the full norm is the sum of its
components. -/
theorem _root_.Orthonormal.hasSum_smul_of_hasSum_sq (hψ : Orthonormal ℂ ψ) {y : 𝓗}
    (hx : HasSum (fun k ↦ ‖⟪ψ k, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2)) : HasSum (fun k ↦ ⟪ψ k, y⟫_ℂ • ψ k) y := by
  have h1 : ∀ F : Finset η, ‖∑ k ∈ F, ⟪ψ k, y⟫_ℂ • ψ k - y‖ ^ 2 =
      ‖y‖ ^ 2 - ∑ k ∈ F, ‖⟪ψ k, y⟫_ℂ‖ ^ 2 := by
    intro F
    set g := ∑ k ∈ F, ⟪ψ k, y⟫_ℂ • ψ k with hg
    have h2 : ⟪g, y⟫_ℂ = ((∑ k ∈ F, ‖⟪ψ k, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hg, sum_inner]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, Complex.conj_mul']
    have h3 : ⟪g, g⟫_ℂ = ((∑ k ∈ F, ‖⟪ψ k, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hg, hψ.inner_sum]
      push_cast
      exact Finset.sum_congr rfl fun k _ ↦ Complex.conj_mul' _
    have h4 : ‖g‖ ^ 2 = ∑ k ∈ F, ‖⟪ψ k, y⟫_ℂ‖ ^ 2 := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
      rw [h3] at this
      exact Complex.ofReal_injective (by simpa using this.symm)
    rw [norm_sub_sq (𝕜 := ℂ), h2, h4]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Filter.Tendsto (fun F : Finset η ↦ ‖∑ k ∈ F, ⟪ψ k, y⟫_ℂ • ψ k - y‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simp only [h1]
    have h3 := (tendsto_const_nhds (x := ‖y‖ ^ 2) (f := Filter.atTop (α := Finset η))).sub hx
    rwa [sub_self] at h3
  have h3 := h2.sqrt
  simpa [Real.sqrt_sq] using h3

/-- **The distance of two states by the overlap of their square roots.** -/
theorem norm_expectation_sub_le_of_overlap (hψ : Orthonormal ℂ ψ) {p : η → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp : HasSum p 1) (hφ : Orthonormal ℂ φ)
    (hφψ : ∀ i, HasSum (fun k ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2) 1) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq : ∑ i, q i = 1) {δ : ℝ} (hδ : 0 < δ)
    (hG : 1 - δ ≤ ∑' k, √(p k) * ∑ i, √(q i) * ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2) (O : 𝓗 →L[ℂ] 𝓗) {x : ℂ}
    (hx : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x) :
    ‖x - ∑ i, (q i : ℂ) * ⟪φ i, O (φ i)⟫_ℂ‖ ≤ 2 * ‖O‖ * √(2 * δ) := by
  classical
  set w : η → ι → ℝ := fun k i ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2 with hw
  set a : η → 𝓗 := fun k ↦ (√(p k) : ℂ) • ψ k with ha
  set b : η → 𝓗 := fun k ↦ ∑ i, ((√(q i) : ℂ) * ⟪φ i, ψ k⟫_ℂ) • φ i with hb
  have hbb : ∀ k, ‖b k‖ ^ 2 = ∑ i, q i * w k i := fun k ↦ by
    have h1 : ⟪b k, b k⟫_ℂ = ((∑ i, q i * w k i : ℝ) : ℂ) := by
      rw [hb]
      simp only
      rw [hφ.inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.conj_mul', norm_mul, Complex.ofReal_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hw]
      simp only
      rw [norm_inner_symm (φ i) (ψ k)]
      push_cast
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hq0 i)]
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (b k)
    rw [h1] at h2
    exact Complex.ofReal_injective (by simpa using h2.symm)
  have haa : ∀ k, ‖a k‖ ^ 2 = p k := fun k ↦ by
    rw [ha]
    simp only
    rw [norm_smul, hψ.1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp0 k)]
  have hab : ∀ k, (⟪a k, b k⟫_ℂ).re = √(p k) * ∑ i, √(q i) * w k i := fun k ↦ by
    have h1 : ⟪a k, b k⟫_ℂ = ((√(p k) * ∑ i, √(q i) * w k i : ℝ) : ℂ) := by
      rw [ha, hb]
      simp only
      rw [inner_smul_left, Complex.conj_ofReal, inner_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm (φ i) (ψ k), mul_assoc, Complex.conj_mul', hw]
      push_cast
      rfl
    rw [h1, Complex.ofReal_re]
  have hbS : HasSum (fun k ↦ ‖b k‖ ^ 2) 1 := by
    simp only [hbb]
    have h1 := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (hφψ i).mul_left (q i)
    simpa [hq] using h1
  have haS : HasSum (fun k ↦ ‖a k‖ ^ 2) 1 := by simpa only [haa] using hp
  have habS : Summable fun k ↦ (⟪a k, b k⟫_ℂ).re := by
    refine Summable.of_norm_bounded (g := fun k ↦ (‖a k‖ ^ 2 + ‖b k‖ ^ 2) / 2)
      ((haS.add hbS).div_const 2).summable fun k ↦ ?_
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)]
  have hd : HasSum (fun k ↦ ‖a k - b k‖ ^ 2) (1 + 1 - 2 * ∑' k, (⟪a k, b k⟫_ℂ).re) := by
    refine ((haS.add hbS).sub (habS.hasSum.mul_left 2)).congr_fun fun k ↦ ?_
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  have hG' : 1 + 1 - 2 * ∑' k, (⟪a k, b k⟫_ℂ).re ≤ 2 * δ := by
    simp only [hab]
    linarith
  -- the expectation values in the vectors
  have hxa : HasSum (fun k ↦ ⟪a k, O (a k)⟫_ℂ) x := by
    refine hx.congr_fun fun k ↦ ?_
    rw [ha]
    simp only
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 k)]
  have hxb : HasSum (fun k ↦ ⟪b k, O (b k)⟫_ℂ) (∑ i, (q i : ℂ) * ⟪φ i, O (φ i)⟫_ℂ) := by
    have h1 : ∀ i j, HasSum (fun k ↦ ⟪ψ k, φ i⟫_ℂ * ⟪φ j, ψ k⟫_ℂ) (if j = i then 1 else 0) := by
      intro i j
      have h2 := (hψ.hasSum_smul_of_hasSum_sq (y := φ i)
        (by rw [hφ.1, one_pow]; exact hφψ i)).mapL (innerSL ℂ (φ j))
      rw [innerSL_apply_apply, orthonormal_iff_ite.1 hφ] at h2
      refine h2.congr_fun fun k ↦ ?_
      rw [innerSL_apply_apply, inner_smul_right]
    have h2 := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      (h1 i j).mul_left ((√(q i) : ℂ) * √(q j) * ⟪φ i, O (φ j)⟫_ℂ)
    have h3 : ∑ i, ∑ j, (√(q i) : ℂ) * √(q j) * ⟪φ i, O (φ j)⟫_ℂ * (if j = i then 1 else 0) =
        ∑ i, (q i : ℂ) * ⟪φ i, O (φ i)⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq0 i)]
    rw [h3] at h2
    refine h2.congr_fun fun k ↦ ?_
    rw [hb]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul,
      Complex.conj_ofReal, inner_conj_symm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  set s : ℝ := √(2 / δ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hterm : ∀ k, ‖⟪a k, O (a k)⟫_ℂ - ⟪b k, O (b k)⟫_ℂ‖ ≤
      ‖O‖ * (s / 2 * ‖a k - b k‖ ^ 2 + s⁻¹ * (‖a k‖ ^ 2 + ‖b k‖ ^ 2)) := fun k ↦ by
    have h1 : ⟪a k, O (a k)⟫_ℂ - ⟪b k, O (b k)⟫_ℂ =
        ⟪a k - b k, O (a k)⟫_ℂ + ⟪b k, O (a k - b k)⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    have h2 : ‖⟪a k, O (a k)⟫_ℂ - ⟪b k, O (b k)⟫_ℂ‖ ≤
        ‖O‖ * (‖a k - b k‖ * (‖a k‖ + ‖b k‖)) := by
      rw [h1]
      calc _ ≤ ‖a k - b k‖ * (‖O‖ * ‖a k‖) + ‖b k‖ * (‖O‖ * ‖a k - b k‖) :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_inner_le_norm _ _).trans (by gcongr; exact O.le_opNorm _))
              ((norm_inner_le_norm _ _).trans (by gcongr; exact O.le_opNorm _)))
        _ = _ := by ring
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h3 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    have h4 : 0 ≤ s⁻¹ := (inv_pos.2 hs0).le
    have h5 : ‖a k - b k‖ * (‖a k‖ + ‖b k‖) = s * s⁻¹ * (‖a k - b k‖ * (‖a k‖ + ‖b k‖)) := by
      rw [h3, one_mul]
    have h6 : 0 ≤ s⁻¹ / 2 * (s * ‖a k - b k‖ - (‖a k‖ + ‖b k‖)) ^ 2 := by positivity
    have h7 : 0 ≤ s⁻¹ / 2 * (‖a k‖ - ‖b k‖) ^ 2 := by positivity
    have h8 : s⁻¹ / 2 * (s * ‖a k - b k‖) ^ 2 = s / 2 * ‖a k - b k‖ ^ 2 := by
      field_simp
    rw [h5]
    nlinarith
  have hbound := (hd.mul_left (s / 2)).add ((haS.add hbS).mul_left s⁻¹)
  have h1 := hxa.sub hxb
  rw [← h1.tsum_eq]
  refine (tsum_of_norm_bounded (hbound.mul_left ‖O‖) hterm).trans ?_
  have h2 : s / 2 * (1 + 1 - 2 * ∑' k, (⟪a k, b k⟫_ℂ).re) + s⁻¹ * (1 + 1) ≤ 2 * √(2 * δ) := by
    have h3 : s * √(2 * δ) = 2 := by
      rw [hs, ← Real.sqrt_mul (by positivity), show 2 / δ * (2 * δ) = 2 ^ 2 by field_simp,
        Real.sqrt_sq (by norm_num)]
    have h4 : s⁻¹ * (1 + 1) = √(2 * δ) := by
      rw [inv_mul_eq_div, div_eq_iff hs0.ne']
      linarith
    have h5 : s / 2 * (2 * δ) = √(2 * δ) := by
      have h6 : √(2 * δ) * √(2 * δ) = 2 * δ := Real.mul_self_sqrt (by positivity)
      calc s / 2 * (2 * δ) = (s * √(2 * δ)) * √(2 * δ) / 2 := by rw [mul_assoc, h6]; ring
        _ = _ := by rw [h3]; ring
    have h6 := mul_le_mul_of_nonneg_left hG' (half_pos hs0).le
    linarith
  calc _ ≤ ‖O‖ * (2 * √(2 * δ)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

end ManyBody

end
