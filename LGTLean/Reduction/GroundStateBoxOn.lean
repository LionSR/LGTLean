/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.GroundStateTransform
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# The truncated Hamiltonian of a theory with a gap on a subspace

Let `Ω` be a normalized eigenvector of `H = d + T` on `ℓ²(X)` in a subspace `K`, for example that of
the gauge-invariant states, with a gap `Δ` above it on `K` only
(`LGT.FluxTail.IsGappedGroundStateOn`). Let `B` be a finite box, and let `P` be a projection on the
functions on `B`, that commutes with the truncated Hamiltonian `H_B`, and whose range lies in `K`.
Then `H_B` has an eigenvector `Φ` in the range of `P`, close to `Ω`, with a gap of at least `Δ/2` on
the range of `P` (`LGT.FluxTail.exists_boxGap_on_of_crossing`), if `Ω` has a small weight outside of
the box.

**Nothing is assumed about the energy on the complement of `K`**, and no constant depends on it.

*Proof.* The theorem for a gap on all states (`LGT.FluxTail.exists_isGapped_boxMatrix_of_crossing`)
is applied to `H_B + λ (1 - P)`, `λ` large. The number `λ` depends on the box, but does not occur in
the estimates, since the trial state is in the range of `P`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Matrix ManyBody
open scoped ENNReal lp InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FluxTail

variable {X I : Type*} [Fintype I] [DecidableEq I]

section Matrix

variable {H P : Matrix I I ℂ}

theorem inner_toEuclideanLin_conj (hP : P.IsHermitian) (M : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    ⟪v, toEuclideanLin (P * M * P) v⟫_ℂ =
      ⟪toEuclideanLin P v, toEuclideanLin M (toEuclideanLin P v)⟫_ℂ := by
  rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hP.eq]

theorem norm_sq_eq_add_of_projection (hP : P.IsHermitian) (hP2 : P * P = P)
    (v : EuclideanSpace ℂ I) :
    ‖v‖ ^ 2 = ‖toEuclideanLin P v‖ ^ 2 + ‖toEuclideanLin (1 - P) v‖ ^ 2 := by
  have h1 := inner_toEuclideanLin_conj hP 1 v
  have h2 := inner_toEuclideanLin_conj (isHermitian_one.sub hP) 1 v
  have h3 : (1 - P) * 1 * (1 - P) = 1 - P := by
    rw [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub P, hP2]; simp
  rw [Matrix.mul_one, hP2] at h1
  rw [h3] at h2
  simp only [toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h1 h2
  have h4 : ⟪v, v⟫_ℂ = ⟪v, toEuclideanLin P v⟫_ℂ + ⟪v, toEuclideanLin (1 - P) v⟫_ℂ := by
    rw [← inner_add_right, ← LinearMap.add_apply, ← map_add, add_sub_cancel, toLpLin_one,
      LinearMap.id_apply]
  rw [h1, h2, inner_self_eq_norm_sq_to_K] at h4
  exact_mod_cast h4

/-- **A gapped eigenvector in the range of a projection, from a trial state.** Let the projection
`P` commute with the Hermitian matrix `H`, let `φ` be a unit vector in the range of `P` with
`‖H φ - E₀ φ‖ ≤ r`, and let the energy of the vectors in the range of `P` orthogonal to `φ` be at
least `E₀ + Δ`, `r < Δ`. Then `H` has a normalized eigenvector `Φ` in the range of `P`, with the gap
`Δ - r` above it on the range of `P`, and `‖φ - Φ‖ ≤ √2 r / Δ`. -/
theorem exists_gap_on_of_trial_state (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hHP : Commute H P) {E₀ Δ r : ℝ} (hr : r < Δ) {φ : EuclideanSpace ℂ I} (hφ : ‖φ‖ = 1)
    (hPφ : toEuclideanLin P φ = φ) (hres : ‖toEuclideanLin H φ - (E₀ : ℂ) • φ‖ ≤ r)
    (horth : ∀ v : EuclideanSpace ℂ I, toEuclideanLin P v = v → ⟪φ, v⟫_ℂ = 0 →
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re) :
    ∃ (E : ℝ) (Φ : EuclideanSpace ℂ I), E ≤ E₀ + r ∧ ‖Φ‖ = 1 ∧ toEuclideanLin P Φ = Φ ∧
      toEuclideanLin H Φ = (E : ℂ) • Φ ∧
      (∀ v : EuclideanSpace ℂ I, toEuclideanLin P v = v →
        (Δ - r) * (‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2) ≤
          (⟪v, toEuclideanLin H v⟫_ℂ).re - E * ‖v‖ ^ 2) ∧ ‖φ - Φ‖ ≤ √2 * r / Δ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hres
  have hΔ : 0 < Δ := hr0.trans_lt hr
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub P, hP2]; simp
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, hP2, Matrix.mul_one, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, hP2, Matrix.one_mul, sub_self]
  -- the Hamiltonian with a penalty
  set lam : ℝ := |E₀ + Δ| + ‖H‖ with hlam
  set H' : Matrix I I ℂ := H + (lam : ℂ) • (1 - P) with hH'
  have hH'h : H'.IsHermitian := hH.add (hQ.smul (Complex.conj_ofReal lam))
  have hH'P : ∀ v, toEuclideanLin P v = v →
      toEuclideanLin H' v = toEuclideanLin H v := fun v hv ↦ by
    have h1 : toEuclideanLin (1 - P) v = 0 := by
      rw [← hv, ← toEuclideanLin_mul_apply, hQP, map_zero, LinearMap.zero_apply]
    rw [hH', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, smul_zero, add_zero]
  have hdec : H' = P * H * P + (1 - P) * (H + (lam : ℂ) • 1) * (1 - P) := by
    have h1 : P * H * P = H * P := by rw [← hHP.eq, Matrix.mul_assoc, hP2]
    have h2 : (1 - P) * (H + (lam : ℂ) • 1) * (1 - P) = (H + (lam : ℂ) • 1) * (1 - P) := by
      have h3 : Commute (H + (lam : ℂ) • 1) (1 - P) :=
        ((Commute.one_right H).sub_right hHP).add_left
          ((Commute.one_left _).smul_left _)
      rw [← h3.eq, Matrix.mul_assoc, hQ2]
    rw [h1, h2, hH', Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← add_assoc, ← Matrix.mul_add,
      add_sub_cancel, Matrix.mul_one]
  have horth' : ∀ v : EuclideanSpace ℂ I, ⟪φ, v⟫_ℂ = 0 →
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H' v⟫_ℂ).re := fun v hv ↦ by
    set a := toEuclideanLin P v with ha
    set b := toEuclideanLin (1 - P) v with hb
    have h1 : (⟪v, toEuclideanLin H' v⟫_ℂ).re = (⟪a, toEuclideanLin H a⟫_ℂ).re +
        ((⟪b, toEuclideanLin H b⟫_ℂ).re + lam * ‖b‖ ^ 2) := by
      rw [hdec, map_add, LinearMap.add_apply, inner_add_right, inner_toEuclideanLin_conj hP,
        inner_toEuclideanLin_conj hQ, Complex.add_re, map_add, LinearMap.add_apply,
        inner_add_right, Complex.add_re, map_smul, LinearMap.smul_apply, toLpLin_one,
        LinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
      norm_cast
    have h2 := horth a (by rw [ha, ← toEuclideanLin_mul_apply, hP2]) (by
      rw [ha, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hP.eq,
        hPφ, hv])
    have h3 : -(‖H‖ * ‖b‖ ^ 2) ≤ (⟪b, toEuclideanLin H b⟫_ℂ).re := by
      have h4 : ‖⟪b, toEuclideanLin H b⟫_ℂ‖ ≤ ‖b‖ * (‖H‖ * ‖b‖) :=
        (norm_inner_le_norm (𝕜 := ℂ) b (toEuclideanLin H b)).trans
        (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_apply_le H b) (norm_nonneg b))
      have h5 := (abs_le.1 (Complex.abs_re_le_norm ⟪b, toEuclideanLin H b⟫_ℂ)).1
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self (E₀ + Δ)) (sq_nonneg ‖b‖)
    rw [h1, norm_sq_eq_add_of_projection hP hP2 v, hlam]
    linarith
  obtain ⟨E, Φ, hE, hΦ, hgap, hspan, hdist⟩ :=
    exists_isGapped_of_trial_state hH'h hr hφ (by rw [hH'P φ hPφ]; exact hres) horth'
  have hΦe : toEuclideanLin H' Φ = (E : ℂ) • Φ :=
    mem_groundSpace_iff.1 (hspan ▸ Submodule.mem_span_singleton_self Φ)
  have hH'P' : Commute H' P := hHP.add_left
    (((Commute.one_left P).sub_left (Commute.refl P)).smul_left _)
  -- the eigenvector lies in the range of `P`
  have hPΦ : toEuclideanLin P Φ = Φ := by
    have h1 : toEuclideanLin P Φ ∈ groundSpace H' E := by
      rw [mem_groundSpace_iff, ← toEuclideanLin_mul_apply, hH'P'.eq, toEuclideanLin_mul_apply, hΦe,
        map_smul]
    rw [hspan] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : c * c = c := by
      have h3 : toEuclideanLin P (toEuclideanLin P Φ) = toEuclideanLin P Φ := by
        rw [← toEuclideanLin_mul_apply, hP2]
      rw [← hc, map_smul, ← hc, smul_smul] at h3
      exact smul_left_injective ℂ (norm_pos_iff.1 (by rw [hΦ]; exact one_pos)) h3
    rcases mul_eq_zero.1 (show c * (c - 1) = 0 by rw [mul_sub, h2, mul_one, sub_self]) with h3 | h3
    · -- otherwise it is orthogonal to the trial state
      exfalso
      have h4 : ⟪φ, Φ⟫_ℂ = 0 := by
        rw [← hPφ, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
          hP.eq, ← hc, h3, zero_smul, inner_zero_right]
      have h5 : ‖φ - Φ‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℂ, h4, hφ, hΦ]
        norm_num
      have h6 : √2 * r / Δ < √2 := by
        rw [div_lt_iff₀ hΔ]
        exact mul_lt_mul_of_pos_left hr (Real.sqrt_pos.2 two_pos)
      have h7 : ‖φ - Φ‖ = √2 := by rw [← h5, Real.sqrt_sq (norm_nonneg _)]
      rw [h7] at hdist
      exact absurd hdist h6.not_ge
    · rw [← hc, sub_eq_zero.1 h3, one_smul]
  refine ⟨E, Φ, hE, hΦ, hPΦ, by rw [← hH'P Φ hPΦ, hΦe], fun v hv ↦ ?_, hdist⟩
  rw [← hH'P v hv]
  exact (hgap.posSemidef_sub_smul_one hH'h hΦ hspan).gap_le v

end Matrix

variable {e : I ↪ X} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The truncated Hamiltonian from a gap on a subspace.** Let `Ω` be a normalized ground state
with the gap `Δ` on the subspace `K` of `H = d + T`, `T` bounded and self-adjoint. Let the
projection `P` on the functions on a finite box `B` commute with the truncated Hamiltonian `H_B`,
let its range lie in `K`, and let it fix the restriction of `Ω`. Let the weight of `Ω` outside `B`
be at most `η²`, `η ≤ 1/2`, and let `‖1_B T 1_{Bᶜ} Ω‖ ≤ ρ` with `4 ρ ≤ Δ`. Then `H_B` has a
normalized eigenvector `Φ` in the range of `P`, with a gap of at least `Δ/2` on the range of `P`,
and `‖Ω - Φ‖ ≤ 2 η + 4 ρ / Δ`. The energy on the complement of `K` does not enter. -/
theorem exists_boxGap_on_of_crossing (hT : IsSelfAdjoint T) {K : Submodule ℂ ℓ²(X, ℂ)}
    {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ) (h : IsGappedGroundStateOn K d T Ω E₀ Δ)
    {P : Matrix I I ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (hHP : Commute (boxMatrix e d T) P)
    (hPK : ∀ v, toEuclideanLin P v = v → boxIncl e v ∈ K)
    (hPΩ : toEuclideanLin P (boxRestr e Ω) = boxRestr e Ω) {η ρ : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hη2 : η ≤ 1 / 2)
    (hρ : ‖cut (Set.range e) (T (cut (Set.range e)ᶜ Ω))‖ ≤ ρ) (hsmall : 4 * ρ ≤ Δ) :
    ∃ (E : ℝ) (Φ : EuclideanSpace ℂ I), ‖Φ‖ = 1 ∧ toEuclideanLin P Φ = Φ ∧
      toEuclideanLin (boxMatrix e d T) Φ = (E : ℂ) • Φ ∧
      (∀ v : EuclideanSpace ℂ I, toEuclideanLin P v = v →
        Δ / 2 * (‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2) ≤
          (⟪v, toEuclideanLin (boxMatrix e d T) v⟫_ℂ).re - E * ‖v‖ ^ 2) ∧
      ‖Ω - boxIncl e Φ‖ ≤ 2 * η + 4 * ρ / Δ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  obtain ⟨c, φ, hc, hφ, hφ1, hres, h5⟩ :=
    exists_trial_state_of_crossing h.norm_eq_one h.eigen hη hη2 hρ
  have hPφ : toEuclideanLin P φ = φ := by rw [hφ, map_smul, hPΩ]
  have horth (v : EuclideanSpace ℂ I) (hPv : toEuclideanLin P v = v) (hv : ⟪φ, v⟫_ℂ = 0) :
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin (boxMatrix e d T) v⟫_ℂ).re := by
    have h2 : ⟪boxRestr e Ω, v⟫_ℂ = 0 := by
      rw [hφ, inner_smul_left] at hv
      exact (mul_eq_zero.1 hv).resolve_left (by simpa using hc)
    have h3 : ⟪Ω, boxIncl e v⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_boxIncl, inner_conj_symm]
      exact h2
    have h4 := h.gap (boxIncl e v) (hPK v hPv) (finite_support_boxIncl e v) h3
    rwa [(boxIncl e).norm_map, ← re_inner_boxMatrix] at h4
  obtain ⟨E, Φ, -, hΦ, hPΦ, hΦe, hgap, hdist⟩ := exists_gap_on_of_trial_state
    (isHermitian_boxMatrix hT) hP hP2 hHP (by linarith : 2 * ρ < Δ) hφ1 hPφ hres horth
  refine ⟨E, Φ, hΦ, hPΦ, hΦe, fun v hv ↦ le_trans ?_ (hgap v hv), ?_⟩
  · have h6 : 0 ≤ ‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2 := by
      have := norm_inner_le_norm (𝕜 := ℂ) Φ v
      rw [hΦ, one_mul] at this
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) h6
  · have h7 : ‖Ω - boxIncl e Φ‖ ≤ ‖Ω - boxIncl e φ‖ + ‖φ - Φ‖ := by
      rw [← (boxIncl e).norm_map (φ - Φ), map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h8 : √2 * (2 * ρ) / Δ ≤ 4 * ρ / Δ := by
      have h9 : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by norm_num)
      rw [show 4 * ρ = 2 * (2 * ρ) by ring]
      gcongr
    linarith

end FluxTail

end LGT

end
