/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Perturbation
import LGTLean.Reduction.GaussPenaltyBound
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The effective Hamiltonian of the direct rotation and that of Feshbach–Schur

Let `H₀` be a bounded self-adjoint operator on a Hilbert space `E` of any dimension, zero on a
closed subspace `K` and `H₀ ≥ Δ > 0` on `Kᗮ`, and let `V` be bounded and self-adjoint. Two
effective Hamiltonians on `K` are in use.

* The *Schrieffer–Wolff* one, `H_SW = P U (H₀ + V) U* P`, with `U` the direct rotation
  (`ManyBody.DirectRotation.effective`). It is unitarily equivalent to the part of `H₀ + V` in
  the spectral subspace within `Δ / 2` of zero, without error.
* The second-order one of `LGT.Feshbach`, `-P V R V P`, with `R` the reduced resolvent.

The second-order coefficient of the Schrieffer–Wolff expansion is `-P V R V P`, and for
`5 ‖V‖ ≤ Δ`

`‖H_SW - (P V P - P V R V P)‖ ≤ (125 / 8) ‖V‖³ / Δ²`,

for any dimension (`LGT.DirectRotationFeshbach.norm_effective_sub_le`). In `LGT.Feshbach` the
two sides are compared through eigenvectors, where the energy dependence of the Schur complement
is estimated. Here the comparison is between operators, and the eigenvalues, with their
multiplicities, follow from the unitary equivalence. The specialization to a Gauss-law penalty
is `LGT.DirectRotationFeshbach.norm_effective_add_secondOrder_le`.

The first two sections state no gauge theory and belong in QICLean, with `LGT.Feshbach`.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `Heff` and `H1` (lines 981 and 1003). For the penalty, Zohar, Cirac and
Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760) and lines 1815–1834.

## Main definitions

* `LGT.DirectRotationFeshbach.lowProj` — the spectral projection of `H₀ + V` near zero.

## Main results

* `LGT.DirectRotationFeshbach.isBallSeparated`, `LGT.DirectRotationFeshbach.spectralProj_eq` —
  the spectral hypotheses of `ManyBody.SchriefferWolff` from the gap on `Kᗮ`.
* `LGT.DirectRotationFeshbach.effectiveCoeff_two_apply` — equality of the second orders.
* `LGT.DirectRotationFeshbach.norm_effective_sub_le` — the comparison.
* `LGT.DirectRotationFeshbach.finrank_eigenspace` — `H₀ + V` and `H_SW` have the same eigenvalues
  in `(-Δ / 2, Δ / 2)`, with the same multiplicities.
* `LGT.DirectRotationFeshbach.norm_effective_add_secondOrder_le` — the Gauss-law penalty.
-/

open ManyBody

open scoped InnerProductSpace

namespace LGT

namespace DirectRotationFeshbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K : Submodule ℂ E} [K.HasOrthogonalProjection] {H₀ V : E →L[ℂ] E} {Δ : ℝ}

/-! ### The spectrum of an operator with a gap above its kernel -/

section Spectrum

variable (hH : IsSelfAdjoint H₀) (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
  (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
include hH hK hgap

omit [K.HasOrthogonalProjection] hgap in
/-- `H₀` maps `E` into `Kᗮ`. -/
private theorem apply_mem (x : E) : H₀ x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h := hH.isSymmetric u x
  rw [ContinuousLinearMap.coe_coe, hK u hu, inner_zero_left] at h
  exact h.symm

omit [K.HasOrthogonalProjection] hK in
private theorem re_inner_ge {y : E} (hy : y ∈ Kᗮ) : Δ * ‖y‖ ^ 2 ≤ RCLike.re ⟪H₀ y, y⟫_ℂ := by
  have h := hH.isSymmetric y y
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h]
  exact hgap y hy

include hΔ in
/-- The spectrum of `H₀` consists of zero and of points of `[Δ, ∞)`. -/
theorem spectrum_dichotomy {t : ℝ} (ht : t ∈ spectrum ℝ H₀) : t = 0 ∨ Δ ≤ t := by
  by_contra! hcon
  obtain ⟨h0, h1⟩ := hcon
  refine spectrum.notMem_iff.mpr ?_ ht
  set P := K.starProjection
  set T : E →L[ℂ] E := algebraMap ℝ (E →L[ℂ] E) t - H₀ with hT
  have hTx : ∀ x, T x = (t : ℂ) • x - H₀ x := fun x ↦ by
    rw [hT, Algebra.algebraMap_eq_smul_one]
    simp
  -- the components along `K` and `Kᗮ`
  have hP : ∀ x, P x ∈ K := K.starProjection_apply_mem
  have hQ : ∀ x, x - P x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal
  have hn : ∀ x, ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := fun x ↦ by
    have h2 := K.norm_sq_eq_add_norm_sq_starProjection x
    rwa [Submodule.starProjection_orthogonal] at h2
  have hHx : ∀ x, RCLike.re ⟪H₀ x, x⟫_ℂ = RCLike.re ⟪H₀ (x - P x), x - P x⟫_ℂ := fun x ↦ by
    rw [map_sub, hK _ (hP x), sub_zero, inner_sub_right,
      Submodule.inner_left_of_mem_orthogonal (hP x) (apply_mem hH hK x), sub_zero]
  have key : ∀ x : E, RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T (c := ⟨-t, by linarith⟩)
      (by exact_mod_cast neg_pos.mpr hneg) fun x ↦ ?_
    have h2 := re_inner_ge hH hgap (hQ x)
    rw [← hHx] at h2
    have h3 : RCLike.re ⟪T x, x⟫_ℂ = t * ‖x‖ ^ 2 - RCLike.re ⟪H₀ x, x⟫_ℂ := by
      rw [hTx, inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal, ← key x]
      simp
    have h4 := RCLike.abs_re_le_norm ⟪T x, x⟫_ℂ
    have h5 := neg_abs_le (RCLike.re ⟪T x, x⟫_ℂ)
    have h6 : 0 ≤ Δ * ‖x - P x‖ ^ 2 := by positivity
    change ‖x‖ ^ 2 * (-t) ≤ _
    nlinarith
  · set r : E →L[ℂ] E := 2 * P - 1 with hr
    have hPP : P * P = P := (isStarProjection_starProjection (U := K)).isIdempotentElem
    have hrr : r * r = 1 := by
      have : r * r = 4 * (P * P) - 4 * P + 1 := by rw [hr]; noncomm_ring
      rw [this, hPP]
      abel
    have hrx : ∀ x, r x = P x - (x - P x) := fun x ↦ by
      rw [hr, two_mul]
      change P x + P x - x = _
      abel
    have hS : IsUnit (T * r) := by
      have hmin : 0 < min t (Δ - t) := lt_min hpos (by linarith)
      refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
        (c := ⟨min t (Δ - t), hmin.le⟩) (by exact_mod_cast hmin) fun x ↦ ?_
      have h2 := re_inner_ge hH hgap (hQ x)
      have h3 : RCLike.re ⟪(T * r) x, x⟫_ℂ =
          t * ‖P x‖ ^ 2 - t * ‖x - P x‖ ^ 2 + RCLike.re ⟪H₀ (x - P x), x - P x⟫_ℂ := by
        have h4 : (T * r) x = (t : ℂ) • P x - (t : ℂ) • (x - P x) + H₀ (x - P x) := by
          rw [mul_apply_eq_comp, hrx, map_sub, hTx, hTx, hK _ (hP x)]
          abel
        have h5 : ∀ y, ⟪y, x⟫_ℂ = ⟪y, P x⟫_ℂ + ⟪y, x - P x⟫_ℂ := fun y ↦ by
          rw [← inner_add_right, add_sub_cancel]
        have h6 : ⟪P x, x - P x⟫_ℂ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (hP x) (hQ x)
        have h7 : ⟪x - P x, P x⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (hP x) (hQ x)
        have h8 : ⟪H₀ (x - P x), P x⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (hP x) (apply_mem hH hK _)
        rw [h4, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, h5 (P x),
          h5 (x - P x), h5 (H₀ _), h6, h7, h8, zero_add, zero_add, add_zero, map_add, map_sub,
          Complex.conj_ofReal, ← key (P x), ← key (x - P x)]
        simp
      have h4 := (RCLike.re_le_norm ⟪(T * r) x, x⟫_ℂ)
      change ‖x‖ ^ 2 * min t (Δ - t) ≤ _
      refine le_trans ?_ h4
      rw [h3, hn x]
      nlinarith [min_le_left t (Δ - t), min_le_right t (Δ - t), sq_nonneg ‖P x‖,
        sq_nonneg ‖x - P x‖]
    have h2 : T = T * r * r := by rw [mul_assoc, hrr, mul_one]
    rw [h2]
    exact hS.mul ⟨⟨r, r, hrr, hrr⟩, rfl⟩

include hΔ in
/-- Zero is separated from the rest of the spectrum of `H₀` by `Δ`. -/
theorem isBallSeparated : IsBallSeparated H₀ {0} Δ :=
  ⟨0, 0, le_rfl, .inl ⟨fun x hx ↦ by rw [hx.2, sub_zero, abs_zero], fun x hx ↦ by
    rcases spectrum_dichotomy hH hK hΔ hgap hx.1 with h | h
    · exact absurd h hx.2
    · rw [zero_add, sub_zero]
      exact h.trans (le_abs_self x)⟩⟩

include hΔ in
/-- The spectral projection of `H₀` at zero is the orthogonal projection onto `K`. -/
theorem spectralProj_eq : spectralProj {0} H₀ = K.starProjection := by
  have hs := (isBallSeparated hH hK hΔ hgap).hasSpectralGap
  have hc := hs.continuousOn hΔ
  have hp := isStarProjection_spectralProj hs hΔ
  have h1 : ∀ x ∈ K, spectralProj {0} H₀ x = x := fun x hx ↦ by
    rw [spectralProj, DirectRotation.cfc_apply_of_eigenvector hH hc (t := 0) (by simp [hK x hx])]
    simp
  have h2 : H₀ * spectralProj {0} H₀ = 0 := by
    have h3 : cfc (fun x : ℝ ↦ x) H₀ * spectralProj {0} H₀ = 0 := by
      rw [spectralProj, ← cfc_mul _ _ H₀ (continuousOn_id' _) hc, ← cfc_zero (R := ℝ) H₀]
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x = 0 <;> simp [hx]
    rwa [cfc_id' ℝ H₀] at h3
  have h3 : ∀ x, spectralProj {0} H₀ x ∈ K := fun x ↦ by
    set y := spectralProj {0} H₀ x
    have h4 : H₀ y = 0 := congrArg (fun T : E →L[ℂ] E ↦ T x) h2
    have h5 := hgap _ (K.sub_starProjection_mem_orthogonal y)
    rw [map_sub, h4, hK _ (K.starProjection_apply_mem y), sub_zero, inner_zero_right,
      map_zero] at h5
    have h6 : ‖y - K.starProjection y‖ = 0 := by
      by_contra h7
      have : 0 < ‖y - K.starProjection y‖ ^ 2 := by positivity
      nlinarith
    rw [sub_eq_zero.mp (norm_eq_zero.mp h6)]
    exact K.starProjection_apply_mem y
  ext x
  have h4 : spectralProj {0} H₀ (x - K.starProjection x) = 0 := by
    set z := x - K.starProjection x
    have h5 : ⟪spectralProj {0} H₀ z, z⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (h3 z) (K.sub_starProjection_mem_orthogonal x)
    have h6 : ⟪spectralProj {0} H₀ z, spectralProj {0} H₀ z⟫_ℂ = 0 := by
      have h7 := hp.isSelfAdjoint.isSymmetric (spectralProj {0} H₀ z) z
      have h8 : spectralProj {0} H₀ (spectralProj {0} H₀ z) = spectralProj {0} H₀ z :=
        congrArg (fun T : E →L[ℂ] E ↦ T z) hp.isIdempotentElem
      rw [ContinuousLinearMap.coe_coe, h8, h5] at h7
      exact h7.symm
    exact inner_self_eq_zero.mp h6
  rw [map_sub, h1 _ (K.starProjection_apply_mem x), sub_eq_zero] at h4
  exact h4

end Spectrum

/-! ### The comparison -/

section Compare

variable (hH : IsSelfAdjoint H₀) (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
  (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)

/-- The spectral projection of `H₀ + V` for the spectrum within `Δ / 2` of zero. -/
noncomputable def lowProj (H₀ V : E →L[ℂ] E) (Δ : ℝ) : E →L[ℂ] E :=
  SchriefferWolff.perturbedProj H₀ V {0} Δ 1

include hH hK hΔ hgap

/-- **The second orders agree**: if `R` inverts `H₀` on the part of `V K` in `Kᗮ`, then
`H_{eff,2} = -P V R V P`. Source: arXiv:1105.0675, `H1`, line 1003. -/
theorem effectiveCoeff_two_apply {κ : ℝ} {L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)}
    (hL : IsGapInverse K.starProjection H₀ κ L) {R : E →ₗ[ℂ] E}
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x - K.starProjection (V x)) (x : E) :
    SchriefferWolff.effectiveCoeff K.starProjection L V 2 x = Feshbach.effective K V R x := by
  have hp := isStarProjection_starProjection (U := K)
  have hz : H₀ * K.starProjection = (0 : ℂ) • K.starProjection := by
    ext y
    simp [hK _ (K.starProjection_apply_mem y)]
  have hz' : K.starProjection * H₀ = 0 := by
    have h := congrArg star hz
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hH.star_eq, zero_smul, star_zero] at h
  have hc : Commute K.starProjection H₀ := by
    rw [Commute, SemiconjBy, hz', hz, zero_smul]
  rw [SchriefferWolff.effectiveCoeff_two_eq_neg_mul hp.isIdempotentElem
    (isClosedDerivation_inner H₀) hL (mem_graph_innerDerivation.mpr (by
      rw [Ring.lie_def, hc.eq, sub_self])) (SchriefferWolff.isScalarOn_inner hc hz)]
  -- `L V` and `R V` agree on `K`
  set y := K.starProjection x with hy
  have hyK : y ∈ K := K.starProjection_apply_mem x
  have h1 : L V y = R (V y) := by
    have h2 := congrArg (fun T : E →L[ℂ] E ↦ T y) (hL.lie_apply V)
    have hPy : K.starProjection y = y := K.starProjection_eq_self_iff.mpr hyK
    have h3 : H₀ (L V y) = V y - K.starProjection (V y) := by
      have h4 : (offDiag K.starProjection V) y = V y - K.starProjection (V y) := by
        change K.starProjection (V (y - K.starProjection y)) +
          (V (K.starProjection y) - K.starProjection (V (K.starProjection y))) = _
        rw [hPy, sub_self, map_zero, map_zero, zero_add]
      have h5 : ⁅H₀, L V⁆ y = H₀ (L V y) - L V (H₀ y) := rfl
      rw [← h4, ← hL.lie_apply V, h5, hK y hyK, map_zero, sub_zero]
    have h4 : L V y ∈ Kᗮ := by
      have h5 := congrArg (fun T : E →L[ℂ] E ↦ T y) ((hL.isOffDiag V).mul_right_eq)
      change L V (K.starProjection y) = L V y - K.starProjection (L V y) at h5
      rw [hPy] at h5
      rw [h5]
      exact K.sub_starProjection_mem_orthogonal _
    have h5 : L V y - R (V y) ∈ Kᗮ := Submodule.sub_mem _ h4 (hR y hyK).1
    have h6 := hgap _ h5
    rw [map_sub, h3, (hR y hyK).2, sub_self, inner_zero_right, map_zero] at h6
    have h7 : ‖L V y - R (V y)‖ = 0 := by
      by_contra h8
      have : 0 < ‖L V y - R (V y)‖ ^ 2 := by positivity
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h7)
  rw [Feshbach.effective_apply, ← hy, ContinuousLinearMap.coe_coe, ← h1]
  rfl

/-- **Schrieffer–Wolff against Feshbach–Schur.** Let `H₀` and `V` be bounded self-adjoint
operators on a Hilbert space of any dimension, with `H₀ = 0` on `K` and `H₀ ≥ Δ` on `Kᗮ`, and
`5 ‖V‖ ≤ Δ`. The effective Hamiltonian of the direct rotation, which is unitarily equivalent to
`H₀ + V` on the spectral subspace near zero, differs from `P V P - P V R V P` by at most
`(125 / 8) ‖V‖³ / Δ²`. Source: arXiv:1105.0675, `Heff`, line 981, where no bound is stated. -/
theorem norm_effective_sub_le (hV : IsSelfAdjoint V) (hv : 5 * ‖V‖ ≤ Δ) {R : E →ₗ[ℂ] E}
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x - K.starProjection (V x)) (x : E) :
    ‖DirectRotation.effective K.starProjection (lowProj H₀ V Δ) (H₀ + V) x -
        (K.starProjection (V (K.starProjection x)) + Feshbach.effective K V R x)‖ ≤
      125 / 8 * ‖V‖ ^ 3 / Δ ^ 2 * ‖x‖ := by
  have hb := isBallSeparated hH hK hΔ hgap
  obtain ⟨L, hL⟩ := exists_isGapInverse hΔ hH hb
  have hq : 5 * Δ⁻¹ * ‖V‖ * |(1 : ℝ)| ≤ 1 := by
    rw [abs_one, mul_one, mul_right_comm, ← div_eq_mul_inv, div_le_one hΔ]
    exact hv
  have h := SchriefferWolff.norm_effective_sub_second_order_le hH hV hb.hasSpectralGap hΔ hL
    le_rfl hq
  rw [spectralProj_eq hH hK hΔ hgap] at h hL
  rw [Complex.ofReal_one, one_smul, one_smul, one_pow, one_smul, abs_one, one_mul] at h
  have h1 : K.starProjection * H₀ = 0 := by
    have h2 : H₀ * K.starProjection = 0 := by
      ext y
      exact hK _ (K.starProjection_apply_mem y)
    have h3 := congrArg star h2
    rwa [star_mul, (isStarProjection_starProjection (U := K)).isSelfAdjoint.star_eq, hH.star_eq,
      star_zero] at h3
  rw [h1, zero_add] at h
  have h2 := (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  rw [← effectiveCoeff_two_apply hH hK hΔ hgap hL hR]
  refine le_of_eq_of_le ?_ (h2.trans_eq (by rw [inv_pow]; ring))
  rfl

/-- `lowProj` is within `(5 / 2) ‖V‖ / Δ ≤ 1 / 2` of the projection onto `K`, so that the exact
statements of `ManyBody.DirectRotation` on spectrum and multiplicities apply. -/
theorem norm_lowProj_sub_le (hV : IsSelfAdjoint V) (hv : 5 * ‖V‖ ≤ Δ) :
    ‖lowProj H₀ V Δ - K.starProjection‖ ≤ 5 / 2 * ‖V‖ / Δ := by
  have hb := isBallSeparated hH hK hΔ hgap
  obtain ⟨L, hL⟩ := exists_isGapInverse hΔ hH hb
  have hq : 5 * Δ⁻¹ * ‖V‖ * |(1 : ℝ)| ≤ 1 := by
    rw [abs_one, mul_one, mul_right_comm, ← div_eq_mul_inv, div_le_one hΔ]
    exact hv
  have h := SchriefferWolff.norm_perturbedProj_sub_le hH hV hb.hasSpectralGap hΔ hL le_rfl hq
  rw [spectralProj_eq hH hK hΔ hgap] at h
  exact h.trans_eq (by rw [abs_one]; ring)

omit [CompleteSpace E] [K.HasOrthogonalProjection] hH hK hΔ hgap in
private theorem mem_spectrum {T : E →L[ℂ] E} {t : ℝ} {x : E} (hx0 : x ≠ 0)
    (hx : T x = (t : ℂ) • x) : t ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h1 : (u : E →L[ℂ] E) x = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one]
    simp [hx]
  have h2 : (↑u⁻¹ : E →L[ℂ] E) ((u : E →L[ℂ] E) x) = x :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) u.inv_mul
  rw [h1, map_zero] at h2
  exact hx0 h2.symm

/-- **Low-energy eigenvalues and multiplicities.** For `5 ‖V‖ ≤ Δ` and `|t| < Δ / 2`, the
multiplicity of `t` as an eigenvalue of `H₀ + V` is that of `t` as an eigenvalue of the effective
Hamiltonian of the direct rotation on `K`. Source: arXiv:1105.0675, lines 846–850. -/
theorem finrank_eigenspace (hV : IsSelfAdjoint V) (hv : 5 * ‖V‖ ≤ Δ) {t : ℝ}
    (ht : |t| < Δ / 2) :
    Module.finrank ℂ (Module.End.eigenspace ((H₀ + V : E →L[ℂ] E) : E →ₗ[ℂ] E) (t : ℂ)) =
      Module.finrank ℂ ↥(Module.End.eigenspace ((DirectRotation.effective K.starProjection
        (lowProj H₀ V Δ) (H₀ + V) : E →L[ℂ] E) : E →ₗ[ℂ] E) (t : ℂ) ⊓
          LinearMap.range (K.starProjection : E →ₗ[ℂ] E)) := by
  have hb := (isBallSeparated hH hK hΔ hgap).hasSpectralGap
  have hn := norm_nonneg V
  have hVn : ‖H₀ + V - H₀‖ = ‖V‖ := by rw [add_sub_cancel_left]
  have hlow : lowProj H₀ V Δ = spectralProj (nearSpectrum H₀ {0} (Δ / 2)) (H₀ + V) := by
    rw [lowProj, SchriefferWolff.perturbedProj, Complex.ofReal_one, one_smul]
  by_cases h0 : (0 : ℝ) ∈ spectrum ℝ H₀
  · have h1 := norm_lowProj_sub_le hH hK hΔ hgap hV hv
    have h2 : 5 / 2 * ‖V‖ / Δ < 1 := by
      rw [div_lt_one hΔ]
      linarith
    rw [hlow] at h1 ⊢
    exact DirectRotation.finrank_eigenspace isStarProjection_starProjection (hH.add hV)
      (hb.of_norm_sub_le hH (δ := Δ / 2) (by linarith) (by linarith)) (by linarith)
      (h1.trans_lt h2) (mem_nearSpectrum.mpr ⟨0, ⟨h0, rfl⟩, by rwa [sub_zero]⟩)
  · have h1 : Module.End.eigenspace ((H₀ + V : E →L[ℂ] E) : E →ₗ[ℂ] E) (t : ℂ) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
      by_contra hx0
      obtain ⟨y, hy, hty⟩ := exists_mem_spectrum_abs_sub_le hH
        (mem_spectrum hx0 (Module.End.mem_eigenspace_iff.mp hx))
      rcases spectrum_dichotomy hH hK hΔ hgap hy with rfl | h2
      · exact h0 hy
      · have h3 := abs_lt.mp ht
        have h4 := abs_le.mp hty
        linarith [h4.1]
    have h2 : LinearMap.range (K.starProjection : E →ₗ[ℂ] E) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr ?_
      rintro _ ⟨x, rfl⟩
      by_contra hx0
      exact h0 (mem_spectrum hx0 (by
        rw [ContinuousLinearMap.coe_coe, hK _ (K.starProjection_apply_mem x)]
        simp))
    rw [h1, h2, inf_bot_eq]

end Compare

/-! ### The Gauss-law penalty -/

section Penalty

open GaussPenalty GaussPenaltyBound

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {G : ι → Module.End ℂ M} {V : κ → Module.End ℂ M}
  {δ : κ → ι → ℂ} {l g c v : ℝ}

/-- **The effective Hamiltonian of a Gauss-law penalty as an operator.** Let the penalty
`H_G = λ Σ_n G_n²` have `Σ_n ‖G_n x‖² ≥ g ‖x‖²` off the gauge-invariant subspace `K`, let every
term of the symmetric perturbation `V = Σ_k V_k` shift the generators by `δ_k` with
`Σ_n δ_{k n}² = c`, and let `‖V‖ ≤ v` with `5 v ≤ λ g`. Then the effective Hamiltonian
`P U (H_G + V) U* P` of the direct rotation differs from `-(λ c)⁻¹ P V² P` by at most
`(125 / 8) v³ / (λ g)²`. The Hilbert space may be of infinite dimension; `N` and `W` are `H_G` and
`V` as bounded operators. Source: arXiv:1503.02312, `eq:HG` (lines 1749–1760) and lines
1815–1834, where no bound is given. -/
theorem norm_effective_add_secondOrder_le [(gaugeInvariant G).HasOrthogonalProjection]
    (hG : ∀ n, (G n).IsSymmetric) (hl : 0 < l) (hg : 0 < g)
    (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2) (hc0 : c ≠ 0)
    (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) {N W : M →L[ℂ] M}
    (hN : (N : M →ₗ[ℂ] M) = penalty G (l : ℂ)) (hW : (W : M →ₗ[ℂ] M) = ∑ k, V k)
    (hWs : IsSelfAdjoint W) (hv : ‖W‖ ≤ v) (hv5 : 5 * v ≤ l * g) (x : M) :
    ‖DirectRotation.effective (gaugeInvariant G).starProjection (lowProj N W (l * g)) (N + W) x +
        ((l * c : ℝ) : ℂ)⁻¹ • (gaugeInvariant G).starProjection
          (W (W ((gaugeInvariant G).starProjection x)))‖ ≤
      125 / 8 * v ^ 3 / (l * g) ^ 2 * ‖x‖ := by
  have hlg : 0 < l * g := mul_pos hl hg
  have hNx : ∀ x, N x = penalty G (l : ℂ) x := fun x ↦ LinearMap.congr_fun hN x
  have hK : ∀ x ∈ gaugeInvariant G, N x = 0 := fun x hx ↦
    (hNx x).trans (penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx))
  have hR := resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc
  rw [← hW, ← hN] at hR
  -- the perturbation has no matrix elements inside the gauge-invariant subspace
  have hPW : ∀ x ∈ gaugeInvariant G, (gaugeInvariant G).starProjection (W x) = 0 := fun x hx ↦ by
    refine (gaugeInvariant G).starProjection_apply_eq_zero_iff.mpr ?_
    have h3 := Submodule.smul_mem _ ((l * c : ℝ) : ℂ) (hR x hx).1
    rwa [LinearMap.smul_apply, one_apply_eq_self, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hl.ne' hc0)), one_smul] at h3
  have hNs : IsSelfAdjoint N := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, hN]
    exact isSymmetric_penalty hG l
  have h := norm_effective_sub_le (K := gaugeInvariant G) (R := ((l * c : ℝ) : ℂ)⁻¹ • 1) hNs hK
    hlg (fun x hx ↦ by rw [hNx]; exact gap_penalty hG hl.le hint x hx) hWs (by linarith)
    (fun x hx ↦ ⟨(hR x hx).1, by rw [hPW x hx, sub_zero]; exact (hR x hx).2⟩) x
  rw [hPW _ ((gaugeInvariant G).starProjection_apply_mem x), zero_add,
    Feshbach.effective_smul_one_apply, sub_neg_eq_add] at h
  refine h.trans ?_
  gcongr

end Penalty

end DirectRotationFeshbach

end LGT
