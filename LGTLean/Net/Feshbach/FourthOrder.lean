/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.FourthOrderConstants
import LGTLean.Net.Feshbach.FourthOrderTerms

/-!
# The low spectrum to fourth order

Let `H₀` be symmetric, vanish on `K` and be at least `Δ > 0` on `Kᗮ`; let `D` commute with `H₀`,
and let `V` satisfy `P V P = 0`, with `4 (‖V‖ + ‖D‖) ≤ Δ`. The levels of `H₀ + D + V` below the
dimension of `K`, its lowest eigenvalues with multiplicity in finite dimension, are those of

`T = D + B + P V R V R V P + C - ½ (A B + B A)`

on `K`, up to an explicit error: `LGT.Feshbach.abs_level_sub_level_fourthOrder_add_le`. The error
is `32 ‖V‖⁶ / Δ⁵` when `D = 0` and `V` has odd parity. The constants depend on neither the
dimension nor the number of terms of the operators, and no dimension is assumed finite.

The argument is the Feshbach–Schur one, for quadratic forms. For the upper bound the energy of the
trial vector `φ - R V φ + R V R V φ` is computed exactly, and equals the energy of `T` at
`φ + ½ N φ` up to the error, `N` being the norm of the amplitude. For the lower bound a vector `x`
with `P x = φ` differs from the trial vector by a vector of `Kᗮ`, which lowers the energy by at
most the square of the residual over the gap; the part of the residual which is not small is
`T - c` applied to `φ + ½ N φ`, and is removed by passing to `(1 - η (T - c)) (φ + ½ N φ)`.
`P V P = 0` is no loss of generality: a nonzero `P V P` is part of `D` if it commutes with `H₀`.

This file states no gauge theory, and belongs in QICLean.

## Main results

* `LGT.Feshbach.abs_level_sub_level_fourthOrder_add_le` — the comparison.
* `LGT.Feshbach.abs_level_sub_level_fourthOrder_add_thirdOrder_le` — `D = 0`, any parity.

## References

* arXiv:1105.0675 (Bravyi, DiVincenzo, Loss), lines 1003 (`H1`), 1012 (`Heff3`), 1022 (`Heff4`) and
  1061 (`Heff4simple`): the effective Hamiltonian of the Schrieffer–Wolff transformation to fourth
  order, equal to `B + P V R V R V P + C - ½ (A B + B A)` for `D = 0` and `P V P = 0`. The proof
  here is not the one of that paper, which compares the two methods in lines 232–305; the error
  bound with explicit constants is not in the paper.
-/

namespace LGT

namespace Feshbach

open FourthOrder

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-! ### The comparison -/

section Comparison

variable [K.HasOrthogonalProjection] {H₀ D V R : E →ₗ[ℂ] E} {T : K →ₗ[ℂ] K}
  {Δ w δ k t e₃ e₅ c : ℝ}

/-- The hypotheses of the comparison, with all bounds in units of the gap `Δ`. -/
private structure Setting (K : Submodule ℂ E) [K.HasOrthogonalProjection] (H₀ D V R : E →ₗ[ℂ] E)
    (T : K →ₗ[ℂ] K) (Δ w δ k t e₃ e₅ : ℝ) : Prop where
  hH₀ : H₀.IsSymmetric
  hK : ∀ x ∈ K, H₀ x = 0
  hΔ : 0 < Δ
  hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ
  hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x
  hD : D.IsSymmetric
  hDK : ∀ x ∈ K, D x ∈ K
  hDR : ∀ x, R (D x) = D (R x)
  hV : V.IsSymmetric
  h1 : ∀ x ∈ K, K.starProjection (V x) = 0
  hT : ∀ φ : K, (T φ : E) = D φ + fourthOrder K V R φ + thirdOrder K V R φ
  hw : 0 ≤ w
  hδ : 0 ≤ δ
  hwδ : w + δ ≤ 1 / 4
  hk : 0 ≤ k
  hkδ : k ≤ 2 * δ * w
  ht : 0 ≤ t
  htw : t ≤ w ^ 3
  he₃ : 0 ≤ e₃
  he₅ : 0 ≤ e₅
  hv : ∀ x, ‖V x‖ ≤ w * Δ * ‖x‖
  hd : ∀ x, ‖D x‖ ≤ δ * Δ * ‖x‖
  hκ : ∀ x, ‖D (V x) - V (D x)‖ ≤ k * Δ ^ 2 * ‖x‖
  hτ : ∀ x ∈ K, ‖thirdOrder K V R x‖ ≤ t * Δ * ‖x‖
  hε₃ : ∀ x ∈ K, ‖K.starProjection (V (R (R (V (R (V x))))))‖ ≤ e₃ * ‖x‖
  hε₅ : ∀ x ∈ K, ‖K.starProjection (V (R (V (R (V (R (V (R (V x)))))))))‖ ≤ e₅ * Δ * ‖x‖

namespace Setting

variable (h : Setting K H₀ D V R T Δ w δ k t e₃ e₅)
include h

private theorem hr (x : E) : ‖R x‖ ≤ Δ⁻¹ * ‖x‖ := norm_resolvent_apply_le h.hΔ h.hgap h.hR x

private theorem hvr : w * Δ * Δ⁻¹ = w := mul_inv_cancel_right₀ h.hΔ.ne' w

private theorem hv0 : 0 ≤ w * Δ := mul_nonneg h.hw h.hΔ.le

private theorem hw1 : w ≤ 1 / 4 := by linarith [h.hwδ, h.hδ]

private theorem error_nonneg : 0 ≤ Δ * totalError w δ k t e₃ e₅ := by
  have := h.hw; have := h.hδ; have := h.hk; have := h.ht; have := h.he₃; have := h.he₅
  have := h.hΔ
  rw [totalError]
  positivity

/-- The operator `N` on `K`. -/
private noncomputable def normOn (_ : Setting K H₀ D V R T Δ w δ k t e₃ e₅) : K →ₗ[ℂ] K :=
  (normalization K V R).restrict fun _ _ ↦ K.starProjection_apply_mem _

private theorem coe_normOn (φ : K) : (h.normOn φ : E) = normalization K V R φ := rfl

private theorem norm_excitation_le (x : E) : ‖excitation V R 2 x‖ ≤ 5 / 4 * w * ‖x‖ := by
  refine (norm_excitation_two_le h.hv0 h.hv (inv_nonneg.mpr h.hΔ.le) h.hr x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [h.hvr]
  nlinarith [mul_le_mul_of_nonneg_left h.hw1 h.hw]

private theorem norm_normOn_le (φ : K) : ‖h.normOn φ‖ ≤ 25 / 16 * w ^ 2 * ‖φ‖ := by
  refine (norm_normalization_le h.hv0 h.hv (inv_nonneg.mpr h.hΔ.le) h.hr (φ : E)).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [h.hvr]
  have h1 : w + w ^ 2 ≤ 5 / 4 * w := by nlinarith [mul_le_mul_of_nonneg_left h.hw1 h.hw]
  exact (pow_le_pow_left₀ (add_nonneg h.hw (sq_nonneg w)) h1 2).trans_eq (by ring)

private theorem re_inner_normOn (φ : K) :
    RCLike.re ⟪h.normOn φ, φ⟫_ℂ = ‖excitation V R 2 (φ : E)‖ ^ 2 := by
  rw [Submodule.coe_inner, h.coe_normOn, inner_normalization h.hH₀ h.hV h.hR _ φ.property,
    inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem norm_sandwich_le {x : E} (φ : K) {b : ℝ} (hx : ‖x‖ ≤ b * ‖φ‖) :
    ‖K.starProjection (V x)‖ ≤ w * b * Δ * ‖φ‖ :=
  (K.norm_starProjection_apply_le _).trans ((h.hv x).trans
    ((mul_le_mul_of_nonneg_left hx h.hv0).trans_eq (by ring)))

private theorem norm_coupling_le {x : E} (φ : K) {b : ℝ} (hx : ‖x‖ ≤ b * ‖φ‖) :
    ‖R (V x)‖ ≤ w * b * ‖φ‖ := by
  have := norm_resolvent_coupling_le h.hv0 h.hv (inv_nonneg.mpr h.hΔ.le) h.hr hx
  rwa [h.hvr, ← mul_assoc] at this

private theorem norm_admixture_le (φ : K) : ‖admixture K V R φ‖ ≤ w ^ 2 * ‖φ‖ := by
  have h1 := norm_resolvent_coupling_le h.hv0 h.hv (inv_nonneg.mpr h.hΔ.le) h.hr (le_refl ‖(φ : E)‖)
  have h2 := norm_coupling_resolvent_le h.hv0 h.hv (inv_nonneg.mpr h.hΔ.le) h.hr h1
  rw [h.hvr] at h2
  rw [admixture_apply, K.starProjection_eq_self_iff.mpr φ.property]
  exact (K.norm_starProjection_apply_le _).trans (h2.trans_eq (by rw [← mul_assoc, sq]; rfl))

private theorem norm_effective_le (φ : K) : ‖effective K V R φ‖ ≤ w ^ 2 * Δ * ‖φ‖ := by
  rw [effective_apply, norm_neg, K.starProjection_eq_self_iff.mpr φ.property]
  exact (h.norm_sandwich_le φ (h.norm_coupling_le φ (one_mul ‖φ‖).ge)).trans_eq (by ring)

private theorem norm_third_add_fourth_le (φ : K) :
    ‖thirdOrder K V R φ + connectedFourth K V R φ‖ ≤ (t + w ^ 4) * Δ * ‖φ‖ := by
  have h4 : ‖connectedFourth K V R φ‖ ≤ w ^ 4 * Δ * ‖φ‖ := by
    rw [connectedFourth_apply, norm_neg, K.starProjection_eq_self_iff.mpr φ.property]
    exact (h.norm_sandwich_le φ (h.norm_coupling_le φ (h.norm_coupling_le φ
      (h.norm_coupling_le φ (one_mul ‖φ‖).ge)))).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add (h.hτ φ φ.property) h4).trans_eq (by
    rw [Submodule.norm_coe]; ring))

private theorem norm_sub_smul_le (hc : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ) (x : E) :
    ‖D x - (c : ℂ) • x‖ ≤ (2 * δ + 11 / 8 * w ^ 2) * Δ * ‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  linarith [h.hd x, mul_le_mul_of_nonneg_right hc (norm_nonneg x)]

omit h in
private theorem re_inner_sub_smul_right {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℝ) (x y z : F) :
    RCLike.re ⟪x, y - (c : ℂ) • z⟫_ℂ = RCLike.re ⟪x, y⟫_ℂ - c * RCLike.re ⟪x, z⟫_ℂ := by
  rw [inner_sub_right, inner_smul_right, map_sub]
  exact congrArg _ (Complex.re_ofReal_mul c _)

/-- **The energy of the trial vector** `φ - X φ` is that of the effective Hamiltonian at
`φ + ½ N φ`. -/
private theorem abs_form_sub_le (hc : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ) (φ : K) :
    |RCLike.re ⟪(φ : E) - excitation V R 2 φ, (H₀ + D + V) (φ - excitation V R 2 φ)⟫_ℂ -
        c * ‖(φ : E) - excitation V R 2 φ‖ ^ 2 -
        RCLike.re ⟪φ + (2⁻¹ : ℂ) • h.normOn φ,
          (T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) (φ + (2⁻¹ : ℂ) • h.normOn φ)⟫_ℂ| ≤
      Δ * formError w δ k t e₃ e₅ * ‖φ‖ ^ 2 := by
  have hw := h.hw
  have hΔ := h.hΔ.le
  have hB := isSymmetric_effective_resolvent h.hH₀ h.hV h.hR
  have hA := isSymmetric_admixture h.hH₀ h.hV h.hR
  have hW := (hB.add (isSymmetric_thirdOrder h.hH₀ h.hV h.hR)).add
    (isSymmetric_connectedFourth h.hH₀ h.hV h.hR)
  have hAm : ∀ x ∈ K, admixture K V R x ∈ K := fun x _ ↦ K.starProjection_apply_mem _
  have hWm : ∀ x ∈ K, (effective K V R + thirdOrder K V R + connectedFourth K V R) x ∈ K :=
    fun x _ ↦ K.add_mem (K.add_mem (effective_apply_mem V R x) (K.starProjection_apply_mem _))
      (K.neg_mem (K.starProjection_apply_mem _))
  have key := abs_re_inner_normalized_sub_le (S := T - (c : ℂ) • (1 : K →ₗ[ℂ] K))
    (isSymmetric_sub_smul (h.hD.restrict_invariant h.hDK) c) (hW.restrict_invariant hWm)
    (hA.restrict_invariant hAm) (hB.restrict_invariant fun x _ ↦ effective_apply_mem V R x)
    (fun x ↦ Subtype.ext (by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        LinearMap.restrict_apply, LinearMap.add_apply, Submodule.coe_sub, Submodule.coe_add,
        Submodule.coe_smul, h.hT, fourthOrder_apply]
      abel))
    (sq_nonneg w) (g := (2 * δ + 11 / 8 * w ^ 2) * Δ)
    (mul_nonneg (by linarith [h.hδ, sq_nonneg w]) hΔ)
    (β := w ^ 2 * Δ) (by positivity) (ω := (t + w ^ 4) * Δ)
    (mul_nonneg (add_nonneg h.ht (by positivity)) hΔ)
    (fun x ↦ h.norm_sub_smul_le hc x) h.norm_admixture_le h.norm_effective_le
    (fun x ↦ by
      rw [← Submodule.norm_coe]
      simp only [LinearMap.restrict_apply, LinearMap.add_apply, Submodule.coe_sub]
      rw [add_assoc, add_sub_cancel_left]
      exact h.norm_third_add_fourth_le x)
    h.norm_normOn_le (α := 2 * e₃ + w ^ 4)
    (fun x ↦ by
      have := norm_normalization_sub_admixture_le h.hH₀ h.hV h.hR h.hv0 h.hv
        (inv_nonneg.mpr hΔ) h.hr h.hε₃ x.property
      rwa [h.hvr] at this) φ
  set X := excitation V R 2 (φ : E)
  have hX : X ∈ Kᗮ := excitation_mem_orthogonal h.hR 2 _
  have hn : ‖(φ : E) - X‖ ^ 2 = ‖φ‖ ^ 2 + ‖X‖ ^ 2 := by
    rw [sub_eq_add_neg, ManyBody.norm_add_sq_of_mem_of_mem_orthogonal φ.property
      (Kᗮ.neg_mem hX), norm_neg, Submodule.norm_coe]
  have ht := re_inner_trial h.hH₀ h.hK h.hV h.hR h.hD h.hDK h.h1 φ.property
  have hXD : RCLike.re ⟪X, D X⟫_ℂ = RCLike.re ⟪h.normOn φ, D.restrict h.hDK φ⟫_ℂ +
      RCLike.re ⟪X, D X - excitation V R 2 (D φ)⟫_ℂ := by
    rw [Submodule.coe_inner, h.coe_normOn, LinearMap.coe_restrict_apply,
      inner_normalization h.hH₀ h.hV h.hR _ (h.hDK _ φ.property), ← map_add, ← inner_add_right,
      add_sub_cancel]
  have hk1 := abs_le.mp (abs_re_inner_le_of_norm_le (h.norm_excitation_le (φ : E))
    (norm_apply_excitation_sub_excitation_le h.hv0 h.hv (inv_nonneg.mpr hΔ) h.hr h.hDR
      (mul_nonneg h.hk (sq_nonneg Δ)) h.hκ (φ : E)))
  have he5 := abs_le.mp (abs_re_inner_le_of_norm_le (one_mul ‖(φ : E)‖).ge
    (h.hε₅ φ φ.property))
  rw [h.hvr, show k * Δ ^ 2 * Δ⁻¹ = k * Δ by
    rw [sq, ← mul_assoc, mul_inv_cancel_right₀ h.hΔ.ne']] at hk1
  have hG : ∀ x : K, RCLike.re ⟪x, (D.restrict h.hDK - (c : ℂ) • (1 : K →ₗ[ℂ] K)) φ⟫_ℂ =
      RCLike.re ⟪x, D.restrict h.hDK φ⟫_ℂ - c * RCLike.re ⟪x, φ⟫_ℂ :=
    fun x ↦ re_inner_sub_smul_right c x _ φ
  have hφφ : RCLike.re ⟪φ, φ⟫_ℂ = ‖φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hWφ : RCLike.re ⟪φ, (effective K V R + thirdOrder K V R + connectedFourth K V R).restrict
      hWm φ⟫_ℂ = RCLike.re ⟪(φ : E), effective K V R φ + thirdOrder K V R φ +
        connectedFourth K V R φ⟫_ℂ := rfl
  have hDφ : RCLike.re ⟪φ, D.restrict h.hDK φ⟫_ℂ = RCLike.re ⟪(φ : E), D φ⟫_ℂ := rfl
  rw [hG, hG, h.re_inner_normOn, hφφ, hWφ, hDφ] at key
  rw [ht, hn, hXD, formError]
  rw [Submodule.norm_coe] at hk1 he5
  replace key := abs_le.mp key
  rw [abs_le]
  constructor <;> linarith [key.1, key.2, hk1.1, hk1.2, he5.1, he5.2]

/-- The effective Hamiltonian differs from `D` by terms of second order. -/
private theorem norm_apply_sub_le (ψ : K) :
    ‖(T ψ : E) - D ψ‖ ≤ (w ^ 2 + 2 * w ^ 4 + t) * Δ * ‖ψ‖ := by
  have hA := h.norm_admixture_le
  have hB := h.norm_effective_le
  have hwΔ : 0 ≤ w ^ 2 * Δ := mul_nonneg (sq_nonneg w) h.hΔ.le
  have h1 : ‖(2⁻¹ : ℂ) • (admixture K V R (effective K V R ψ) +
      effective K V R (admixture K V R ψ))‖ ≤ w ^ 4 * Δ * ‖ψ‖ := by
    have e1 := (hA ⟨_, effective_apply_mem V R (ψ : E)⟩).trans
      (mul_le_mul_of_nonneg_left (hB ψ) (sq_nonneg w))
    have e2 := (hB ⟨admixture K V R ψ, K.starProjection_apply_mem _⟩).trans
      (mul_le_mul_of_nonneg_left (hA ψ) hwΔ)
    rw [norm_smul, norm_inv, RCLike.norm_ofNat]
    linarith [norm_add_le (admixture K V R (effective K V R ψ))
      (effective K V R (admixture K V R (ψ : E)))]
  have e : (T ψ : E) - D ψ = effective K V R ψ +
      (thirdOrder K V R ψ + connectedFourth K V R ψ) - (2⁻¹ : ℂ) •
        (admixture K V R (effective K V R ψ) + effective K V R (admixture K V R ψ)) := by
    rw [h.hT, fourthOrder_apply]
    abel
  rw [e]
  linarith [norm_sub_le (effective K V R ψ + (thirdOrder K V R ψ + connectedFourth K V R ψ))
    ((2⁻¹ : ℂ) • (admixture K V R (effective K V R ψ) + effective K V R (admixture K V R ψ))),
    norm_add_le (effective K V R (ψ : E)) (thirdOrder K V R ψ + connectedFourth K V R ψ),
    h.norm_third_add_fourth_le ψ, hB ψ]

omit [K.HasOrthogonalProjection] h in
private theorem coe_sub_smul_apply (c : ℝ) (ψ : K) :
    ((T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) ψ : E) = (D ψ - (c : ℂ) • (ψ : E)) + ((T ψ : E) - D ψ) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_sub,
    Submodule.coe_smul]
  abel

private theorem norm_apply_sub_smul_le (hc : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ) (ψ : K) :
    ‖(T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) ψ‖ ≤ range w δ t * Δ * ‖ψ‖ := by
  rw [← Submodule.norm_coe, coe_sub_smul_apply (D := D), range]
  refine (norm_add_le _ _).trans ?_
  have h1 := h.norm_sub_smul_le hc (ψ : E)
  rw [Submodule.norm_coe] at h1
  linarith [h.norm_apply_sub_le ψ]

private theorem isSymmetric_effective_on : T.IsSymmetric := fun x y ↦ by
  have h2 := ((h.hD).add (isSymmetric_fourthOrder h.hH₀ h.hV h.hR)).add
    (isSymmetric_thirdOrder h.hH₀ h.hV h.hR) x y
  rw [Submodule.coe_inner, Submodule.coe_inner, h.hT, h.hT]
  exact h2

private theorem half_norm_normOn_le (φ : K) :
    ‖(2⁻¹ : ℂ) • h.normOn φ‖ ≤ 25 / 32 * w ^ 2 * ‖φ‖ := by
  rw [norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith [h.norm_normOn_le φ]

private theorem norm_le_norm_add (φ : K) : ‖φ‖ ≤ ‖φ + (2⁻¹ : ℂ) • h.normOn φ‖ := by
  have h1 : RCLike.re ⟪φ, (2⁻¹ : ℂ) • h.normOn φ⟫_ℂ = 2⁻¹ * ‖excitation V R 2 (φ : E)‖ ^ 2 := by
    rw [← h.re_inner_normOn, inner_re_symm, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      inner_smul_left, Complex.conj_ofReal]
    exact Complex.re_ofReal_mul _ _
  have h2 := norm_add_sq (𝕜 := ℂ) φ ((2⁻¹ : ℂ) • h.normOn φ)
  rw [h1] at h2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [sq_nonneg ‖excitation V R 2 (φ : E)‖, sq_nonneg (‖(2⁻¹ : ℂ) • h.normOn φ‖)]

/-- The residual of the trial vector in `Kᗮ`, in terms of the effective Hamiltonian. -/
private theorem norm_residual_sub_smul_le (hc : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ) (φ : K) :
    ‖(H₀ + D + V - (c : ℂ) • (1 : E →ₗ[ℂ] E)) (φ - excitation V R 2 φ) - K.starProjection
        ((H₀ + D + V - (c : ℂ) • (1 : E →ₗ[ℂ] E)) (φ - excitation V R 2 φ))‖ ≤
      residualError w δ k t * Δ * ‖φ‖ + 5 / 4 * w *
        ‖(T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) (φ + (2⁻¹ : ℂ) • h.normOn φ)‖ := by
  set ψ := φ + (2⁻¹ : ℂ) • h.normOn φ
  have hw := h.hw
  have h1 := norm_residual_le (D := D - (c : ℂ) • (1 : E →ₗ[ℂ] E)) h.hK h.hR
    (isSymmetric_sub_smul h.hD c) (fun x hx ↦ K.sub_mem (h.hDK x hx) (K.smul_mem _ hx)) h.hΔ h.hgap
    h.hv0 h.hv φ.property
  rw [show H₀ + (D - (c : ℂ) • (1 : E →ₗ[ℂ] E)) + V = H₀ + D + V - (c : ℂ) • (1 : E →ₗ[ℂ] E) by
    abel, mul_div_cancel_right₀ w h.hΔ.ne'] at h1
  -- the block-diagonal term acts on the amplitude as on `φ`
  have h2 := norm_apply_excitation_sub_excitation_le h.hv0 h.hv (inv_nonneg.mpr h.hΔ.le) h.hr h.hDR
    (mul_nonneg h.hk (sq_nonneg Δ)) h.hκ (φ : E)
  rw [h.hvr, show k * Δ ^ 2 * Δ⁻¹ = k * Δ by
    rw [sq, ← mul_assoc, mul_inv_cancel_right₀ h.hΔ.ne']] at h2
  have h3 := h.norm_excitation_le (D φ - (c : ℂ) • (φ : E))
  have h4 : ‖(D - (c : ℂ) • (1 : E →ₗ[ℂ] E)) (excitation V R 2 φ)‖ ≤
      ‖D (excitation V R 2 φ) - excitation V R 2 (D φ)‖ +
        ‖excitation V R 2 (D φ - (c : ℂ) • (φ : E))‖ := by
    refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le _ _)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
    abel
  -- `D - c` at `φ`, from the effective Hamiltonian at `ψ`
  have h5 : ‖D φ - (c : ℂ) • (φ : E)‖ ≤ ‖(T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) ψ‖ + ‖(T ψ : E) - D ψ‖ +
      (2 * δ + 11 / 8 * w ^ 2) * Δ * ‖(2⁻¹ : ℂ) • h.normOn φ‖ := by
    have h6 := h.norm_sub_smul_le hc ((2⁻¹ : ℂ) • h.normOn φ : K)
    have e : D φ - (c : ℂ) • (φ : E) = ((T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) ψ : E) -
        ((T ψ : E) - D ψ) - (D ((2⁻¹ : ℂ) • h.normOn φ : K) -
          (c : ℂ) • (((2⁻¹ : ℂ) • h.normOn φ : K) : E)) := by
      rw [coe_sub_smul_apply, add_sub_cancel_right, Submodule.coe_add, map_add, smul_add]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h6)
  have h7 := h.norm_apply_sub_le ψ
  have h8 := h.half_norm_normOn_le φ
  have h9 : ‖ψ‖ ≤ (1 + 25 / 32 * w ^ 2) * ‖φ‖ := (norm_add_le _ _).trans (by linarith)
  have hq : 0 ≤ (w ^ 2 + 2 * w ^ 4 + t) * Δ :=
    mul_nonneg (add_nonneg (by positivity) h.ht) h.hΔ.le
  have hg : 0 ≤ (2 * δ + 11 / 8 * w ^ 2) * Δ :=
    mul_nonneg (by linarith [h.hδ, sq_nonneg w]) h.hΔ.le
  have h10 := h5.trans (add_le_add (add_le_add_right (h7.trans (mul_le_mul_of_nonneg_left h9 hq)) _)
    (mul_le_mul_of_nonneg_left h8 hg))
  have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 5 / 4 * w)
  rw [Submodule.norm_coe] at h1 h2
  rw [residualError]
  linarith

/-- **Lower bound for the energies**: a vector of energy at most `c` gives a vector of `K` with
energy of the effective Hamiltonian at most `c`, up to the error. -/
private theorem re_inner_lower_le (hc : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ) {x : E}
    (hx : RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ ≤ c * ‖x‖ ^ 2) {φ ψ ψ' : K}
    (hφ : φ = K.orthogonalProjectionOnto x) (hψ : ψ = φ + (2⁻¹ : ℂ) • h.normOn φ)
    (hψ' : ψ' = ψ - ((25 / 2 * w ^ 2 * Δ⁻¹ : ℝ) : ℂ) • (T - (c : ℂ) • (1 : K →ₗ[ℂ] K)) ψ) :
    (x ≠ 0 → ψ' ≠ 0) ∧ RCLike.re ⟪ψ', T ψ'⟫_ℂ ≤
      (c + Δ * totalError w δ k t e₃ e₅) * ‖ψ'‖ ^ 2 := by
  have hw := h.hw
  have hΔ := h.hΔ
  have hc' := abs_le.mp hc
  have hgap : ∀ θ ∈ Kᗮ, Δ / 2 * ‖θ‖ ^ 2 ≤
      RCLike.re ⟪θ, (H₀ + D + V - (c : ℂ) • (1 : E →ₗ[ℂ] E)) θ⟫_ℂ := fun θ hθ ↦ by
    rw [re_inner_sub_smul]
    simp only [LinearMap.add_apply, inner_add_right, map_add]
    have h1 : (w + 2 * δ + 11 / 8 * w ^ 2) * Δ ≤ 1 / 2 * Δ :=
      mul_le_mul_of_nonneg_right (by nlinarith [h.hw1, h.hwδ]) hΔ.le
    have h2 := mul_le_mul_of_nonneg_right hc'.2 (sq_nonneg ‖θ‖)
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖θ‖)
    linarith [h.hgap θ hθ, (abs_le.mp (abs_re_inner_apply_le (h.hv θ))).1,
      (abs_le.mp (abs_re_inner_apply_le (h.hd θ))).1]
  set S := T - (c : ℂ) • (1 : K →ₗ[ℂ] K) with hS
  have hSs : S.IsSymmetric := isSymmetric_sub_smul h.isSymmetric_effective_on c
  have hηM : 25 / 2 * w ^ 2 * Δ⁻¹ * (range w δ t * Δ) = 25 / 2 * w ^ 2 * range w δ t := by
    field_simp
  have hr := range_le h.hw h.hδ h.hwδ h.hk h.hkδ h.htw
  obtain ⟨hq, hn⟩ := re_inner_sub_smul_le hSs (η := 25 / 2 * w ^ 2 * Δ⁻¹) (by positivity)
    (h.norm_apply_sub_smul_le hc) (by rw [hηM]; linarith) ψ
  rw [← hψ', hηM] at hn
  rw [← hψ'] at hq
  have hφψ : ‖φ‖ ≤ ‖ψ‖ := hψ ▸ h.norm_le_norm_add φ
  have hθ : x - φ ∈ Kᗮ := hφ ▸ K.sub_starProjection_mem_orthogonal x
  have hX : excitation V R 2 (φ : E) ∈ Kᗮ := excitation_mem_orthogonal h.hR 2 _
  constructor
  · intro hx0 h0
    have h1 : ‖φ‖ ≤ 0 := by
      rw [h0, norm_zero] at hn
      exact hφψ.trans (nonpos_of_mul_nonpos_right hn (by linarith))
    rw [norm_le_zero_iff.mp h1, ZeroMemClass.coe_zero, sub_zero] at hθ
    have h2 := hgap x hθ
    rw [re_inner_sub_smul] at h2
    have h3 : 0 < Δ / 2 * ‖x‖ ^ 2 := by positivity
    linarith
  -- completing the square around the trial vector
  have h1 := sub_sq_div_le_re_inner_add
    (isSymmetric_sub_smul ((h.hH₀.add h.hD).add h.hV) c) (half_pos hΔ) hgap
    (θ := (x - φ) + excitation V R 2 (φ : E)) (Kᗮ.add_mem hθ hX)
    (h.norm_residual_sub_smul_le hc φ)
  rw [show (φ : E) - excitation V R 2 φ + (x - φ + excitation V R 2 (φ : E)) = x by abel,
    re_inner_sub_smul, re_inner_sub_smul, ← hψ, ← hS] at h1
  have h2 := (abs_le.mp (h.abs_form_sub_le hc φ)).1
  rw [← hψ, ← hS] at h2
  have h3 : (residualError w δ k t * Δ * ‖φ‖ + 5 / 4 * w * ‖S ψ‖) ^ 2 / (Δ / 2) ≤
      Δ * (8 / 3 * residualError w δ k t ^ 2) * ‖φ‖ ^ 2 + 25 / 2 * w ^ 2 * Δ⁻¹ * ‖S ψ‖ ^ 2 := by
    rw [div_le_iff₀ (half_pos hΔ)]
    have e : (Δ * (8 / 3 * residualError w δ k t ^ 2) * ‖φ‖ ^ 2 +
        25 / 2 * w ^ 2 * Δ⁻¹ * ‖S ψ‖ ^ 2) * (Δ / 2) =
        4 / 3 * (residualError w δ k t * Δ * ‖φ‖) ^ 2 + 4 * (5 / 4 * w * ‖S ψ‖) ^ 2 := by
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (residualError w δ k t * Δ * ‖φ‖ - 3 * (5 / 4 * w * ‖S ψ‖))]
  have h4 := mul_le_mul_of_nonneg_left (lower_error_le h.hw h.hδ h.hwδ h.hk h.hkδ h.ht h.htw
    h.he₃ h.he₅) hΔ.le
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖φ‖)
  have hE := h.error_nonneg
  have h6 : ((1 - 25 / 2 * w ^ 2 * range w δ t) * ‖φ‖) ^ 2 ≤ ‖ψ'‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left hφψ (by linarith)).trans hn) 2
  have h7 := mul_le_mul_of_nonneg_left h6 hE
  have h8 : RCLike.re ⟪ψ', S ψ'⟫_ℂ = RCLike.re ⟪ψ', T ψ'⟫_ℂ - c * ‖ψ'‖ ^ 2 :=
    re_inner_sub_smul T c ψ'
  rw [h8] at hq
  linarith

/-- **Upper bound for the energies.** -/
private theorem re_inner_upper_le (hc : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ) {ψ₀ : K}
    (hψ₀ : RCLike.re ⟪ψ₀, T ψ₀⟫_ℂ ≤ c * ‖ψ₀‖ ^ 2) {φ : K}
    (hφ : φ = ψ₀ - (2⁻¹ : ℂ) • h.normOn ψ₀) :
    (ψ₀ ≠ 0 → (φ : E) - excitation V R 2 φ ≠ 0) ∧
    RCLike.re ⟪(φ : E) - excitation V R 2 φ, (H₀ + D + V) (φ - excitation V R 2 φ)⟫_ℂ ≤
      (c + Δ * totalError w δ k t e₃ e₅) * ‖(φ : E) - excitation V R 2 φ‖ ^ 2 := by
  have hw := h.hw
  have hΔ := h.hΔ
  have h1 := (abs_le.mp (h.abs_form_sub_le hc φ)).2
  set u := (2⁻¹ : ℂ) • h.normOn ((2⁻¹ : ℂ) • h.normOn ψ₀) with hu
  have hψ : φ + (2⁻¹ : ℂ) • h.normOn φ = ψ₀ - u := by
    rw [hφ, hu, map_sub, smul_sub]
    abel
  rw [hψ] at h1
  set S := T - (c : ℂ) • (1 : K →ₗ[ℂ] K) with hS
  have hSs : S.IsSymmetric := isSymmetric_sub_smul h.isSymmetric_effective_on c
  have hSb := h.norm_apply_sub_smul_le hc
  have h2 : ‖u‖ ≤ (25 / 32 * w ^ 2) ^ 2 * ‖ψ₀‖ :=
    (h.half_norm_normOn_le _).trans ((mul_le_mul_of_nonneg_left (h.half_norm_normOn_le ψ₀)
      (by positivity)).trans_eq (by ring))
  have hr0 : 0 ≤ range w δ t * Δ := by
    rw [range]
    have := h.hδ; have := h.ht
    positivity
  have h3 := (abs_le.mp (abs_re_inner_le_of_norm_le h2 (hSb ψ₀))).1
  have h4 := (abs_le.mp (abs_re_inner_le_of_norm_le h2 ((hSb u).trans
    ((mul_le_mul_of_nonneg_left h2 hr0).trans_eq (mul_assoc _ _ _).symm)))).2
  have h5 : RCLike.re ⟪ψ₀ - u, S (ψ₀ - u)⟫_ℂ =
      RCLike.re ⟪ψ₀, S ψ₀⟫_ℂ - 2 * RCLike.re ⟪u, S ψ₀⟫_ℂ + RCLike.re ⟪u, S u⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [← hSs ψ₀ u, inner_re_symm (S ψ₀)]
    ring
  have h6 : RCLike.re ⟪ψ₀, S ψ₀⟫_ℂ ≤ 0 := by
    rw [hS, re_inner_sub_smul]
    linarith
  -- the norm of the trial vector
  have h7 : ‖φ‖ ^ 2 ≤ ‖(φ : E) - excitation V R 2 φ‖ ^ 2 := by
    rw [sub_eq_add_neg, ManyBody.norm_add_sq_of_mem_of_mem_orthogonal φ.property
      (Kᗮ.neg_mem (excitation_mem_orthogonal h.hR 2 _)), Submodule.norm_coe]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith [h.hw1]
  have h8 : 951 / 1000 * ‖ψ₀‖ ≤ ‖φ‖ := by
    have h9 := norm_sub_norm_le ψ₀ ((2⁻¹ : ℂ) • h.normOn ψ₀)
    rw [← hφ] at h9
    have h10 := h.half_norm_normOn_le ψ₀
    have h11 := mul_le_mul_of_nonneg_right hw2 (norm_nonneg ψ₀)
    linarith [norm_nonneg ψ₀]
  have h9 : ‖ψ₀‖ ^ 2 ≤ 10 / 9 * ‖φ‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h8 2
    rw [mul_pow] at this
    linarith [sq_nonneg ‖ψ₀‖]
  constructor
  · intro h0 hz
    rw [hz, norm_zero, zero_pow two_ne_zero] at h7
    have : 0 < ‖ψ₀‖ ^ 2 := by positivity
    linarith
  have h10 := mul_le_mul_of_nonneg_left (upper_error_le h.hw h.hδ h.hwδ h.hk h.hkδ h.ht
    h.he₃ h.he₅) hΔ.le
  have h11 := mul_le_mul_of_nonneg_right h10 (sq_nonneg ‖φ‖)
  have hE := h.error_nonneg
  have h12 := mul_le_mul_of_nonneg_left h7 hE
  have h13 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ range w δ t * Δ *
    ((25 / 16 * w ^ 2) ^ 2 / 2 + (25 / 16 * w ^ 2) ^ 4 / 16))
  linarith

private theorem norm_effective_on_le (ψ : K) : ‖T ψ‖ ≤ (δ + 11 / 8 * w ^ 2) * Δ * ‖ψ‖ := by
  have h1 := h.norm_apply_sub_le ψ
  have h2 := h.hd (ψ : E)
  rw [Submodule.norm_coe] at h2
  have h3 : ‖T ψ‖ ≤ ‖(T ψ : E) - D ψ‖ + ‖D (ψ : E)‖ := by
    rw [← Submodule.norm_coe]
    exact norm_le_norm_sub_add _ _
  have h4 : w ^ 2 + 2 * w ^ 4 + t ≤ 11 / 8 * w ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left h.hw1 (sq_nonneg w)
    have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.hw h.hw1 2) (sq_nonneg w)
    linarith [h.htw]
  have h7 := mul_le_mul_of_nonneg_right h4 (mul_nonneg h.hΔ.le (norm_nonneg ψ))
  linarith

/-- The energies of `H₀ + D + V` are at least `-‖D‖ - 11/8 v² / Δ`. -/
private theorem neg_mul_sq_le_re_inner (x : E) :
    -((δ + 11 / 8 * w ^ 2) * Δ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ := by
  have hw := h.hw
  have hΔ := h.hΔ
  set b := (δ + 11 / 8 * w ^ 2) * Δ with hb
  set φ := K.starProjection x
  have hφ : φ ∈ K := K.starProjection_apply_mem x
  have hg : 0 < (1 - w + 11 / 8 * w ^ 2) * Δ :=
    mul_pos (by linarith [h.hw1, sq_nonneg w]) hΔ
  have hgap : ∀ θ ∈ Kᗮ, (1 - w + 11 / 8 * w ^ 2) * Δ * ‖θ‖ ^ 2 ≤
      RCLike.re ⟪θ, (H₀ + D + V - ((-b : ℝ) : ℂ) • (1 : E →ₗ[ℂ] E)) θ⟫_ℂ := fun θ hθ ↦ by
    rw [re_inner_sub_smul, hb]
    simp only [LinearMap.add_apply, inner_add_right, map_add]
    linarith [h.hgap θ hθ, (abs_le.mp (abs_re_inner_apply_le (h.hv θ))).1,
      (abs_le.mp (abs_re_inner_apply_le (h.hd θ))).1]
  have h1 := sub_sq_div_le_re_inner_add (x := φ) (ρ := w * Δ * ‖φ‖)
    (isSymmetric_sub_smul ((h.hH₀.add h.hD).add h.hV) (-b)) hg hgap
    (K.sub_starProjection_mem_orthogonal x) (by
      have e : (H₀ + D + V - ((-b : ℝ) : ℂ) • (1 : E →ₗ[ℂ] E)) φ =
          (D φ - ((-b : ℝ) : ℂ) • φ) + V φ := by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, h.hK φ hφ]
        abel
      rw [e, map_add, h.h1 φ hφ, add_zero, K.starProjection_eq_self_iff.mpr
        (K.sub_mem (h.hDK φ hφ) (K.smul_mem _ hφ)), add_sub_cancel_left]
      exact h.hv φ)
  rw [add_sub_cancel, re_inner_sub_smul, re_inner_sub_smul] at h1
  have h2 : (w * Δ * ‖φ‖) ^ 2 / ((1 - w + 11 / 8 * w ^ 2) * Δ) ≤
      11 / 8 * w ^ 2 * Δ * ‖φ‖ ^ 2 := by
    rw [div_le_iff₀ hg]
    have h3 : 1 ≤ 11 / 8 * (1 - w + 11 / 8 * w ^ 2) := by linarith [h.hw1, sq_nonneg w]
    calc (w * Δ * ‖φ‖) ^ 2 = w ^ 2 * Δ ^ 2 * ‖φ‖ ^ 2 * 1 := by ring
      _ ≤ w ^ 2 * Δ ^ 2 * ‖φ‖ ^ 2 * (11 / 8 * (1 - w + 11 / 8 * w ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h3 : RCLike.re ⟪φ, V φ⟫_ℂ = 0 := by
    nth_rewrite 1 [← K.starProjection_eq_self_iff.mpr hφ]
    rw [K.inner_starProjection_left_eq_right, h.h1 φ hφ, inner_zero_right, map_zero]
  have h4 := (abs_le.mp (abs_re_inner_apply_le (h.hd φ))).1
  simp only [LinearMap.add_apply, inner_add_right, map_add, h.hK φ hφ, inner_zero_right,
    map_zero, h3] at h1 ⊢
  rw [hb] at h1 ⊢
  linarith

variable {n : ℕ} (hn : ∃ W : Submodule ℂ K, n < Module.finrank ℂ W)
include hn

private theorem level_le_add : level (H₀ + D + V) n ≤ level T n + Δ * totalError w δ k t e₃ e₅ := by
  refine le_of_eventually_nhdsGT (f := fun c ↦ c + Δ * totalError w δ k t e₃ e₅) (by fun_prop) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hT : ∀ ψ : K, -((δ + 11 / 8 * w ^ 2) * Δ) * ‖ψ‖ ^ 2 ≤ RCLike.re ⟪ψ, T ψ⟫_ℂ := fun ψ ↦ by
    linarith [(abs_le.mp (abs_re_inner_apply_le (h.norm_effective_on_le ψ))).1]
  have hc1 : -((δ + 11 / 8 * w ^ 2) * Δ) < c := (le_level_of_forall hn hT).trans_lt hc
  refine level_le_of_map h.neg_mul_sq_le_re_inner hn hc
    (((LinearMap.id : E →ₗ[ℂ] E) - excitation V R 2) ∘ₗ K.subtype ∘ₗ
      (LinearMap.id - (2⁻¹ : ℂ) • h.normOn)) fun ψ hψ0 hψ ↦ ?_
  -- the bound of the form of `T` may be taken in the window
  have hc2 : |min c ((δ + 11 / 8 * w ^ 2) * Δ)| ≤ (δ + 11 / 8 * w ^ 2) * Δ := by
    have := h.hδ
    have h0 : 0 ≤ (δ + 11 / 8 * w ^ 2) * Δ := mul_nonneg (by positivity) h.hΔ.le
    exact abs_le.mpr ⟨le_min hc1.le (by linarith), min_le_right _ _⟩
  have h1 : RCLike.re ⟪ψ, T ψ⟫_ℂ ≤ min c ((δ + 11 / 8 * w ^ 2) * Δ) * ‖ψ‖ ^ 2 := by
    rcases min_choice c ((δ + 11 / 8 * w ^ 2) * Δ) with h2 | h2 <;> rw [h2]
    · exact hψ
    · exact (abs_le.mp (abs_re_inner_apply_le (h.norm_effective_on_le ψ))).2
  obtain ⟨h3, h4⟩ := h.re_inner_upper_le hc2 h1 rfl
  exact ⟨h3 hψ0, h4.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (min_le_left _ _) _) (sq_nonneg _))⟩

private theorem level_effective_le_add :
    level T n ≤ level (H₀ + D + V) n + Δ * totalError w δ k t e₃ e₅ := by
  have hw := h.hw
  have hT : ∀ ψ : K, -((δ + 11 / 8 * w ^ 2) * Δ) * ‖ψ‖ ^ 2 ≤ RCLike.re ⟪ψ, T ψ⟫_ℂ := fun ψ ↦ by
    linarith [(abs_le.mp (abs_re_inner_apply_le (h.norm_effective_on_le ψ))).1]
  have hE := h.error_nonneg
  have hn' := exists_lt_finrank_of_submodule hn
  rcases le_or_gt ((δ + 11 / 8 * w ^ 2) * Δ) (level (H₀ + D + V) n) with h1 | h1
  · obtain ⟨W, hW⟩ := hn
    have h2 := level_le hT hW fun ψ _ ↦
      (abs_le.mp (abs_re_inner_apply_le (h.norm_effective_on_le ψ))).2
    linarith
  refine le_of_eventually_nhdsGT (f := fun c ↦ c + Δ * totalError w δ k t e₃ e₅) (by fun_prop) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)]
    with c hc hc'
  have hc2 : |c| ≤ (δ + 11 / 8 * w ^ 2) * Δ :=
    abs_le.mpr ⟨((le_level_of_forall hn' h.neg_mul_sq_le_re_inner).trans_lt hc).le, le_of_lt hc'⟩
  refine level_le_of_map hT hn' hc
    ((LinearMap.id - ((25 / 2 * w ^ 2 * Δ⁻¹ : ℝ) : ℂ) • (T - (c : ℂ) • (1 : K →ₗ[ℂ] K))) ∘ₗ
      (LinearMap.id + (2⁻¹ : ℂ) • h.normOn) ∘ₗ (K.orthogonalProjectionOnto : E →ₗ[ℂ] K))
    fun x hx0 hx ↦ ?_
  obtain ⟨h3, h4⟩ := h.re_inner_lower_le hc2 hx rfl rfl rfl
  exact ⟨h3 hx0, h4⟩

end Setting

/-- **The low spectrum of `H₀ + D + V` to fourth order, with multiplicity.** Let `H₀` vanish on
`K` and be at least `Δ > 0` on `Kᗮ`, with reduced resolvent `R`; let `D` commute with `H₀`,
`‖D‖ ≤ d`; let `V` have norm at most `v` with `4 (v + d) ≤ Δ` and `P V P = 0`. The levels of
`H₀ + D + V` below the dimension of `K` are those of the effective Hamiltonian
`T = D + H₄ + P V R V R V P` on `K`, with `H₄ = B + C - ½ (A B + B A)`, up to

`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 κ v / Δ² + 16 τ v² / Δ² + 4 ε₃ v² / Δ + 2 ε₅`,

where `κ` bounds the commutator of `D` and `V`, `τ` the third-order term, `ε₃` the overlap
`P V R² V R V P` of the first two orders of the low-energy vectors, and `ε₅` the fifth-order term
`P V R V R V R V R V P`. The last three vanish when `V` has odd parity. No dimension is assumed
finite. -/
theorem abs_level_sub_level_fourthOrder_add_le {v d κ τ ε₃ ε₅ : ℝ} (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) (hD : D.IsSymmetric)
    (hDH : ∀ x, D (H₀ x) = H₀ (D x)) (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
    (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hvd : 4 * (v + d) ≤ Δ)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x, ‖D (V x) - V (D x)‖ ≤ κ * ‖x‖) (hτ0 : 0 ≤ τ)
    (hτ : ∀ x ∈ K, ‖thirdOrder K V R x‖ ≤ τ * ‖x‖) (hε₃0 : 0 ≤ ε₃)
    (hε₃ : ∀ x ∈ K, ‖K.starProjection (V (R (R (V (R (V x))))))‖ ≤ ε₃ * ‖x‖) (hε₅0 : 0 ≤ ε₅)
    (hε₅ : ∀ x ∈ K, ‖K.starProjection (V (R (V (R (V (R (V (R (V x)))))))))‖ ≤ ε₅ * ‖x‖)
    (hT : ∀ φ : K, (T φ : E) = D φ + fourthOrder K V R φ + thirdOrder K V R φ) {n : ℕ}
    (hn : ∃ W : Submodule ℂ K, n < Module.finrank ℂ W) :
    |level (H₀ + D + V) n - level T n| ≤ 32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 +
      4 * κ * v / Δ ^ 2 + 16 * τ * v ^ 2 / Δ ^ 2 + 4 * ε₃ * v ^ 2 / Δ + 2 * ε₅ := by
  have hDK : ∀ x ∈ K, D x ∈ K := fun x hx ↦
    apply_mem_of_commute hK hΔ hgap hDH hx
  have e : ∀ a : ℝ, a / Δ * Δ = a := fun a ↦ div_mul_cancel₀ a hΔ.ne'
  have e2 : ∀ a : ℝ, a / Δ ^ 2 * Δ ^ 2 = a := fun a ↦ div_mul_cancel₀ a (by positivity)
  have hr := norm_resolvent_apply_le hΔ hgap hR
  have h : Setting K H₀ D V R T Δ (v / Δ) (d / Δ) (min (κ / Δ ^ 2) (2 * (d / Δ) * (v / Δ)))
      (min (τ / Δ) ((v / Δ) ^ 3)) ε₃ (ε₅ / Δ) := by
    refine ⟨hH₀, hK, hΔ, hgap, hR, hD, hDK, resolvent_apply_of_commute hΔ hgap hR hD hDK hDH, hV,
      h1, hT, by positivity, by positivity, ?_, by positivity, min_le_right _ _, by positivity,
      min_le_right _ _, hε₃0, by positivity, by simpa only [e], by simpa only [e], fun x ↦ ?_,
      fun x hx ↦ ?_, hε₃, by simpa only [e]⟩
    · rw [← add_div, div_le_iff₀ hΔ]
      linarith
    · rcases min_choice (κ / Δ ^ 2) (2 * (d / Δ) * (v / Δ)) with h2 | h2 <;> rw [h2]
      · rw [e2]
        exact hκ x
      · rw [show 2 * (d / Δ) * (v / Δ) * Δ ^ 2 = 2 * d * v by field_simp]
        have h3 := (hd (V x)).trans (mul_le_mul_of_nonneg_left (hv x) hd0)
        have h4 := (hv (D x)).trans (mul_le_mul_of_nonneg_left (hd x) hv0)
        linarith [norm_sub_le (D (V x)) (V (D x))]
    · rcases min_choice (τ / Δ) ((v / Δ) ^ 3) with h2 | h2 <;> rw [h2]
      · rw [e]
        exact hτ x hx
      · rw [show (v / Δ) ^ 3 * Δ = v ^ 3 / Δ ^ 2 by field_simp]
        exact (norm_odd_terms_le hv0 hv hΔ hr).1 x hx
  have hk1 := min_le_left (κ / Δ ^ 2) (2 * (d / Δ) * (v / Δ))
  have ht1 := min_le_left (τ / Δ) ((v / Δ) ^ 3)
  have hle : Δ * totalError (v / Δ) (d / Δ) (min (κ / Δ ^ 2) (2 * (d / Δ) * (v / Δ)))
      (min (τ / Δ) ((v / Δ) ^ 3)) ε₃ (ε₅ / Δ) ≤
      32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 + 4 * κ * v / Δ ^ 2 + 16 * τ * v ^ 2 / Δ ^ 2 +
        4 * ε₃ * v ^ 2 / Δ + 2 * ε₅ := by
    rw [totalError]
    calc _ ≤ Δ * (32 * (v / Δ) ^ 6 + 16 * (d / Δ * (v / Δ) ^ 4) + 4 * (v / Δ * (κ / Δ ^ 2)) +
          16 * ((v / Δ) ^ 2 * (τ / Δ)) + 4 * ((v / Δ) ^ 2 * ε₃) + 2 * (ε₅ / Δ)) := by gcongr
      _ = _ := by field_simp
  rw [abs_le]
  constructor <;> linarith [h.level_le_add hn, h.level_effective_le_add hn]

/-- **The low spectrum of `H₀ + V` to fourth order, for a perturbation of any parity**: with
`4 v ≤ Δ` and `P V P = 0`, the levels of `H₀ + V` below the dimension of `K` are within
`30 v⁵ / Δ⁴` of those of `H₄ + P V R V R V P` on `K`. -/
theorem abs_level_sub_level_fourthOrder_add_thirdOrder_le {v : ℝ} (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ) (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (hT : ∀ φ : K, (T φ : E) = fourthOrder K V R φ + thirdOrder K V R φ) {n : ℕ}
    (hn : ∃ W : Submodule ℂ K, n < Module.finrank ℂ W) :
    |level (H₀ + V) n - level T n| ≤ 30 * v ^ 5 / Δ ^ 4 := by
  obtain ⟨h3, h3R, h5⟩ := norm_odd_terms_le (K := K) hv0 hv hΔ (norm_resolvent_apply_le hΔ hgap hR)
  have h := abs_level_sub_level_fourthOrder_add_le (D := 0) (d := 0) (κ := 0) hH₀ hK hΔ hgap hR
    LinearMap.IsSymmetric.zero (by simp) le_rfl (by simp) hV hv0 hv (by simpa using hv4) h1 le_rfl
    (by simp) (by positivity) h3 (by positivity) h3R (by positivity) h5
    (fun φ ↦ by rw [hT, LinearMap.zero_apply, zero_add]) hn
  rw [add_zero] at h
  refine h.trans ?_
  have h6 : 32 * v ^ 6 / Δ ^ 5 ≤ 8 * v ^ 5 / Δ ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 32 * v ^ 6 * Δ ^ 4 = 8 * v ^ 5 * Δ ^ 4 * (4 * v) := by ring
      _ ≤ 8 * v ^ 5 * Δ ^ 4 * Δ := mul_le_mul_of_nonneg_left hv4 (by positivity)
      _ = _ := by ring
  have e1 : 16 * (v ^ 3 / Δ ^ 2) * v ^ 2 / Δ ^ 2 = 16 * v ^ 5 / Δ ^ 4 := by field_simp
  have e2 : 4 * (v ^ 3 / Δ ^ 3) * v ^ 2 / Δ = 4 * v ^ 5 / Δ ^ 4 := by field_simp
  rw [e1, e2]
  simp only [mul_zero, zero_mul, zero_div, add_zero]
  linarith [show 30 * v ^ 5 / Δ ^ 4 = 8 * v ^ 5 / Δ ^ 4 + 16 * v ^ 5 / Δ ^ 4 + 4 * v ^ 5 / Δ ^ 4 +
    2 * (v ^ 5 / Δ ^ 4) by ring]

end Comparison

end Feshbach

end LGT
