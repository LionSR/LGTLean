/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.SecondOrder
import LGTLean.Net.Feshbach.SelfEnergy

/-!
# The fourth-order effective Hamiltonian and the trial vector

Let `H₀` vanish on `K` and be at least `Δ > 0` on `Kᗮ`, with reduced resolvent `R`, and let `V` be
a perturbation. This file defines the terms of the effective Hamiltonian on `K` to fourth order,

`B = -P V R V P`, `P V R V R V P`, `C = -P V R V R V R V P`, `A = P V R² V P`,
`H_eff = B + C - ½ (A B + B A)`,

and proves the estimates on which `LGTLean.Net.Feshbach.FourthOrder` rests. For `φ ∈ K` the trial
vector is `φ - X φ`, with the amplitude `X = R V - R V R V` in `Kᗮ`; its norm is
`‖φ‖² + ⟨φ, N φ⟩` with `N = X* X`, close to `A`, and its energy is computed exactly in
`LGT.Feshbach.re_inner_trial`. The products of `A` and `B` in `H_eff` come from the normalization.

This file states no gauge theory, and belongs in QICLean. For the sources see
`LGTLean.Net.Feshbach.FourthOrder`.
-/

namespace LGT

namespace Feshbach

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

section Definitions

variable [K.HasOrthogonalProjection]

/-- **The norm of the first-order amplitude** `A = P V R² V P`: for `φ ∈ K`,
`⟨φ, A φ⟩ = ‖R V φ‖²`. It enters the fourth order through the normalization of the low-energy
eigenvectors. -/
noncomputable def admixture (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  (K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ R ∘ₗ V ∘ₗ (K.starProjection : E →ₗ[ℂ] E)

theorem admixture_apply (V R : E →ₗ[ℂ] E) (x : E) :
    admixture K V R x = K.starProjection (V (R (R (V (K.starProjection x))))) :=
  rfl

/-- **The third-order term** `P V R V R V P`, present when `P V P = 0`. -/
noncomputable def thirdOrder (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  (K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ (K.starProjection : E →ₗ[ℂ] E)

theorem thirdOrder_apply (V R : E →ₗ[ℂ] E) (x : E) :
    thirdOrder K V R x = K.starProjection (V (R (V (R (V (K.starProjection x)))))) :=
  rfl

/-- **The connected fourth-order term** `C = -P V R V R V R V P`: four virtual transitions
returning to `K` only at the end. -/
noncomputable def connectedFourth (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  -((K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ
    (K.starProjection : E →ₗ[ℂ] E))

theorem connectedFourth_apply (V R : E →ₗ[ℂ] E) (x : E) :
    connectedFourth K V R x =
      -K.starProjection (V (R (V (R (V (R (V (K.starProjection x)))))))) :=
  rfl

/-- **The fourth-order effective Hamiltonian** `H_eff = B + C - ½ (A B + B A)`, with
`B = -P V R V P`, `C = -P V R V R V R V P` and `A = P V R² V P`: the terms of even order at most
four, for `P V P = 0`. Source: arXiv:1105.0675, `Heff4simple`, line 1061, for a single eigenvalue
of `H₀` on `K`. -/
noncomputable def fourthOrder (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  effective K V R + connectedFourth K V R -
    (2⁻¹ : ℂ) • (admixture K V R ∘ₗ effective K V R + effective K V R ∘ₗ admixture K V R)

theorem fourthOrder_apply (V R : E →ₗ[ℂ] E) (x : E) :
    fourthOrder K V R x = effective K V R x + connectedFourth K V R x -
      (2⁻¹ : ℂ) • (admixture K V R (effective K V R x) + effective K V R (admixture K V R x)) :=
  rfl

theorem fourthOrder_apply_mem (V R : E →ₗ[ℂ] E) (x : E) : fourthOrder K V R x ∈ K := by
  rw [fourthOrder_apply]
  exact K.sub_mem (K.add_mem (effective_apply_mem V R x)
    (K.neg_mem (K.starProjection_apply_mem _))) (K.smul_mem _ (K.add_mem
      (K.starProjection_apply_mem _) (effective_apply_mem V R _)))

/-- `H_eff` restricted to `K`. -/
noncomputable def fourthOrderOn (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : K →ₗ[ℂ] K :=
  (fourthOrder K V R).restrict fun x _ ↦ fourthOrder_apply_mem V R x

variable {H₀ V R : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
  (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
include hH₀ hV hR

theorem isSymmetric_admixture : (admixture K V R).IsSymmetric := fun x y ↦ by
  have hRs := isSymmetric_resolvent hH₀ hR
  simp only [admixture_apply]
  rw [K.inner_starProjection_left_eq_right, hV, hRs, hRs, hV, K.inner_starProjection_left_eq_right]

theorem isSymmetric_connectedFourth : (connectedFourth K V R).IsSymmetric := fun x y ↦ by
  have hRs := isSymmetric_resolvent hH₀ hR
  simp only [connectedFourth_apply, inner_neg_left, inner_neg_right]
  rw [K.inner_starProjection_left_eq_right, hV, hRs, hV, hRs, hV, hRs, hV,
    K.inner_starProjection_left_eq_right]

theorem isSymmetric_thirdOrder : (thirdOrder K V R).IsSymmetric := fun x y ↦ by
  have hRs := isSymmetric_resolvent hH₀ hR
  simp only [thirdOrder_apply]
  rw [K.inner_starProjection_left_eq_right, hV, hRs, hV, hRs, hV,
    K.inner_starProjection_left_eq_right]

/-- `B = -P V R V P` is symmetric for the reduced resolvent `R`, also if `P V P ≠ 0`. -/
theorem isSymmetric_effective_resolvent : (effective K V R).IsSymmetric := fun x y ↦ by
  have hRs := isSymmetric_resolvent hH₀ hR
  simp only [effective_apply, inner_neg_left, inner_neg_right]
  rw [K.inner_starProjection_left_eq_right, hV, hRs, hV, K.inner_starProjection_left_eq_right]

/-- **`H_eff` is symmetric.** -/
theorem isSymmetric_fourthOrder : (fourthOrder K V R).IsSymmetric := by
  have hA := isSymmetric_admixture hH₀ hV hR
  have hB := isSymmetric_effective_resolvent hH₀ hV hR
  have hAB : (admixture K V R ∘ₗ effective K V R +
      effective K V R ∘ₗ admixture K V R).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    rw [hA, hB, hB, hA, add_comm]
  exact (hB.add (isSymmetric_connectedFourth hH₀ hV hR)).sub (hAB.smul (by simp [map_ofNat]))

theorem isSymmetric_fourthOrderOn : (fourthOrderOn K V R).IsSymmetric :=
  (isSymmetric_fourthOrder hH₀ hV hR).restrict_invariant _

end Definitions

/-! ### Two estimates on one space -/

section Algebra

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `|Re ⟨x, y⟩| ≤ a b s²` when `‖x‖ ≤ a s` and `‖y‖ ≤ b s`. -/
theorem abs_re_inner_le_of_norm_le {x y : F} {a b s : ℝ} (hx : ‖x‖ ≤ a * s) (hy : ‖y‖ ≤ b * s) :
    |RCLike.re ⟪x, y⟫_ℂ| ≤ a * b * s ^ 2 :=
  (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans_eq (by ring)))

/-- **The change of normalization.** Let `S = G + W - ½ (A B + B A)`, all symmetric, with `B` and
`W - B` of size `β` and `ω`, `N` of size `n` and close to `A`, up to `α`, and `‖A‖ ≤ a`. For
`ψ = φ + ½ N φ` the form of `S` at `ψ` is that of `G + W + ½ (N G + G N)` at `φ`, up to terms with
two factors of `N` or `A`. -/
theorem abs_re_inner_normalized_sub_le {G W A B N S : F →ₗ[ℂ] F} (hG : G.IsSymmetric)
    (hW : W.IsSymmetric) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hS : ∀ x, S x = G x + W x - (2⁻¹ : ℂ) • (A (B x) + B (A x))) {a g β ω n α : ℝ} (ha0 : 0 ≤ a)
    (hg0 : 0 ≤ g) (hβ0 : 0 ≤ β) (hω0 : 0 ≤ ω)
    (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hAb : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hBb : ∀ x, ‖B x‖ ≤ β * ‖x‖)
    (hWb : ∀ x, ‖W x - B x‖ ≤ ω * ‖x‖) (hNb : ∀ x, ‖N x‖ ≤ n * ‖x‖)
    (hNA : ∀ x, ‖N x - A x‖ ≤ α * ‖x‖) (φ : F) :
    |RCLike.re ⟪φ + (2⁻¹ : ℂ) • N φ, S (φ + (2⁻¹ : ℂ) • N φ)⟫_ℂ -
        (RCLike.re ⟪φ, G φ⟫_ℂ + RCLike.re ⟪φ, W φ⟫_ℂ + RCLike.re ⟪N φ, G φ⟫_ℂ)| ≤
      (g * n ^ 2 / 4 + α * β + n * ω + n ^ 2 * (β + ω) / 4 + a * n * β + a * n ^ 2 * β / 4) *
        ‖φ‖ ^ 2 := by
  set u := N φ
  have hu : ‖u‖ ≤ n * ‖φ‖ := hNb φ
  have comp : ∀ {f : F →ₗ[ℂ] F} {c : ℝ}, 0 ≤ c → (∀ x, ‖f x‖ ≤ c * ‖x‖) →
      ‖f u‖ ≤ c * n * ‖φ‖ := fun hc hf ↦
    (hf u).trans ((mul_le_mul_of_nonneg_left hu hc).trans_eq (by ring))
  have hWu : ‖W u‖ ≤ (β + ω) * n * ‖φ‖ := by
    refine comp (add_nonneg hβ0 hω0) fun x ↦ ?_
    calc ‖W x‖ = ‖B x + (W x - B x)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hBb x, hWb x])
  have sym : ∀ {f : F →ₗ[ℂ] F}, f.IsSymmetric → ∀ x y,
      RCLike.re ⟪x, f y⟫_ℂ = RCLike.re ⟪y, f x⟫_ℂ := fun hf x y ↦ by rw [← hf, inner_re_symm]
  have half : ∀ x y : F, RCLike.re ⟪(2⁻¹ : ℂ) • x, y⟫_ℂ = 2⁻¹ * RCLike.re ⟪x, y⟫_ℂ := fun x y ↦ by
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, inner_smul_left, Complex.conj_ofReal]
    exact Complex.re_ofReal_mul _ _
  have half' : ∀ x y : F, RCLike.re ⟪x, (2⁻¹ : ℂ) • y⟫_ℂ = 2⁻¹ * RCLike.re ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [inner_re_symm, half, inner_re_symm]
  have hAB : ∀ x, RCLike.re ⟪x, A (B x) + B (A x)⟫_ℂ = 2 * RCLike.re ⟪A x, B x⟫_ℂ := fun x ↦ by
    rw [inner_add_right, map_add, ← hA x, ← hB x, inner_re_symm (B x)]
    ring
  have e : RCLike.re ⟪φ + (2⁻¹ : ℂ) • u, S (φ + (2⁻¹ : ℂ) • u)⟫_ℂ -
      (RCLike.re ⟪φ, G φ⟫_ℂ + RCLike.re ⟪φ, W φ⟫_ℂ + RCLike.re ⟪u, G φ⟫_ℂ) =
      RCLike.re ⟪u, G u⟫_ℂ / 4 + RCLike.re ⟪u - A φ, B φ⟫_ℂ + RCLike.re ⟪u, W φ - B φ⟫_ℂ +
        RCLike.re ⟪u, W u⟫_ℂ / 4 - RCLike.re ⟪A u, B φ⟫_ℂ / 2 - RCLike.re ⟪A φ, B u⟫_ℂ / 2 -
        RCLike.re ⟪A u, B u⟫_ℂ / 4 := by
    rw [hS, inner_sub_right, inner_add_right, map_sub, map_add, half', hAB]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, map_sub, half, half']
    rw [sym hG φ u, sym hW φ u]
    ring
  rw [e]
  have b1 := abs_le.mp (abs_re_inner_le_of_norm_le hu (comp hg0 hGb))
  have b2 := abs_le.mp (abs_re_inner_le_of_norm_le (hNA φ) (hBb φ))
  have b3 := abs_le.mp (abs_re_inner_le_of_norm_le hu (hWb φ))
  have b4 := abs_le.mp (abs_re_inner_le_of_norm_le hu hWu)
  have b5 := abs_le.mp (abs_re_inner_le_of_norm_le (comp ha0 hAb) (hBb φ))
  have b6 := abs_le.mp (abs_re_inner_le_of_norm_le (hAb φ) (comp hβ0 hBb))
  have b7 := abs_le.mp (abs_re_inner_le_of_norm_le (comp ha0 hAb) (comp hβ0 hBb))
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1,
    b6.2, b7.1, b7.2]

/-- **A quadratic form perturbed by `-η ‖S x‖²`** is, along the map `x ↦ x - η S x`, at least the
form of `S`: for `η ‖S‖ ≤ 1`. -/
theorem re_inner_sub_smul_le {S : F →ₗ[ℂ] F} (hS : S.IsSymmetric) {M η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ x, ‖S x‖ ≤ M * ‖x‖) (hηM : η * M ≤ 1) (x : F) :
    RCLike.re ⟪x - (η : ℂ) • S x, S (x - (η : ℂ) • S x)⟫_ℂ ≤
        RCLike.re ⟪x, S x⟫_ℂ - η * ‖S x‖ ^ 2 ∧
      (1 - η * M) * ‖x‖ ≤ ‖x - (η : ℂ) • S x‖ := by
  constructor
  · have h1 := (abs_le.mp (abs_re_inner_apply_le (hM (S x)))).2
    have h2 : RCLike.re ⟪x, S (S x)⟫_ℂ = ‖S x‖ ^ 2 := by
      rw [← hS, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h3 : RCLike.re ⟪S x, S x⟫_ℂ = ‖S x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h4 : RCLike.re ⟪x - (η : ℂ) • S x, S (x - (η : ℂ) • S x)⟫_ℂ =
        RCLike.re ⟪x, S x⟫_ℂ - 2 * η * ‖S x‖ ^ 2 + η ^ 2 * RCLike.re ⟪S x, S (S x)⟫_ℂ := by
      have hre : ∀ z : ℂ, RCLike.re ((η : ℂ) * z) = η * RCLike.re z := Complex.re_ofReal_mul η
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hre, h2, h3]
      ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
    have h6 := mul_le_mul_of_nonneg_right hηM (mul_nonneg hη (sq_nonneg ‖S x‖))
    linarith
  · have h1 := norm_sub_norm_le x ((η : ℂ) • S x)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη] at h1
    linarith [mul_le_mul_of_nonneg_left (hM x) hη]

end Algebra

/-! ### The trial vector of fourth order -/

section Trial

variable [K.HasOrthogonalProjection] {H₀ D V R : E →ₗ[ℂ] E} {Δ v w : ℝ}

/-- **The norm of the amplitude to second order**, `N = X* X` with `X = R V - R V R V`. -/
noncomputable def normalization (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (K.starProjection : E →ₗ[ℂ] E) ∘ₗ (V ∘ₗ R - V ∘ₗ R ∘ₗ V ∘ₗ R) ∘ₗ excitation V R 2

omit [K.HasOrthogonalProjection] in
theorem excitation_two_apply (x : E) :
    excitation V R 2 x = R (V x) - R (V (R (V x))) := by
  rw [excitation_succ_apply, excitation_succ_apply, excitation_zero, LinearMap.zero_apply,
    map_zero, sub_zero, map_sub]

omit [K.HasOrthogonalProjection] in
theorem excitation_four_apply (x : E) :
    excitation V R 4 x = R (V x) - R (V (R (V x))) + R (V (R (V (R (V x))))) -
      R (V (R (V (R (V (R (V x))))))) := by
  rw [excitation_succ_apply, excitation_succ_apply, excitation_two_apply]
  simp only [map_sub]
  abel

variable (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) (hV : V.IsSymmetric)
  (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)

include hH₀ hV hR in
theorem inner_normalization (x : E) {y : E} (hy : y ∈ K) :
    ⟪normalization K V R x, y⟫_ℂ = ⟪excitation V R 2 x, excitation V R 2 y⟫_ℂ := by
  have hRs := isSymmetric_resolvent hH₀ hR
  change ⟪K.starProjection (V (R (excitation V R 2 x)) - V (R (V (R (excitation V R 2 x))))), y⟫_ℂ
    = _
  rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr hy,
    excitation_two_apply y, inner_sub_left, inner_sub_right, hV, hRs, hV, hRs, hV, hRs]

include hH₀ hK hV hR in
/-- The energy of the trial vector `φ - X φ`: orders two to five, and the block-diagonal term. -/
theorem re_inner_trial (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) {φ : E} (hφ : φ ∈ K) :
    RCLike.re ⟪φ - excitation V R 2 φ, (H₀ + D + V) (φ - excitation V R 2 φ)⟫_ℂ =
      RCLike.re ⟪φ, effective K V R φ + thirdOrder K V R φ + connectedFourth K V R φ⟫_ℂ +
        RCLike.re ⟪φ, D φ⟫_ℂ +
        RCLike.re ⟪excitation V R 2 φ, D (excitation V R 2 φ)⟫_ℂ +
        RCLike.re ⟪φ, K.starProjection (V (R (V (R (V (R (V (R (V φ)))))))))⟫_ℂ := by
  have hX := excitation_mem_orthogonal (V := V) hR 2 φ
  have h := congrArg RCLike.re (inner_dressing hR hH₀
    (fun x hx ↦ by rw [hK x hx]; exact K.zero_mem) hV 2 (⟨φ, hφ⟩ : K))
  have hPφ := K.starProjection_eq_self_iff.mpr hφ
  rw [Submodule.coe_inner, coe_selfEnergy_apply] at h
  have e1 : ⟪φ, D (excitation V R 2 φ)⟫_ℂ = 0 := by
    rw [← hD]
    exact Submodule.inner_right_of_mem_orthogonal (hDK φ hφ) hX
  have e2 : ⟪excitation V R 2 φ, D φ⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hDK φ hφ) hX
  have e3 : (H₀ + D + V) (φ - excitation V R 2 φ) =
      (H₀ + V) (φ - excitation V R 2 φ) + (D φ - D (excitation V R 2 φ)) := by
    rw [← map_sub D]
    simp only [LinearMap.add_apply]
    abel
  rw [e3, inner_add_right, map_add]
  change RCLike.re ⟪φ - excitation V R 2 φ, (H₀ + V) (φ - excitation V R 2 φ)⟫_ℂ =
    RCLike.re ⟪φ, K.starProjection (H₀ φ + V φ - V (excitation V R 4 φ))⟫_ℂ at h
  rw [h, hK φ hφ, zero_add, excitation_four_apply, effective_apply, thirdOrder_apply,
    connectedFourth_apply, hPφ]
  simp only [map_sub, map_add, h1 φ hφ, inner_sub_left, inner_sub_right, inner_add_right,
    inner_neg_right, map_neg, e1, e2, inner_zero_right, map_zero]
  ring

include hK hR in
/-- The residual of the trial vector in `Kᗮ`. -/
theorem norm_residual_le (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {φ : E} (hφ : φ ∈ K) :
    ‖(H₀ + D + V) (φ - excitation V R 2 φ) -
        K.starProjection ((H₀ + D + V) (φ - excitation V R 2 φ))‖ ≤
      v * (v / Δ) ^ 2 * ‖φ‖ + ‖D (excitation V R 2 φ)‖ := by
  have hX := excitation_mem_orthogonal (V := V) hR
  have hDX := apply_mem_orthogonal_of_forall_mem hD hDK (hX 2 φ)
  have hP0 : ∀ {x}, x ∈ Kᗮ → K.starProjection x = 0 :=
    fun hx ↦ (K.starProjection_apply_eq_zero_iff).mpr hx
  have hP1 : ∀ {x}, x ∈ K → K.starProjection x = x := fun hx ↦
    K.starProjection_eq_self_iff.mpr hx
  have h2 : H₀ (excitation V R (2 + 1) φ - excitation V R 2 φ) ∈ Kᗮ := by
    rw [map_sub, excitation_succ_apply, excitation_succ_apply V R 1, (hR _).2, (hR _).2]
    exact Kᗮ.sub_mem (K.sub_starProjection_mem_orthogonal _)
      (K.sub_starProjection_mem_orthogonal _)
  have e : (H₀ + D + V) (φ - excitation V R 2 φ) =
      K.starProjection (V (φ - excitation V R 2 φ)) + D φ +
        (H₀ (excitation V R (2 + 1) φ - excitation V R 2 φ) - D (excitation V R 2 φ)) := by
    have h3 := add_apply_dressing (V := V) hR 2 φ
    rw [hK φ hφ, zero_add] at h3
    calc _ = (H₀ + V) (φ - excitation V R 2 φ) + (D φ - D (excitation V R 2 φ)) := by
          rw [← map_sub D]
          simp only [LinearMap.add_apply]
          abel
      _ = _ := by rw [h3]; abel
  rw [e, map_add, hP0 (Kᗮ.sub_mem h2 hDX), add_zero,
    hP1 (K.add_mem (K.starProjection_apply_mem _) (hDK φ hφ)), add_sub_cancel_left]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_apply_excitation_sub_le hR hΔ
    (fun x hx ↦ mul_norm_le_norm_apply hgap hx) hv0 hv 2 φ) _)

variable {r : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr0 : 0 ≤ r)
  (hr : ∀ x, ‖R x‖ ≤ r * ‖x‖)
include hv0 hv hr0 hr

omit [K.HasOrthogonalProjection] in
theorem norm_resolvent_coupling_le {x : E} {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖R (V x)‖ ≤ v * r * b :=
  (hr _).trans ((mul_le_mul_of_nonneg_left ((hv x).trans (mul_le_mul_of_nonneg_left hx hv0))
    hr0).trans_eq (by ring))

omit [K.HasOrthogonalProjection] in
theorem norm_coupling_resolvent_le {x : E} {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖V (R x)‖ ≤ v * r * b :=
  (hv _).trans ((mul_le_mul_of_nonneg_left ((hr x).trans (mul_le_mul_of_nonneg_left hx hr0))
    hv0).trans_eq (by ring))

omit [K.HasOrthogonalProjection] in
theorem norm_excitation_two_le (x : E) :
    ‖excitation V R 2 x‖ ≤ (v * r + (v * r) ^ 2) * ‖x‖ := by
  have h1 := norm_resolvent_coupling_le hv0 hv hr0 hr (le_refl ‖x‖)
  have h2 := norm_resolvent_coupling_le hv0 hv hr0 hr h1
  rw [excitation_two_apply]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem norm_normalization_le (x : E) :
    ‖normalization K V R x‖ ≤ (v * r + (v * r) ^ 2) ^ 2 * ‖x‖ := by
  have h0 := norm_excitation_two_le hv0 hv hr0 hr x
  have h1 := norm_coupling_resolvent_le hv0 hv hr0 hr h0
  have h2 := norm_coupling_resolvent_le hv0 hv hr0 hr h1
  exact (K.norm_starProjection_apply_le _).trans ((norm_sub_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))

include hH₀ hV hR in
/-- `N` differs from `A = P V R² V P` by the overlaps of the first and second orders of the
amplitude, and a term of fourth order. -/
theorem norm_normalization_sub_admixture_le {ε : ℝ}
    (hε : ∀ x ∈ K, ‖K.starProjection (V (R (R (V (R (V x))))))‖ ≤ ε * ‖x‖) {φ : E} (hφ : φ ∈ K) :
    ‖normalization K V R φ - admixture K V R φ‖ ≤ (2 * ε + (v * r) ^ 4) * ‖φ‖ := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hP := K.inner_starProjection_left_eq_right
  -- the adjoint overlap has the same bound
  have hε' : ‖K.starProjection (V (R (V (R (R (V φ))))))‖ ≤ ε * ‖φ‖ := by
    set u := K.starProjection (V (R (V (R (R (V φ))))))
    have hu : u ∈ K := K.starProjection_apply_mem _
    have hPu : K.starProjection u = u := K.starProjection_eq_self_iff.mpr hu
    have h1 : ⟪u, u⟫_ℂ = ⟪φ, K.starProjection (V (R (R (V (R (V u))))))⟫_ℂ := by
      rw [← hP φ, K.starProjection_eq_self_iff.mpr hφ, ← hV φ, ← hRs, ← hRs, ← hV _ (R (V u)),
        ← hRs, ← hV _ u]
      exact (hP _ _).trans (by rw [hPu])
    have h2 : ‖u‖ * ‖u‖ ≤ ε * ‖φ‖ * ‖u‖ := by
      calc ‖u‖ * ‖u‖ = ‖⟪u, u⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
        _ ≤ ‖φ‖ * (ε * ‖u‖) := by
            rw [h1]
            exact (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hε u hu) (norm_nonneg _))
        _ = _ := by ring
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]
      exact (norm_nonneg _).trans (hε φ hφ)
    · exact le_of_mul_le_mul_right h2 h0
  have h1 := norm_resolvent_coupling_le hv0 hv hr0 hr (norm_resolvent_coupling_le hv0 hv hr0 hr
    (le_refl ‖φ‖))
  have h2 : ‖K.starProjection (V (R (V (R (R (V (R (V φ))))))))‖ ≤ (v * r) ^ 4 * ‖φ‖ :=
    (K.norm_starProjection_apply_le _).trans ((norm_coupling_resolvent_le hv0 hv hr0 hr
      (norm_coupling_resolvent_le hv0 hv hr0 hr h1)).trans_eq (by ring))
  have e : normalization K V R φ - admixture K V R φ =
      K.starProjection (V (R (V (R (R (V (R (V φ)))))))) -
        K.starProjection (V (R (R (V (R (V φ)))))) -
        K.starProjection (V (R (V (R (R (V φ)))))) := by
    change K.starProjection
      (V (R (excitation V R 2 φ)) - V (R (V (R (excitation V R 2 φ))))) - _ = _
    rw [excitation_two_apply, admixture_apply, K.starProjection_eq_self_iff.mpr hφ]
    simp only [map_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sub_le (K.starProjection (V (R (V (R (R (V (R (V φ)))))))))
    (K.starProjection (V (R (R (V (R (V φ))))))), hε φ hφ]

omit [K.HasOrthogonalProjection] in
/-- The amplitude commutes with a block-diagonal operator up to its commutator with `V`. -/
theorem norm_apply_excitation_sub_excitation_le (hDR : ∀ x, R (D x) = D (R x)) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : ∀ x, ‖D (V x) - V (D x)‖ ≤ κ * ‖x‖) (x : E) :
    ‖D (excitation V R 2 x) - excitation V R 2 (D x)‖ ≤ κ * r * (1 + 2 * (v * r)) * ‖x‖ := by
  have hκ' : ∀ {y : E} {b : ℝ}, ‖y‖ ≤ b → ‖R (D (V y) - V (D y))‖ ≤ r * (κ * b) := fun hy ↦
    (hr _).trans (mul_le_mul_of_nonneg_left ((hκ _).trans (mul_le_mul_of_nonneg_left hy hκ0)) hr0)
  have h1 := hκ' (le_refl ‖x‖)
  have h2 := hκ' (norm_resolvent_coupling_le hv0 hv hr0 hr (le_refl ‖x‖))
  have h3 := norm_resolvent_coupling_le hv0 hv hr0 hr h1
  have e : D (excitation V R 2 x) - excitation V R 2 (D x) =
      R (D (V x) - V (D x)) - (R (D (V (R (V x))) - V (D (R (V x)))) +
        R (V (R (D (V x) - V (D x))))) := by
    rw [excitation_two_apply, excitation_two_apply]
    simp only [map_sub, ← hDR]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_add_le (R (D (V (R (V x))) - V (D (R (V x)))))
    (R (V (R (D (V x) - V (D x)))))]

omit hr0 hr in
/-- The terms of odd order, bounded by the norm: the third order, the overlap `P V R² V R V P` and
the fifth order. -/
theorem norm_odd_terms_le (hΔ : 0 < Δ) (hr : ∀ x, ‖R x‖ ≤ Δ⁻¹ * ‖x‖) :
    (∀ x ∈ K, ‖thirdOrder K V R x‖ ≤ v ^ 3 / Δ ^ 2 * ‖x‖) ∧
      (∀ x ∈ K, ‖K.starProjection (V (R (R (V (R (V x))))))‖ ≤ v ^ 3 / Δ ^ 3 * ‖x‖) ∧
      ∀ x ∈ K, ‖K.starProjection (V (R (V (R (V (R (V (R (V x)))))))))‖ ≤
        v ^ 5 / Δ ^ 4 * ‖x‖ := by
  have hr0 : 0 ≤ Δ⁻¹ := by positivity
  have hP : ∀ {x : E} {b : ℝ}, ‖x‖ ≤ b → ‖K.starProjection (V x)‖ ≤ v * b := fun hx ↦
    (K.norm_starProjection_apply_le _).trans ((hv _).trans (mul_le_mul_of_nonneg_left hx hv0))
  have h1 := fun x : E ↦ norm_resolvent_coupling_le hv0 hv hr0 hr (le_refl ‖x‖)
  have h2 := fun x ↦ norm_resolvent_coupling_le hv0 hv hr0 hr (h1 x)
  refine ⟨fun x hx ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [thirdOrder_apply, K.starProjection_eq_self_iff.mpr hx]
    exact (hP (h2 x)).trans_eq (by field_simp)
  · exact (hP ((hr _).trans (mul_le_mul_of_nonneg_left (h2 x) hr0))).trans_eq (by field_simp)
  · exact (hP (norm_resolvent_coupling_le hv0 hv hr0 hr
      (norm_resolvent_coupling_le hv0 hv hr0 hr (h2 x)))).trans_eq (by field_simp)

end Trial

end Feshbach

end LGT
