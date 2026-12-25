/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Clusters
import LGTLean.Net.SchriefferWolff.FactorizedResolvent
import LGTLean.Net.SchriefferWolff.HalfLines
import LGTLean.Net.SchriefferWolff.LevelInverse

/-!
# The Schrieffer–Wolff transformation that preserves every level of an unbounded operator

Let `T` be a self-adjoint operator with pure point spectrum: mutually orthogonal projections `P_j`
with sum `1` onto spaces on which `T = ω_j`, of any dimension, for an arbitrary index set. The
transformations of this file make `T + V` block-diagonal for all the `P_j` at the same time,
`e^S (T + V) e^{-S} = T + K` with `K` commuting with every `P_j`. How large `V` may be compared with
`T` depends on the growth of the gaps of `T`.

* If `V` is bounded, a uniform gap `|ω_j - ω_k| ≥ Δ` suffices, with `15 π ‖V‖ ≤ 2 Δ`
  (`ManyBody.IsClusterSplitting.exists_isDomainConjugation_of_bounded`).
* If `V` is bounded relative to the square root, `‖V x‖² ≤ v² ⟨x, (T - c) x⟩`, a uniform gap of the
  *square roots* of the levels suffices: `ω_j = c + d_j²` with `d_j ≥ m > 0` and `|d_j - d_k| ≥ Δ`.
  The condition on `v` is `15 (π / (4 Δ) + 1 / m) v ≤ 1`
  (`ManyBody.IsClusterSplitting.exists_isDomainConjugation_of_sqrt`). The levels `j²` have this
  property, and so do the levels `j (j + 1) = (j + 1/2)² - 1/4`.
* If `V` is bounded relative to `T`, the levels must grow geometrically
  (`LGTLean.Net.SchriefferWolff.Clusters`, `LGTLean.Net.SchriefferWolff.ClusterGrowth`). For the
  levels `j²` the first-order equation has no bounded solution for a certain `V` that couples
  neighbouring levels only (`ManyBody.exists_symmetric_not_exists_solution`): that the matrix of
  `V` is banded does not help.

No condition on the matrix of `V` appears, and none is needed for the higher orders: the inverse of
the commutator is defined on the whole space of the operators that are bounded relative to
`(T - c)^{1/2}`, and the terms of the expansion remain in this space.

The second statement uses the factorization `[D², S] = D [D, S] + [D, S] D` for `D = (T - c)^{1/2}`.
The equation `D Z + Z D = V` has a solution that is bounded on the space
(`ManyBody.exists_anticommutatorInverse`), and `[D, S] = Z - 𝒟 Z` is the equation of a bounded
perturbation for an operator with a uniform gap (`ManyBody.IsProjectionFamily.exists_levelInverse`).

The file states no gauge theory and belongs in QICLean. The sources of
`LGTLean.Net.SchriefferWolff.Splitting` treat matrices; these statements are not in them.

## Main results

* `ManyBody.IsClusterSplitting.exists_isDomainConjugation_of_bounded` — bounded perturbations.
* `ManyBody.IsClusterSplitting.exists_isDomainConjugation_of_sqrt` — perturbations bounded relative
  to the square root.
-/

open scoped ComplexOrder InnerProductSpace Real

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {κ : Type*}
  {P : κ → E →L[ℂ] E}

/-! ### The inverse of the commutator with the square of an operator -/

section Square

variable {R : E →L[ℂ] E} (hP : IsProjectionFamily P) (hR : ∀ j, Commute (P j) R)
include hP hR

/-- **The inverse of the commutator with `D²`** on the operators bounded relative to `D`. Let `D`
act as `d_j > 0` on the range of `P_j`, with `|d_j - d_k| ≥ Δ` for `j ≠ k`, and let `R = D⁻¹`. There
is a bounded linear `L` from the bimodule to the algebra of `R` with `[D², L X] = X - 𝒟 X`, that is,
`(L X) R² - R² (L X) = R² (X - 𝒟 X) R`, and `‖L X‖ ≤ (π / (4 Δ) + ‖R‖) ‖X‖`. The values have
vanishing diagonal blocks and are skew-symmetric on the symmetric elements. -/
theorem exists_square_inverse {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd0 : ∀ j, 0 < d j)
    (hd : ∀ j k, j ≠ k → Δ ≤ |d j - d k|) (hR0 : 0 ≤ R) (hRi : Function.Injective R)
    (hRP : ∀ j, R * P j = ((d j)⁻¹ : ℂ) • P j) :
    ∃ L : relativeBimodule R →L[ℂ] relativeAlgebra R,
      (∀ X, (L X).val.1 * (R * R) - R * R * (L X).val.1 =
        R * R * (X - relativeClusterPinching hP hR X).val.1 * R) ∧
      (∀ X, ‖L X‖ ≤ (π / (4 * Δ) + ‖R‖) * ‖X‖) ∧ (∀ X j, P j * (L X).val.1 * P j = 0) ∧
      ∀ X ∈ symmetricRelative R, L X ∈ skewRelative R := by
  obtain ⟨Z, hZ, hZn, hZs⟩ := exists_anticommutatorInverse hR0 hRi
  obtain ⟨Γ, hΓn, hΓ0, hΓ, hΓs⟩ := hP.exists_levelInverse hΔ hd
  have hRs : star R = R := hR0.isSelfAdjoint
  have h1 : ∀ X, Γ (Z X) * R - R * Γ (Z X) = R * (Z X - hP.pinching (Z X)) * R := fun X ↦
    hP.mul_sub_mul_eq (fun j ↦ (hd0 j).ne') hRP (fun j ↦ (hR j).eq.trans (hRP j)) (hΓ0 _) (hΓ _)
  have h2 : ∀ X, (Z X - hP.pinching (Z X)) * R + R * (Z X - hP.pinching (Z X)) =
      R * (X - relativeClusterPinching hP hR X).val.1 := fun X ↦ by
    change _ = R * (X.val.1 - hP.pinching X.val.1)
    rw [mul_sub R X.val.1, ← hP.pinching_mul_left hR, ← hZ, map_add, hP.pinching_mul_left hR,
      hP.pinching_mul_right hR, sub_mul, mul_sub]
    abel
  have hW : ∀ X, ‖Z X - hP.pinching (Z X)‖ ≤ ‖X‖ := fun X ↦ by
    linarith [norm_sub_le (Z X) (hP.pinching (Z X)), hP.norm_pinching_le (Z X), hZn X]
  have hS : ∀ X, ‖Γ (Z X)‖ ≤ π / (4 * Δ) * ‖X‖ := fun X ↦ by
    refine (hΓn _).trans ((mul_le_mul_of_nonneg_left (hZn X) (by positivity)).trans_eq ?_)
    field_simp
    ring
  have hmem : ∀ X, (Γ (Z X), Γ (Z X) + (Z X - hP.pinching (Z X)) * R,
      Γ (Z X) - R * (Z X - hP.pinching (Z X))) ∈ relativeAlgebra R := fun X ↦ by
    constructor
    · change R * (Γ (Z X) + (Z X - hP.pinching (Z X)) * R) = Γ (Z X) * R
      rw [mul_add, ← mul_assoc, ← h1, add_sub_cancel]
    · change (Γ (Z X) - R * (Z X - hP.pinching (Z X))) * R = R * Γ (Z X)
      rw [sub_mul, ← h1, sub_sub_cancel]
  have hN : ∀ X, ‖(⟨_, hmem X⟩ : relativeAlgebra R)‖ ≤ (π / (4 * Δ) + ‖R‖) * ‖X‖ := fun X ↦ by
    have h3 : ‖Z X - hP.pinching (Z X)‖ * ‖R‖ ≤ ‖R‖ * ‖X‖ :=
      (mul_le_mul_of_nonneg_right (hW X) (norm_nonneg R)).trans_eq (mul_comm _ _)
    rw [add_mul]
    refine max_le ((hS X).trans (le_add_of_nonneg_right (by positivity)))
      (max_le ((norm_add_le _ _).trans (add_le_add (hS X) ((norm_mul_le _ _).trans h3)))
        ((norm_sub_le _ _).trans (add_le_add (hS X) ((norm_mul_le _ _).trans ?_))))
    rwa [mul_comm]
  refine ⟨LinearMap.mkContinuous
    { toFun := fun X ↦ ⟨_, hmem X⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        change (_, _, _) = (_ + _, _ + _, _ + _)
        simp only [map_add, Prod.mk.injEq, true_and, sub_mul, mul_sub, add_mul, mul_add]
        constructor <;> abel)
      map_smul' := fun a X ↦ Subtype.ext (by
        change (_, _, _) = (a • _, a • _, a • _)
        simp only [map_smul, smul_add, smul_sub, sub_mul, mul_sub, smul_mul_assoc,
          mul_smul_comm]) } (π / (4 * Δ) + ‖R‖) hN, fun X ↦ ?_, hN, fun X j ↦ hΓ0 _ j,
    fun X hX ↦ ?_⟩
  · change Γ (Z X) * (R * R) - R * R * Γ (Z X) = _
    calc _ = (Γ (Z X) * R - R * Γ (Z X)) * R + R * (Γ (Z X) * R - R * Γ (Z X)) := by noncomm_ring
      _ = R * ((Z X - hP.pinching (Z X)) * R + R * (Z X - hP.pinching (Z X))) * R := by
        rw [h1]
        noncomm_ring
      _ = _ := by rw [h2, ← mul_assoc]
  · have h3 : star (Γ (Z X)) = -Γ (Z X) := by rw [hΓs, hZs X hX]
    refine ⟨h3, ?_⟩
    change star (Γ (Z X) + (Z X - hP.pinching (Z X)) * R) =
      -(Γ (Z X) - R * (Z X - hP.pinching (Z X)))
    rw [star_add, star_mul, star_sub, hP.star_pinching, h3, hZs X hX, hRs]
    abel

end Square

/-! ### Operators with a domain -/

namespace IsClusterSplitting

variable {T : E →ₗ.[ℂ] E} {ω : κ → ℝ} (h : IsClusterSplitting T P ω 0)
include h

/-- The resolvent acts as `1 / (ω_j - c)` on the range of `P_j`. -/
theorem resolvent_mul {c : ℝ} {G : E →L[ℂ] E} (hG : IsResolventAt T c G) {j : κ}
    (hj : ω j - c ≠ 0) : G * P j = (((ω j - c : ℝ) : ℂ)⁻¹) • P j := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : P j (G (P j x)) = G (P j x) := by
    have h2 : Commute (P j) G := hG.commute (h.map_mem j)
    rw [← mul_apply_eq_comp, h2.eq, mul_apply_eq_comp, h.isProjectionFamily.apply_apply]
  have h2 := h.norm_sub_le j (hG.mem_graph (P j x)) h1
  rw [Pi.zero_apply, zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
  change G (P j x) = (((ω j - c : ℝ) : ℂ)⁻¹) • P j x
  rw [eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr hj), Complex.ofReal_sub, sub_smul, ← h2,
    add_sub_cancel_right]

/-- **Bounded perturbations.** Let the self-adjoint `T` have the levels `ω_j`, of any multiplicity,
with `|ω_j - ω_k| ≥ Δ` for `j ≠ k`, and let `W` be a bounded self-adjoint operator with
`15 π ‖W‖ ≤ 2 Δ`. There are a bounded antihermitian `S` with `P_j S P_j = 0` and a bounded
self-adjoint `K` that commutes with every `P_j`, with `e^S (T + W) e^{-S} = T + K`,
`‖S‖ ≤ π / Δ ‖W‖`, `‖K‖ ≤ 2 ‖W‖`, and `K` differs from the block-diagonal part of `W` by at most
`15 π / Δ ‖W‖²`. The number of the levels does not appear. -/
theorem exists_isDomainConjugation_of_bounded (hT : IsSelfAdjoint T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsep : ∀ j k, j ≠ k → Δ ≤ |ω j - ω k|) {W : E →L[ℂ] E} (hW : IsSelfAdjoint W)
    (hv : 15 * π * ‖W‖ ≤ 2 * Δ) :
    ∃ S K : E →L[ℂ] E, IsDomainConjugation T (W.toLinearMap ∘ₗ T.domain.subtype) S
        (K.toLinearMap ∘ₗ T.domain.subtype) ∧
      (∀ j, P j * S * P j = 0) ∧ IsSelfAdjoint K ∧ (∀ j, Commute (P j) K) ∧
      ‖S‖ ≤ π / Δ * ‖W‖ ∧ ‖K‖ ≤ 2 * ‖W‖ ∧
      ‖K - h.isProjectionFamily.pinching W‖ ≤ 15 * π / Δ * ‖W‖ ^ 2 := by
  have hP := h.isProjectionFamily
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ j, Δ / 2 ≤ |ω j - c| := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
    · exact ⟨0, fun j ↦ (hκ.false j).elim⟩
    · refine ⟨ω j₀ + Δ / 2, fun j ↦ ?_⟩
      rcases eq_or_ne j j₀ with rfl | hj
      · rw [sub_add_cancel_left, abs_neg]
        exact le_abs_self _
      · have h1 := abs_sub_abs_le_abs_sub (ω j - ω j₀) (Δ / 2)
        rw [abs_of_pos (half_pos hΔ), sub_sub] at h1
        linarith [hsep j j₀ hj]
  obtain ⟨G, hG, hGs, -⟩ := exists_isResolventAt hT (half_pos hΔ) fun x ↦
    h.le_norm_sub (half_pos hΔ).le (fun j ↦ by rw [Pi.zero_apply, zero_add]; exact hc j)
      (T.mem_graph x)
  have hne : ∀ j, ω j - c ≠ 0 := fun j ↦ abs_pos.mp ((half_pos hΔ).trans_le (hc j))
  obtain ⟨Γ, hΓn, hΓ0, hΓ, hΓs⟩ := hP.exists_levelInverse (d := fun j ↦ ω j - c) hΔ
    fun j k hjk ↦ by rw [sub_sub_sub_cancel_right]; exact hsep j k hjk
  have hcG : ∀ j, Commute (P j) G := fun j ↦ hG.commute (h.map_mem j)
  have hGP := fun j ↦ h.resolvent_mul hG (hne j)
  have hc1 : ∀ j, Commute (P j) (1 : E →L[ℂ] E) := fun j ↦ Commute.one_right _
  have hG1 : IsResolventAt T c (1 * G) := by rwa [one_mul]
  have hV : ∀ A : E →L[ℂ] E, mulSub T c (A * G) = A.toLinearMap ∘ₗ T.domain.subtype := fun A ↦
    LinearMap.ext fun x ↦ congrArg A (hG.apply_sub x)
  set L : relativeBimodule (1 : E →L[ℂ] E) →L[ℂ] relativeAlgebra (1 : E →L[ℂ] E) :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ ⟨(Γ X.val.1, Γ X.val.1, Γ X.val.1),
          (one_mul _).trans (mul_one _).symm, (mul_one _).trans (one_mul _).symm⟩
        map_add' := fun X Y ↦ Subtype.ext (by
          have h1 := map_add Γ X.val.1 Y.val.1
          exact Prod.ext h1 (Prod.ext h1 h1))
        map_smul' := fun a X ↦ Subtype.ext (by
          have h1 := map_smul Γ a X.val.1
          exact Prod.ext h1 (Prod.ext h1 h1)) } (π / (2 * Δ)) fun X ↦ by
        have h1 : ‖Γ X.val.1‖ ≤ π / (2 * Δ) * ‖X‖ :=
          (hΓn _).trans (by gcongr; exact norm_fst_le X.val)
        exact max_le h1 (max_le h1 h1) with hL
  have hLn : ∀ X, ‖L X‖ ≤ π / (2 * Δ) * ‖X‖ := fun X ↦ by
    have h1 : ‖Γ X.val.1‖ ≤ π / (2 * Δ) * ‖X‖ :=
      (hΓn _).trans (by gcongr; exact norm_fst_le X.val)
    exact max_le h1 (max_le h1 h1)
  have hs1 : star (1 : E →L[ℂ] E) = 1 := star_one _
  have hWn : ‖(⟨(W, W), (one_mul _).trans (mul_one _).symm⟩ :
      relativeBimodule (1 : E →L[ℂ] E))‖ = ‖W‖ := max_self _
  obtain ⟨Z, h1, h0, h2, h3, h4⟩ := exists_isDomainConjugation_of_factor (F := G) hG1
    (Commute.one_left G) hs1 hGs
    (fun X hX ↦ by
      refine isSelfAdjoint_addOn hT (mulSub_mul_symm hG1 (Commute.one_left G) hs1 hGs hX)
        (a := ‖X.val.1‖) zero_lt_one fun x ↦ ?_
      rw [hV, zero_mul, add_zero]
      exact X.val.1.le_opNorm _)
    (𝒟 := relativeClusterPinching hP hc1) (L := L) (q := 2) (ℓ := π / (2 * Δ))
    (X := ⟨(W, W), (one_mul _).trans (mul_one _).symm⟩)
    (fun X ↦ by
      rw [one_mul]
      exact hP.mul_sub_mul_eq hne hGP (fun j ↦ (hcG j).eq.trans (hGP j)) (hΓ0 _) (hΓ _))
    (fun X hX ↦ relativeClusterPinching_mem_symmetricRelative hP hc1 hX)
    (fun X hX ↦ by
      have h5 : X.val.1 = X.val.2 :=
        (one_mul _).symm.trans ((show 1 * X.val.1 = X.val.2 * 1 from X.property).trans (mul_one _))
      have h6 : star (Γ X.val.1) = -Γ X.val.1 := by
        rw [hΓs, show star X.val.1 = X.val.2 from hX, ← h5]
      exact ⟨h6, h6⟩)
    one_le_two (by positivity)
    (fun Y ↦ by
      rw [two_mul]
      exact (_root_.norm_sub_le _ _).trans
        (add_le_add le_rfl (norm_relativeClusterPinching_le hP hc1 Y)))
    hLn (norm_relativeClusterPinching_le hP hc1) hW (by
      rw [hWn, show 5 * (1 + 2) * (π / (2 * Δ)) * ‖W‖ = 15 * π * ‖W‖ / (2 * Δ) by ring]
      exact (div_le_one (by positivity)).mpr hv)
  rw [hWn] at h2 h3 h4
  rw [hV, hV] at h1
  refine ⟨_, _, h1, hΓ0 _, ?_, hP.commute_pinching _, ?_, (norm_fst_le _).trans h3, ?_⟩
  · have h5 : (relativeClusterPinching hP hc1 Z).val.1 = (relativeClusterPinching hP hc1 Z).val.2 :=
      (one_mul _).symm.trans ((relativeClusterPinching hP hc1 Z).property.trans (mul_one _))
    exact (show star _ = _ from h0).trans h5.symm
  · refine ((norm_fst_le _).trans h2).trans_eq ?_
    field_simp
  · refine ((norm_fst_le _).trans h4).trans_eq ?_
    field_simp
    ring

/-- **Perturbations bounded relative to the square root.** Let the self-adjoint `T` have the levels
`ω_j = c + d_j²`, of any multiplicity, with `d_j ≥ m > 0` and `|d_j - d_k| ≥ Δ` for `j ≠ k`. Let `V`
be symmetric on the domain of `T` with `‖V x‖² ≤ v² ⟨x, (T - c) x⟩`, and let `ℓ = π / (4 Δ) + 1 / m`
satisfy `15 ℓ v ≤ 1`. There are a bounded antihermitian `S` with `P_j S P_j = 0` and a symmetric `K`
on the domain that commutes with every `P_j`, with `e^S (T + V) e^{-S} = T + K`. The bounds are
`‖S‖ ≤ 2 ℓ v`, `‖K x‖² ≤ (2 v)² ⟨x, (T - c) x⟩`, and on every block `K` differs from `P_j V P_j` by
an operator with the bound `30 ℓ v²` in place of `2 v`. -/
theorem exists_isDomainConjugation_of_sqrt (hT : IsSelfAdjoint T) {c m Δ v : ℝ} {d : κ → ℝ}
    (hm : 0 < m) (hΔ : 0 < Δ) (hω : ∀ j, ω j = c + d j ^ 2) (hd : ∀ j, m ≤ d j)
    (hsep : ∀ j k, j ≠ k → Δ ≤ |d j - d k|) {V : T.domain →ₗ[ℂ] E}
    (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) (hv0 : 0 ≤ v)
    (hV : ∀ x : T.domain, ‖V x‖ ^ 2 ≤ v ^ 2 * RCLike.re ⟪(x : E), T x - (c : ℂ) • (x : E)⟫_ℂ)
    (hv : 15 * (π / (4 * Δ) + 1 / m) * v ≤ 1) :
    ∃ (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E), IsDomainConjugation T V S K ∧
      (∀ j, P j * S * P j = 0) ∧
      (∀ j (x : T.domain) (hx : P j x ∈ T.domain), K ⟨P j x, hx⟩ = P j (K x)) ∧
      ‖S‖ ≤ 2 * (π / (4 * Δ) + 1 / m) * v ∧
      (∀ x : T.domain, ‖K x‖ ^ 2 ≤
        (2 * v) ^ 2 * RCLike.re ⟪(x : E), T x - (c : ℂ) • (x : E)⟫_ℂ) ∧
      ∀ j (x : T.domain), P j x = x → ‖K x - P j (V x)‖ ^ 2 ≤
        (30 * (π / (4 * Δ) + 1 / m) * v ^ 2) ^ 2 *
          RCLike.re ⟪(x : E), T x - (c : ℂ) • (x : E)⟫_ℂ := by
  have hP := h.isProjectionFamily
  have hd0 : ∀ j, 0 < d j := fun j ↦ hm.trans_le (hd j)
  have hωc : ∀ j, ω j - c = d j ^ 2 := fun j ↦ by rw [hω, add_sub_cancel_left]
  obtain ⟨R, hRn, hR0, hRP, hPR⟩ := hP.exists_nonneg_scalar (ρ := fun j ↦ (d j)⁻¹) (C := m⁻¹)
    (fun j ↦ (inv_pos.mpr (hd0 j)).le) (fun j ↦ inv_anti₀ hm (hd j)) (by positivity)
  simp only [Complex.ofReal_inv] at hRP hPR
  have hcR : ∀ j, Commute (P j) R := fun j ↦ (hPR j).trans (hRP j).symm
  have hRs : star R = R := hR0.isSelfAdjoint
  have hG : IsResolventAt T c (R * R) := by
    obtain ⟨G, hG, -, -⟩ := exists_isResolventAt hT (sq_pos_of_pos hm) fun x ↦
      h.le_norm_sub (sq_nonneg m) (fun j ↦ by
        rw [Pi.zero_apply, zero_add, hωc, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hm.le (hd j) 2) (T.mem_graph x)
    have h1 : G = R * R := hP.ext_blocks fun j k ↦ by
      rw [mul_assoc, mul_assoc, h.resolvent_mul hG (by rw [hωc]; exact (sq_pos_of_pos (hd0 k)).ne'),
        mul_assoc, hRP, mul_smul_comm _ R, hRP, smul_smul, hωc, Complex.ofReal_pow, sq, mul_inv]
    rwa [← h1]
  have hRi : Function.Injective R := fun x y hxy ↦ hG.injective (congrArg R hxy)
  have hRa : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y ↦ by
    conv_lhs => rw [← hRs, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  -- `⟨x, (T - c) x⟩ = ‖D x‖²`
  have hq : ∀ x : T.domain, RCLike.re ⟪(x : E), T x - (c : ℂ) • (x : E)⟫_ℂ =
      ‖R (T x - (c : ℂ) • (x : E))‖ ^ 2 := fun x ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hRa, inner_re_symm]
    exact congrArg (fun z ↦ RCLike.re ⟪T x - (c : ℂ) • (x : E), z⟫_ℂ) (hG.apply_sub x).symm
  obtain ⟨X, hXs, rfl, hXn⟩ := exists_eq_mulSub_mul_self hG hRs hs hv0 fun x ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← hq]
    exact hV x
  obtain ⟨L, hL, hLn, hL0, hLs⟩ := exists_square_inverse hP hcR hΔ hd0 hsep hR0 hRi hRP
  have hLn' : ∀ X, ‖L X‖ ≤ (π / (4 * Δ) + 1 / m) * ‖X‖ := fun X ↦ (hLn X).trans (by
    rw [one_div]
    gcongr)
  obtain ⟨Z, h1, h0, h2, h3, h4⟩ := exists_isDomainConjugation_of_factor hG (Commute.refl R) hRs hRs
    (fun X hX ↦ by
      refine isSelfAdjoint_addOn_of_sub hT (mulSub_mul_symm hG (Commute.refl R) hRs hRs hX)
        (a := ‖X.val.1‖ ^ 2 / 2) (b := 1 / 2) (c := c) (by norm_num) (by norm_num) fun x ↦ ?_
      have h1 : ‖mulSub T c (X.val.1 * R) x‖ ≤ ‖X.val.1‖ * ‖R (T x - (c : ℂ) • (x : E))‖ :=
        X.val.1.le_opNorm _
      have h2 : ‖R (T x - (c : ℂ) • (x : E))‖ ^ 2 ≤ ‖(x : E)‖ * ‖T x - (c : ℂ) • (x : E)‖ := by
        rw [← hq]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
      nlinarith [sq_nonneg (‖X.val.1‖ ^ 2 / 2 * ‖(x : E)‖ - 1 / 2 * ‖T x - (c : ℂ) • (x : E)‖)])
    hL (fun X hX ↦ relativeClusterPinching_mem_symmetricRelative hP hcR hX) hLs one_le_two
    (by positivity) (fun Y ↦ by
      rw [two_mul]
      exact (_root_.norm_sub_le _ _).trans
        (add_le_add le_rfl (norm_relativeClusterPinching_le hP hcR Y)))
    hLn' (norm_relativeClusterPinching_le hP hcR) hXs (by
      refine le_trans ?_ hv
      rw [show (5 : ℝ) * (1 + 2) = 15 by norm_num]
      gcongr)
  have hproj : ∀ j (x : T.domain) (hx : P j x ∈ T.domain),
      T ⟨P j x, hx⟩ - (c : ℂ) • P j x = P j (T x - (c : ℂ) • (x : E)) := fun j x hx ↦ by
    rw [map_sub, map_smul,
      T.mem_graph_snd_inj (T.mem_graph ⟨P j x, hx⟩) (h.map_mem j (T.mem_graph x)) rfl]
  have hPRa : ∀ j x, R (P j x) = P j (R x) := fun j x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (hcR j).eq.symm
  have hbd : ∀ (A : E →L[ℂ] E) (C : ℝ) (x : T.domain), ‖A‖ ≤ C →
      ‖A (R (T x - (c : ℂ) • (x : E)))‖ ^ 2 ≤
        C ^ 2 * RCLike.re ⟪(x : E), T x - (c : ℂ) • (x : E)⟫_ℂ := fun A C x hA ↦ by
    rw [hq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans ?_) 2
    gcongr
  refine ⟨_, _, h1, hL0 Z, fun j x hx ↦ ?_, ((relativeAlgebra.norm_fst_le _).trans h2).trans ?_,
    fun x ↦ ?_, fun j x hx ↦ ?_⟩
  · rw [mulSub_apply, mulSub_apply, hproj]
    change hP.pinching Z.val.1 (R (P j _)) = P j (hP.pinching Z.val.1 (R _))
    rw [hPRa]
    exact (congrArg (fun B : E →L[ℂ] E ↦ B (R (T x - (c : ℂ) • (x : E))))
      (hP.commute_pinching Z.val.1 j).eq).symm
  · gcongr
  · exact hbd _ _ x (((norm_fst_le _).trans h3).trans (by gcongr))
  · have hx' : P j x ∈ T.domain := by rw [hx]; exact x.property
    have h8 := hproj j x hx'
    have h9 : (⟨P j x, hx'⟩ : T.domain) = x := Subtype.ext hx
    rw [h9, hx] at h8
    have h10 : P j (mulSub T c (X.val.1 * R) x) =
        mulSub T c ((relativeClusterPinching hP hcR X).val.1 * R) x := by
      rw [mulSub_apply, mulSub_apply]
      change P j (X.val.1 (R (T x - (c : ℂ) • (x : E)))) =
        hP.pinching X.val.1 (R (T x - (c : ℂ) • (x : E)))
      rw [h8, hPRa]
      have h11 := congrArg (fun B : E →L[ℂ] E ↦ B (R (T x - (c : ℂ) • (x : E))))
        (hP.pinching_block X.val.1 j)
      have h12 := congrArg (fun B : E →L[ℂ] E ↦ B (P j (R (T x - (c : ℂ) • (x : E)))))
        (hP.commute_pinching X.val.1 j).eq
      change P j (hP.pinching X.val.1 (P j _)) = P j (X.val.1 (P j _)) at h11
      change P j (hP.pinching X.val.1 (P j _)) = hP.pinching X.val.1 (P j (P j _)) at h12
      rw [← h11, h12, hP.apply_apply]
    rw [h10, mulSub_apply, mulSub_apply, ← sub_apply, ← sub_mul]
    refine hbd _ _ x ((norm_fst_le (relativeClusterPinching hP hcR Z -
      relativeClusterPinching hP hcR X).val).trans (h4.trans ?_))
    calc 2 * ‖X‖ * (5 * (1 + 2) * (π / (4 * Δ) + 1 / m) * ‖X‖)
        = 30 * (π / (4 * Δ) + 1 / m) * ‖X‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

end IsClusterSplitting

end ManyBody
