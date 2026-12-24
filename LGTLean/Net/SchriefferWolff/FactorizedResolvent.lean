/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.ResolventOperator

/-!
# The Schrieffer–Wolff transformation for a factorized resolvent

Let `T` be a self-adjoint operator with a domain and `(T - c)⁻¹ = R F` with commuting self-adjoint
bounded operators `R` and `F`. The elements `(Y, Y')` of the bimodule `ManyBody.relativeBimodule R`
represent the operators `V = Y R⁻¹ = R⁻¹ Y'` that are bounded relative to `R⁻¹`, and
`V = Y F (T - c)` on the domain of `T`. Three cases are used.

* `F = 1`: the operators bounded relative to `T`, as in
  `LGTLean.Net.SchriefferWolff.ResolventOperator`.
* `R = F = (T - c)^{-1/2}`: the operators bounded relative to `(T - c)^{1/2}`.
* `R = 1`: the bounded operators.

If `F ≠ 1`, then `T` itself is not in the bimodule, and the commutator with `T` is an unbounded
derivation of the algebra `ManyBody.relativeAlgebra R` with values in the bimodule
(`ManyBody.factorDerivation`): `[T, S] = V` means `S (R F) - (R F) S = (R F) Y F`. It is closed
(`ManyBody.isClosedDerivation_factorDerivation`), so that the abstract theorem
(`ManyBody.BlockSplitting.exists_transformation`) applies.
`ManyBody.exists_isDomainConjugation_of_factor` is the resulting transformation of `T + V` with
domains. Its input is a bounded inverse of the commutator from the bimodule to the algebra. A
smaller class of perturbations than the one for `F = 1` admits such an inverse under weaker
conditions on the spectrum of `T`; see `LGTLean.Net.SchriefferWolff.SeparatedLevels`.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.factorDerivation` — the commutator with `T`.

## Main results

* `ManyBody.isClosedDerivation_factorDerivation` — it is a closed derivation.
* `ManyBody.exists_eq_mulSub_mul_self` — the operators bounded relative to `(T - c)^{1/2}`.
* `ManyBody.exists_isDomainConjugation_of_factor` — the transformation.
-/

open scoped InnerProductSpace

namespace ManyBody

section Algebra

variable {𝓑 : Type*} [NormedRing 𝓑] [NormedAlgebra ℂ 𝓑]

/-- The pairs `(S, Y)` with `S (R F) - (R F) S = (R F) Y F`. -/
def factorGraph (R F : 𝓑) : Submodule ℂ (relativeAlgebra R × relativeBimodule R) where
  carrier := {z | z.1.val.1 * (R * F) - R * F * z.1.val.1 = R * F * z.2.val.1 * F}
  zero_mem' := by
    change (0 : 𝓑) * (R * F) - R * F * 0 = R * F * 0 * F
    simp
  add_mem' {z w} hz hw := by
    change (z.1.val.1 + w.1.val.1) * (R * F) - R * F * (z.1.val.1 + w.1.val.1) =
      R * F * (z.2.val.1 + w.2.val.1) * F
    change z.1.val.1 * (R * F) - R * F * z.1.val.1 = R * F * z.2.val.1 * F at hz
    change w.1.val.1 * (R * F) - R * F * w.1.val.1 = R * F * w.2.val.1 * F at hw
    rw [mul_add _ z.2.val.1, add_mul _ _ F, ← hz, ← hw, add_mul, mul_add]
    abel
  smul_mem' a z hz := by
    change (a • z.1.val.1) * (R * F) - R * F * (a • z.1.val.1) = R * F * (a • z.2.val.1) * F
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← hz, smul_sub]

/-- **The commutator with `R⁻¹ F⁻¹`** as a derivation of the algebra of `R` with values in the
bimodule of `R`. -/
noncomputable def factorDerivation (R F : 𝓑) : relativeAlgebra R →ₗ.[ℂ] relativeBimodule R :=
  (factorGraph R F).toLinearPMap

variable {R F : 𝓑} (hc : Commute R F) (hl : IsLeftRegular (R * F)) (hr : IsRightRegular (R * F))
include hc hl hr

theorem mem_graph_factorDerivation {S : relativeAlgebra R} {X : relativeBimodule R} :
    (S, X) ∈ (factorDerivation R F).graph ↔
      S.val.1 * (R * F) - R * F * S.val.1 = R * F * X.val.1 * F := by
  rw [factorDerivation, Submodule.toLinearPMap_graph_eq _ ?_]
  · rfl
  · rintro ⟨S, X⟩ h (rfl : S = 0)
    change (0 : 𝓑) * (R * F) - R * F * 0 = R * F * X.val.1 * F at h
    rw [zero_mul, mul_zero, sub_zero, mul_assoc] at h
    have h1 : X.val.1 * F = 0 := hl (by simpa using h.symm)
    have h2 : X.val.1 = 0 := hr (by
      change X.val.1 * (R * F) = 0 * (R * F)
      rw [hc.eq, ← mul_assoc, h1, zero_mul, zero_mul])
    have h3 : X.val.2 = 0 := hr (by
      change X.val.2 * (R * F) = 0 * (R * F)
      rw [← mul_assoc, ← X.property, h2, mul_zero, zero_mul, zero_mul])
    exact Subtype.ext (Prod.ext h2 h3)

/-- **The commutator is a closed derivation.** -/
theorem isClosedDerivation_factorDerivation : IsClosedDerivation (factorDerivation R F) where
  isClosed := by
    have h : ((factorDerivation R F).graph : Set (relativeAlgebra R × relativeBimodule R)) =
        {z | z.1.val.1 * (R * F) - R * F * z.1.val.1 = R * F * z.2.val.1 * F} := by
      ext ⟨S, X⟩
      exact mem_graph_factorDerivation hc hl hr
    rw [LinearPMap.IsClosed, h]
    exact isClosed_eq (f := fun z : relativeAlgebra R × relativeBimodule R ↦
      z.1.val.1 * (R * F) - R * F * z.1.val.1) (g := fun z ↦ R * F * z.2.val.1 * F)
      (by fun_prop) (by fun_prop)
  one_mem := (mem_graph_factorDerivation hc hl hr).mpr (by
    change 1 * (R * F) - R * F * 1 = R * F * 0 * F
    simp)
  leibniz {a b x y} ha hb := by
    rw [mem_graph_factorDerivation hc hl hr] at *
    -- `σ F - F b = F Y F` for the second component `σ` of `b`
    have h1 : b.val.2.1 * F = F * b.val.1 + F * y.val.1 * F := by
      refine hl ?_
      change R * F * (b.val.2.1 * F) = R * F * (F * b.val.1 + F * y.val.1 * F)
      calc R * F * (b.val.2.1 * F) = F * (R * b.val.2.1) * F := by rw [hc.eq]; simp only [mul_assoc]
        _ = F * (b.val.1 * (R * F)) := by rw [b.property.1]; simp only [mul_assoc]
        _ = F * (R * F * b.val.1 + R * F * y.val.1 * F) := by rw [← hb, add_sub_cancel]
        _ = _ := by simp only [mul_add, ← mul_assoc, ← hc.eq]
    change a.val.1 * b.val.1 * (R * F) - R * F * (a.val.1 * b.val.1) =
      R * F * (x.val.1 * b.val.2.1 + a.val.1 * y.val.1) * F
    have h2 : a.val.1 * (R * F) = R * F * a.val.1 + R * F * x.val.1 * F := by
      rw [← ha, add_sub_cancel]
    have h3 : b.val.1 * (R * F) = R * F * b.val.1 + R * F * y.val.1 * F := by
      rw [← hb, add_sub_cancel]
    calc a.val.1 * b.val.1 * (R * F) - R * F * (a.val.1 * b.val.1)
        = a.val.1 * (R * F) * b.val.1 + a.val.1 * (R * F) * (y.val.1 * F) -
            R * F * (a.val.1 * b.val.1) := by rw [mul_assoc, h3]; noncomm_ring
      _ = R * F * x.val.1 * (F * b.val.1 + F * y.val.1 * F) + R * F * a.val.1 * y.val.1 * F := by
          rw [h2]; noncomm_ring
      _ = _ := by rw [← h1]; noncomm_ring

end Algebra

/-! ### Operators with a domain -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →ₗ.[ℂ] E} {c : ℂ}
  {R F : E →L[ℂ] E}

/-- If `R σ = U R` and `U (R F) - (R F) U = (R F) (U Y - K σ) F`, then `U` maps the domain of `T` to
itself and `U (T + V) x = (T + K') U x` there, with `V = Y F (T - c)` and `K' = K F (T - c)`. -/
theorem IsResolventAt.mem_graph_addOn_of_factor (hR : IsResolventAt T c (R * F))
    (hc : Commute R F) {U σ Y K : E →L[ℂ] E} (hσ : R * σ = U * R)
    (hU : U * (R * F) - R * F * U = R * F * (U * Y - K * σ) * F) {x y : E}
    (h : (x, y) ∈ (addOn T (mulSub T c (Y * F))).graph) :
    (U x, U y) ∈ (addOn T (mulSub T c (K * F))).graph := by
  have hRi : Function.Injective R := fun a b hab ↦ hR.injective (by
    rw [hc.eq]
    exact congrArg F hab)
  obtain ⟨hx, rfl⟩ := ManyBody.mem_graph_addOn.mp h
  set w := T ⟨x, hx⟩ - c • x with hw
  have hxw : R (F w) = x := hR.apply_sub ⟨x, hx⟩
  obtain ⟨u, hu⟩ : ∃ u, u = U w + (U (Y (F w)) - K (σ (F w))) := ⟨_, rfl⟩
  have h1 : U x = R (F u) := by
    have h2 := congrArg (fun A : E →L[ℂ] E ↦ A w) hU
    change U (R (F w)) - R (F (U w)) = R (F (U (Y (F w)) - K (σ (F w)))) at h2
    rw [← hxw, hu, map_add, map_add, ← h2, add_sub_cancel]
  have h2 : σ (F w) = F u := hRi (by
    rw [← h1, ← hxw]
    exact congrArg (fun A : E →L[ℂ] E ↦ A (F w)) hσ)
  have h3 : U x ∈ T.domain := h1 ▸ hR.mem_domain u
  have h4 : T ⟨U x, h3⟩ - c • U x = u := by
    have h5 := hR.sub_apply u (hR.mem_domain _)
    have h6 : (⟨U x, h3⟩ : T.domain) = ⟨(R * F) u, hR.mem_domain _⟩ := Subtype.ext h1
    rw [h6, h1]
    exact h5
  refine ManyBody.mem_graph_addOn.mpr ⟨h3, ?_⟩
  rw [mulSub_apply, mulSub_apply, h4, eq_add_of_sub_eq h4]
  change u + c • U x + K (F u) = U (T ⟨x, hx⟩ + Y (F w))
  rw [show T ⟨x, hx⟩ = w + c • x by rw [hw, sub_add_cancel], ← h2, hu, map_add, map_add, map_smul]
  abel

end Domain

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} {c : ℝ} {R F : E →L[ℂ] E}

/-- `⟨V x, y⟩ = ⟨x, V y⟩` for `V = Y F (T - c)` with a symmetric pair `(Y, Y*)` of the bimodule
of `R`, where `R F = (T - c)⁻¹` with commuting self-adjoint `R` and `F`. -/
theorem mulSub_mul_symm (hR : IsResolventAt T c (R * F)) (hc : Commute R F) (hRs : star R = R)
    (hFs : star F = F) {X : relativeBimodule R} (hX : X ∈ symmetricRelative R) (x y : T.domain) :
    ⟪mulSub T c (X.val.1 * F) x, y⟫_ℂ = ⟪(x : E), mulSub T c (X.val.1 * F) y⟫_ℂ := by
  have h1 : R * F * (X.val.1 * F) = F * X.val.2 * (R * F) := by
    rw [show R * F * (X.val.1 * F) = F * (R * X.val.1) * F by rw [hc.eq]; simp only [mul_assoc],
      X.property]
    simp only [mul_assoc]
  have h2 : star (X.val.1 * F) = F * X.val.2 := by
    rw [star_mul, hFs, show star X.val.1 = X.val.2 from hX]
  exact mulSub_symm hR (by rw [star_mul, hRs, hFs, hc.eq])
    (X := ⟨(X.val.1 * F, F * X.val.2), h1⟩) h2 x y

/-- **A symmetric operator bounded relative to the square root as an element of the bimodule.** Let
`(T - c)⁻¹ = R²` with a self-adjoint `R`. A symmetric `V` on the domain of `T` with
`‖V x‖ ≤ v ‖R (T - c) x‖` is `V = Y R (T - c)` for a symmetric pair `(Y, Y*)` of the bimodule of `R`
of norm at most `v`. -/
theorem exists_eq_mulSub_mul_self (hR : IsResolventAt T c (R * R)) (hRs : star R = R)
    {V : T.domain →ₗ[ℂ] E} (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {v : ℝ}
    (hv : 0 ≤ v) (hV : ∀ x : T.domain, ‖V x‖ ≤ v * ‖R (T x - (c : ℂ) • (x : E))‖) :
    ∃ X ∈ symmetricRelative R, mulSub T c (X.val.1 * R) = V ∧ ‖X‖ ≤ v := by
  have hRa : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y ↦ by
    conv_lhs => rw [← hRs, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hd : DenseRange R := by
    have h1 : R.rangeᗮ = ⊥ := by
      rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, hRs]
      exact LinearMap.ker_eq_bot.mpr fun x y hxy ↦ hR.injective (congrArg R hxy)
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      ((Submodule.topologicalClosure_eq_top_iff).mpr h1)
  set W : E →ₗ[ℂ] E := V ∘ₗ (R * R).toLinearMap.codRestrict T.domain hR.mem_domain with hW
  have hWa : ∀ x, W x = V ⟨(R * R) x, hR.mem_domain x⟩ := fun _ ↦ rfl
  have hWn : ∀ x, ‖W x‖ ≤ v * ‖R.toLinearMap x‖ := fun x ↦ (hV _).trans_eq
    (congrArg (fun z ↦ v * ‖R z‖) (hR.sub_apply x (hR.mem_domain x)))
  set Y : E →L[ℂ] E := W.extendOfNorm R.toLinearMap with hY
  have hYR : ∀ x, Y (R x) = W x := fun x ↦ LinearMap.extendOfNorm_eq hd ⟨v, hWn⟩ x
  have hYn : ‖Y‖ ≤ v := ContinuousLinearMap.opNorm_le_bound _ hv
    (LinearMap.norm_extendOfNorm_apply_le hd v hWn)
  have hsy : ∀ x y, ⟪R (Y x), y⟫_ℂ = ⟪x, R (Y y)⟫_ℂ := by
    refine fun x y ↦ hd.induction_on₂ (p := fun x y ↦ ⟪R (Y x), y⟫_ℂ = ⟪x, R (Y y)⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b ↦ ?_) x y
    rw [hYR, hYR, hRa, ← hRa (R a)]
    exact hs ⟨(R * R) a, hR.mem_domain a⟩ ⟨(R * R) b, hR.mem_domain b⟩
  refine ⟨⟨(Y, star Y), ?_⟩, rfl, LinearMap.ext fun x ↦ ?_,
    max_le hYn ((norm_star Y).trans_le hYn)⟩
  · refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    change ⟪y, R (Y x)⟫_ℂ = ⟪y, (star Y) (R x)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ← hsy, hRa]
  · rw [mulSub_apply]
    change Y (R _) = _
    rw [hYR, hWa]
    exact congrArg V (Subtype.ext (hR.apply_sub x))

/-- **The transformation for a factorized resolvent.** Let `R F = (T - c)⁻¹` for a self-adjoint `T`
and a real `c`, with commuting self-adjoint `R` and `F`. Let `𝒟` be a contraction of the bimodule of
`R` that preserves the symmetric elements, and `L` a bounded linear map from the bimodule to the
algebra of `R` that maps the symmetric elements to the skew-symmetric ones and satisfies
`[T, L X] = X - 𝒟 X`, that is, `(L X) (R F) - (R F) (L X) = (R F) (X - 𝒟 X) F`. If
`‖X - 𝒟 X‖ ≤ q ‖X‖`, `‖L X‖ ≤ ℓ ‖X‖` and `θ = 5 (1 + q) ℓ ‖X‖ ≤ 1` for a symmetric `X`, there is `Z`
with `e^S (T + X) e^{-S} = T + 𝒟 Z` for `S = L Z`, where `𝒟 Z` is symmetric, `‖S‖ ≤ 2 ℓ ‖X‖`,
`‖𝒟 Z‖ ≤ 2 ‖X‖` and
`‖𝒟 Z - 𝒟 X‖ ≤ 2 ‖X‖ θ`. The symmetric elements must be perturbations of `T` with a self-adjoint
sum. -/
theorem exists_isDomainConjugation_of_factor (hR : IsResolventAt T c (R * F)) (hc : Commute R F)
    (hRs : star R = R) (hFs : star F = F)
    (hsa : ∀ X ∈ symmetricRelative R, IsSelfAdjoint (addOn T (mulSub T c (X.val.1 * F))))
    {𝒟 : relativeBimodule R →L[ℂ] relativeBimodule R}
    {L : relativeBimodule R →L[ℂ] relativeAlgebra R}
    (h : ∀ X, (L X).val.1 * (R * F) - R * F * (L X).val.1 = R * F * (X - 𝒟 X).val.1 * F)
    (h𝒟s : ∀ X ∈ symmetricRelative R, 𝒟 X ∈ symmetricRelative R)
    (hLs : ∀ X ∈ symmetricRelative R, L X ∈ skewRelative R) {q ℓ : ℝ} (hq1 : 1 ≤ q)
    (hℓ0 : 0 ≤ ℓ) (hq : ∀ X, ‖X - 𝒟 X‖ ≤ q * ‖X‖) (hℓ : ∀ X, ‖L X‖ ≤ ℓ * ‖X‖)
    (hd : ∀ X, ‖𝒟 X‖ ≤ ‖X‖) {X : relativeBimodule R} (hX : X ∈ symmetricRelative R)
    (hθ : 5 * (1 + q) * ℓ * ‖X‖ ≤ 1) :
    ∃ Z, IsDomainConjugation T (mulSub T c (X.val.1 * F)) (L Z).val.1
        (mulSub T c ((𝒟 Z).val.1 * F)) ∧ 𝒟 Z ∈ symmetricRelative R ∧
      ‖L Z‖ ≤ 2 * ℓ * ‖X‖ ∧ ‖𝒟 Z‖ ≤ 2 * ‖X‖ ∧
      ‖𝒟 Z - 𝒟 X‖ ≤ 2 * ‖X‖ * (5 * (1 + q) * ℓ * ‖X‖) := by
  have hs : star (R * F) = R * F := by rw [star_mul, hRs, hFs, hc.eq]
  have hl : IsLeftRegular (R * F) := fun A B hAB ↦ ContinuousLinearMap.ext fun x ↦
    hR.injective (congrArg (fun C : E →L[ℂ] E ↦ C x) hAB)
  have hr : IsRightRegular (R * F) := fun A B hAB ↦ star_injective (hl (by
    have h1 := congrArg star hAB
    change star (A * (R * F)) = star (B * (R * F)) at h1
    rwa [star_mul A, star_mul B, hs] at h1))
  set P : BlockSplitting (factorDerivation R F) :=
    ⟨𝒟, L, fun X ↦ (mem_graph_factorDerivation hc hl hr).mpr (h X)⟩ with hP
  obtain ⟨Z, h1, h2, h3, h4, h5, -, h6⟩ := P.exists_transformation
    (isClosedDerivation_factorDerivation hc hl hr) ⟨hq1, hℓ0, hq, hℓ⟩ hθ (d := 1) zero_le_one
    (fun Y ↦ by rw [one_mul]; exact hd Y) (I := skewRelative R)
    (fun S hS Y hY ↦ bimoduleLie_mem_symmetricRelative hS hY) h𝒟s hLs isClosed_symmetricRelative hX
  change L Z ∈ _ at h1
  change 𝒟 Z ∈ _ at h2
  change ‖L Z‖ ≤ _ at h3
  change ‖𝒟 Z‖ ≤ _ at h4
  change ‖𝒟 Z - 𝒟 X‖ ≤ _ at h5
  rw [mem_graph_factorDerivation hc hl hr] at h6
  change (NormedSpace.exp (L Z)).val.1 * (R * F) - R * F * (NormedSpace.exp (L Z)).val.1 =
    R * F * ((NormedSpace.exp (L Z)).val.1 * X.val.1 -
      (𝒟 Z).val.1 * (NormedSpace.exp (L Z)).val.2.1) * F at h6
  have hg : ∀ {x y}, (x, y) ∈ (addOn T (mulSub T c (X.val.1 * F))).graph →
      (NormedSpace.exp (L Z).val.1 x, NormedSpace.exp (L Z).val.1 y) ∈
        (addOn T (mulSub T c ((𝒟 Z).val.1 * F))).graph := fun {x y} hxy ↦ by
    have h7 := hR.mem_graph_addOn_of_factor hc (NormedSpace.exp (L Z)).property.1 h6 hxy
    rwa [relativeAlgebra.exp_val] at h7
  have hU : star (NormedSpace.exp (L Z).val.1) * NormedSpace.exp (L Z).val.1 = 1 :=
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    Unitary.star_mul_self_of_mem (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h1.1)
  have hUx : ∀ x, star (NormedSpace.exp (L Z).val.1) (NormedSpace.exp (L Z).val.1 x) = x :=
    fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hU
  refine ⟨Z, ⟨h1.1, fun {x y} ↦ ⟨hg, fun hxy ↦ ?_⟩, mulSub_mul_symm hR hc hRs hFs h2,
    hsa X hX, hsa _ h2⟩, h2, h3,
    h4.trans_eq (by rw [mul_one]), h5.trans_eq (by rw [mul_one])⟩
  rw [(hsa X hX).mem_graph_iff_inner]
  intro a b hab
  have h8 := (hsa _ h2).mem_graph_iff_inner.mp hxy _ _ (hg hab)
  rwa [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hUx, hUx] at h8

end Hilbert

end ManyBody
