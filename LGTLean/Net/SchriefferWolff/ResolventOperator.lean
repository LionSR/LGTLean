/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.DomainConjugation
import LGTLean.Net.SchriefferWolff.ResolventBimodule

/-!
# The Schrieffer–Wolff transformation from a solution that is bounded on the space

Let `T` be a self-adjoint operator with a domain and `c` a real point of its resolvent set, with
`R = (T - c)⁻¹` (`ManyBody.IsResolventAt`). A symmetric operator `V` on the domain with
`‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖` is `V = Y (T - c)` with a bounded `Y = V R`, and `Y* = R V` on the
domain, so that `(Y, Y*)` is a symmetric element of the bimodule
`ManyBody.relativeBimodule R` of norm at most `a ‖R‖ + b` (`ManyBody.exists_eq_mulSub`).

`ManyBody.exists_isDomainConjugation` transfers the abstract theorem to `T`. Its input is a block
projection `𝒟` and a linear map `L₀` from the bimodule to the bounded operators with
`(L₀ X) R - R (L₀ X) = R (X - 𝒟 X) R`, that is, `[L₀ X, T] = X - 𝒟 X`. A bound of `L₀ X` as an
operator on the space suffices; that `e^S` preserves the domain is part of the conclusion. The two
instances are `LGTLean.Net.SchriefferWolff.HalfLines` and `LGTLean.Net.SchriefferWolff.Clusters`.

The file states no gauge theory and belongs in QICLean. The statement is not in the sources of
`LGTLean.Net.SchriefferWolff.Splitting`, which treat matrices.

## Main definitions

* `ManyBody.IsResolventAt` — `R = (T - c)⁻¹`.
* `ManyBody.mulSub` — the operator `Y (T - c)` on the domain.

## Main results

* `ManyBody.exists_isResolventAt` — the resolvent at a point of a gap.
* `ManyBody.exists_eq_mulSub` — a symmetric relatively bounded operator is in the bimodule.
* `ManyBody.exists_isDomainConjugation` — the transformation.
-/

open scoped InnerProductSpace

namespace ManyBody

/-! ### The resolvent -/

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`R = (T - c)⁻¹`**: the bounded operator `R` is the inverse of `T - c`. -/
structure IsResolventAt (T : E →ₗ.[ℂ] E) (c : ℂ) (R : E →L[ℂ] E) : Prop where
  /-- `(T - c) R x = x`. -/
  mem_graph (x : E) : (R x, x + c • R x) ∈ T.graph
  /-- `R (T - c) x = x` on the domain. -/
  apply_eq {x y : E} (h : (x, y) ∈ T.graph) : R (y - c • x) = x

variable {T : E →ₗ.[ℂ] E} {c : ℂ} {R : E →L[ℂ] E}

theorem IsResolventAt.mem_domain (hR : IsResolventAt T c R) (x : E) : R x ∈ T.domain :=
  LinearPMap.mem_domain_of_mem_graph (hR.mem_graph x)

theorem IsResolventAt.apply_sub (hR : IsResolventAt T c R) (x : T.domain) :
    R (T x - c • (x : E)) = x := hR.apply_eq (T.mem_graph x)

theorem IsResolventAt.sub_apply (hR : IsResolventAt T c R) (x : E) (h : R x ∈ T.domain) :
    T ⟨R x, h⟩ - c • R x = x :=
  sub_eq_of_eq_add (T.mem_graph_snd_inj (T.mem_graph ⟨R x, h⟩) (hR.mem_graph x) rfl)

theorem IsResolventAt.injective (hR : IsResolventAt T c R) : Function.Injective R := fun x y h ↦ by
  have h1 := T.mem_graph_snd_inj (hR.mem_graph x) (hR.mem_graph y) h
  rwa [h, add_left_inj] at h1

/-- The resolvent commutes with an operator that commutes with `T`. -/
theorem IsResolventAt.commute (hR : IsResolventAt T c R) {p : E →L[ℂ] E}
    (hp : ∀ {x y}, (x, y) ∈ T.graph → (p x, p y) ∈ T.graph) : Commute p R :=
  ContinuousLinearMap.ext fun w ↦ by
    have h1 := hp (hR.mem_graph w)
    rw [map_add, map_smul] at h1
    have h2 := hR.apply_eq h1
    rw [add_sub_cancel_right] at h2
    exact h2.symm

/-- The operator `Y (T - c)` on the domain, for a bounded `Y`. -/
def mulSub (T : E →ₗ.[ℂ] E) (c : ℂ) (Y : E →L[ℂ] E) : T.domain →ₗ[ℂ] E :=
  Y.toLinearMap ∘ₗ (T.toFun - c • T.domain.subtype)

theorem mulSub_apply (Y : E →L[ℂ] E) (x : T.domain) :
    mulSub T c Y x = Y (T x - c • (x : E)) := rfl

theorem norm_mulSub_le (Y : E →L[ℂ] E) (x : T.domain) :
    ‖mulSub T c Y x‖ ≤ ‖Y‖ * ‖T x - c • (x : E)‖ := Y.le_opNorm _

/-- If `R σ = U R` and `U (1 + Y) = (1 + K) σ`, then `U` maps the domain of `T` to itself and
`U (T + V) x = (T + K') U x` there, with `V = Y (T - c)` and `K' = K (T - c)`. -/
theorem IsResolventAt.mem_graph_addOn (hR : IsResolventAt T c R) {U σ Y K : E →L[ℂ] E}
    (hσ : R * σ = U * R) (hU : U * (1 + Y) = (1 + K) * σ) {x y : E}
    (h : (x, y) ∈ (addOn T (mulSub T c Y)).graph) :
    (U x, U y) ∈ (addOn T (mulSub T c K)).graph := by
  obtain ⟨hx, rfl⟩ := ManyBody.mem_graph_addOn.mp h
  set w := T ⟨x, hx⟩ - c • x with hw
  have h1 : U (w + Y w) = σ w + K (σ w) := congrArg (fun A : E →L[ℂ] E ↦ A w) hU
  have h2 : U x = R (σ w) := by
    have h3 : R (σ w) = U (R w) := congrArg (fun A : E →L[ℂ] E ↦ A w) hσ
    rw [h3, hw, hR.apply_sub ⟨x, hx⟩]
  have h3 : U x ∈ T.domain := h2 ▸ hR.mem_domain _
  have h4 : T ⟨U x, h3⟩ - c • U x = σ w := by
    have h5 := hR.sub_apply (σ w) (hR.mem_domain _)
    have h6 : (⟨U x, h3⟩ : T.domain) = ⟨R (σ w), hR.mem_domain _⟩ := Subtype.ext h2
    rw [h6, h2]
    exact h5
  refine ManyBody.mem_graph_addOn.mpr ⟨h3, ?_⟩
  rw [mulSub_apply, mulSub_apply, h4, eq_add_of_sub_eq h4]
  change _ = U (T ⟨x, hx⟩ + Y w)
  rw [show T ⟨x, hx⟩ = w + c • x by rw [hw, sub_add_cancel], add_right_comm w, map_add, h1,
    map_smul]
  abel

end Banach

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} {c : ℝ} {R : E →L[ℂ] E}

/-- **The resolvent in a gap**: a self-adjoint `T` with `‖(T - c) x‖ ≥ m ‖x‖` has the self-adjoint
resolvent `(T - c)⁻¹` of norm at most `1 / m`. -/
theorem exists_isResolventAt (hT : IsSelfAdjoint T) {m : ℝ} (hm : 0 < m)
    (h : ∀ x : T.domain, m * ‖(x : E)‖ ≤ ‖T x - (c : ℂ) • (x : E)‖) :
    ∃ R : E →L[ℂ] E, IsResolventAt T c R ∧ star R = R ∧ ‖R‖ ≤ m⁻¹ := by
  have h0 : IsSpectralSeparation T 0 c 0 m := by
    refine ⟨fun _ ↦ ?_, fun _ hx ↦ ?_, fun {x y} hxy _ ↦ ?_⟩
    · exact T.graph.zero_mem
    · rw [zero_apply] at hx
      rename_i x y hxy
      subst hx
      rw [T.mem_graph_snd_inj hxy T.graph.zero_mem rfl]
      simp
    · obtain ⟨w, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxy
      rw [zero_add]
      exact h w
  have hp : IsStarProjection (0 : E →L[ℂ] E) := .zero _
  have hm' : 0 < 0 + m := by rwa [zero_add]
  obtain ⟨R, hn, hR⟩ := h0.exists_resolvent hT hp hm'
  have h1 : ∀ {x y}, (x, y) ∈ T.graph → R y = x - (0 : E →L[ℂ] E) x + (c : ℂ) • R x :=
    (h0.apply_resolvent hp hm' hR).2
  have h2 : ∀ x, (R x, x + (c : ℂ) • R x) ∈ T.graph := fun x ↦ by simpa using (hR x).2
  refine ⟨R, ⟨h2, fun {x y} hxy ↦ ?_⟩, ?_, by rwa [zero_add] at hn⟩
  · rw [map_sub, h1 hxy, map_smul, zero_apply, sub_zero, add_sub_cancel_right]
  · refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h3 := hT.mem_graph_iff_inner.mp (h2 x) _ _ (h2 y)
    rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, add_left_inj] at h3
    exact h3.symm

variable (hR : IsResolventAt T c R) (hRs : star R = R)

include hR hRs in
/-- `⟨Y (T - c) x, y⟩ = ⟨x, Y (T - c) y⟩` for a symmetric pair `(Y, Y*)`. -/
theorem mulSub_symm {X : relativeBimodule R} (hX : X ∈ symmetricRelative R) (x y : T.domain) :
    ⟪mulSub T c X.val.1 x, y⟫_ℂ = ⟪(x : E), mulSub T c X.val.1 y⟫_ℂ := by
  have hR' : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y ↦ by
    conv_lhs => rw [← hRs, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have h1 : ∀ w, R (X.val.1 w) = X.val.2 (R w) :=
    fun w ↦ congrArg (fun A : E →L[ℂ] E ↦ A w) X.property
  have h2 : ∀ x y, ⟪X.val.2 x, y⟫_ℂ = ⟪x, X.val.1 y⟫_ℂ := fun x y ↦ by
    rw [← show star X.val.1 = X.val.2 from hX, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [mulSub_apply, mulSub_apply]
  conv_lhs => rw [← hR.apply_sub y]
  conv_rhs => rw [← hR.apply_sub x]
  rw [← hR', h1, h2, hR']

include hR hRs in
/-- **A symmetric relatively bounded operator as an element of the bimodule**, `(V R, (V R)*)`. -/
theorem exists_eq_mulSub {V : T.domain →ₗ[ℂ] E}
    (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖) (hρ : ‖R‖ ≤ ρ) :
    ∃ X ∈ symmetricRelative R, mulSub T c X.val.1 = V ∧ ‖X‖ ≤ a * ρ + b := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  set Y : E →L[ℂ] E := LinearMap.mkContinuous
    (V ∘ₗ R.toLinearMap.codRestrict T.domain hR.mem_domain) (a * ρ + b) fun x ↦ by
      refine (hV ⟨R x, hR.mem_domain x⟩).trans ?_
      rw [hR.sub_apply, add_mul, mul_assoc]
      gcongr
      exact (R.le_opNorm x).trans (by gcongr) with hY
  have hYn : ‖Y‖ ≤ a * ρ + b := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hYa : ∀ x, Y x = V ⟨R x, hR.mem_domain x⟩ := fun _ ↦ rfl
  have hR' : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y ↦ by
    conv_lhs => rw [← hRs, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  refine ⟨⟨(Y, star Y), ?_⟩, rfl, LinearMap.ext fun x ↦ ?_, max_le hYn ((norm_star Y).trans_le hYn)⟩
  · refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    change ⟪y, R (Y x)⟫_ℂ = ⟪y, (star Y) (R x)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ← hR', hYa,
      hYa]
    exact (hs ⟨R y, _⟩ ⟨R x, _⟩).symm
  · rw [mulSub_apply]
    exact congrArg V (Subtype.ext (hR.apply_sub x))

include hR hRs in
/-- **The transformation from a solution that is bounded on the space.** Let `R = (T - c)⁻¹` for a
self-adjoint `T` and a real `c`, and let `𝒟` and `L₀` be bounded linear maps of the bimodule with
`(L₀ X) R - R (L₀ X) = R (X - 𝒟 X) R`, `‖X - 𝒟 X‖ ≤ q ‖X‖`, `‖L₀ X‖ ≤ ℓ₀ ‖X‖` and `‖𝒟 X‖ ≤ ‖X‖`,
such that `𝒟` preserves the symmetric elements and `L₀` maps them to antihermitian operators. If
`θ = 5 (1 + q) (ℓ₀ + q) ‖X‖ ≤ 1` for a symmetric `X`, there is `Z` with
`e^S (T + X) e^{-S} = T + 𝒟 Z` for `S = L₀ Z`, `‖S‖ ≤ 2 (ℓ₀ + q) ‖X‖`, `‖𝒟 Z‖ ≤ 2 ‖X‖` and
`‖𝒟 Z - 𝒟 X‖ ≤ 2 ‖X‖ θ`. -/
theorem exists_isDomainConjugation (hT : IsSelfAdjoint T)
    {𝒟 : relativeBimodule R →L[ℂ] relativeBimodule R} {L₀ : relativeBimodule R →L[ℂ] (E →L[ℂ] E)}
    (h : ∀ X, L₀ X * R - R * L₀ X = R * (X - 𝒟 X).val.1)
    (h𝒟s : ∀ X ∈ symmetricRelative R, 𝒟 X ∈ symmetricRelative R)
    (hLs : ∀ X ∈ symmetricRelative R, star (L₀ X) = -L₀ X) {q ℓ₀ : ℝ} (hq1 : 1 ≤ q)
    (hℓ0 : 0 ≤ ℓ₀) (hq : ∀ X, ‖X - 𝒟 X‖ ≤ q * ‖X‖) (hℓ : ∀ X, ‖L₀ X‖ ≤ ℓ₀ * ‖X‖)
    (hd : ∀ X, ‖𝒟 X‖ ≤ ‖X‖) {X : relativeBimodule R} (hX : X ∈ symmetricRelative R)
    (hθ : 5 * (1 + q) * (ℓ₀ + q) * ‖X‖ ≤ 1) :
    ∃ Z, IsDomainConjugation T (mulSub T c X.val.1) (L₀ Z) (mulSub T c (𝒟 Z).val.1) ∧
      ‖L₀ Z‖ ≤ 2 * (ℓ₀ + q) * ‖X‖ ∧ ‖𝒟 Z‖ ≤ 2 * ‖X‖ ∧
      ‖𝒟 Z - 𝒟 X‖ ≤ 2 * ‖X‖ * (5 * (1 + q) * (ℓ₀ + q) * ‖X‖) := by
  obtain ⟨Z, h1, h2, h3, h4, h5, -, h6⟩ :=
    (BlockSplitting.ofResolvent 𝒟 L₀ h).exists_bimodule_transformation
      (BlockSplitting.hasBounds_ofResolvent 𝒟 L₀ h hq1 hℓ0 hq hℓ) hθ (d := 1) zero_le_one
      (fun Y ↦ by rw [one_mul]; exact hd Y) (I := skewRelative R)
      (fun S hS Y hY ↦ bimoduleLie_mem_symmetricRelative hS hY) h𝒟s
      (fun Y hY ↦ prim_ofResolvent_mem_skewRelative h h𝒟s hLs hY) isClosed_symmetricRelative hX
  set S := (BlockSplitting.ofResolvent 𝒟 L₀ h).prim Z with hS
  have hS1 : S.val.1 = L₀ Z := rfl
  have hn : ‖L₀ Z‖ ≤ ‖S‖ := norm_fst_le S.val
  have h7 := exp_neg_smul_eq h6
  have he : (NormedSpace.exp S).val.1 = NormedSpace.exp (L₀ Z) := by
    rw [relativeAlgebra.exp_val, hS1]
  have he' : (NormedSpace.exp (-S)).val.1 = NormedSpace.exp (-L₀ Z) := by
    rw [relativeAlgebra.exp_val, ← hS1]
    rfl
  have hinv : ∀ x, NormedSpace.exp (-L₀ Z) (NormedSpace.exp (L₀ Z) x) = x := fun x ↦ by
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [← mul_apply_eq_comp, ← NormedSpace.exp_add_of_commute
      (Commute.neg_left (Commute.refl _)), neg_add_cancel, NormedSpace.exp_zero, one_apply_eq_self]
  have hsmall : 10 * ‖X‖ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X)) hθ
    nlinarith
  have hbound : ∀ (Y : relativeBimodule R) (x : T.domain),
      ‖mulSub T c Y.val.1 x‖ ≤ 0 * ‖(x : E)‖ + ‖Y‖ * ‖T x - (c : ℂ) • (x : E)‖ := fun Y x ↦ by
    rw [zero_mul, zero_add]
    exact (norm_mulSub_le _ x).trans (by gcongr; exact norm_fst_le Y.val)
  have h4' : ‖𝒟 Z‖ ≤ 2 * ‖X‖ := h4.trans_eq (by rw [mul_one])
  refine ⟨Z, ⟨h1.1, fun {x y} ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩, mulSub_symm hR hRs h2, ?_, ?_⟩,
    hn.trans h3, h4', h5.trans_eq (by rw [mul_one])⟩
  · have h8 := hR.mem_graph_addOn (NormedSpace.exp S).property.1 (fst_eq_of_smul_eq h6) hxy
    rwa [he] at h8
  · have h8 := hR.mem_graph_addOn (NormedSpace.exp (-S)).property.1 (fst_eq_of_smul_eq h7) hxy
    rwa [he', hinv, hinv] at h8
  · exact isSelfAdjoint_addOn_of_sub hT (mulSub_symm hR hRs hX) (norm_nonneg X)
      (by linarith [norm_nonneg X]) (hbound X)
  · exact isSelfAdjoint_addOn_of_sub hT (mulSub_symm hR hRs h2) (norm_nonneg _)
      (by linarith [norm_nonneg X]) (hbound (𝒟 Z))

end Hilbert

end ManyBody
