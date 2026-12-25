/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Integral.Average
import LGTLean.Realization.CompactLieAlgebra
import LGTLean.Realization.GroupDisplacement
import LGTLean.Realization.LinkGap

/-!
# Every compact connected gauge group has a link gap

Let `D` be a continuous unitary representation of a compact group `G` and `E² = Σ_a E_a²` the
electric energy of a link for any generators with `tr(T_a T_b) = δ_{ab}/2`. Then:

* the nonzero eigenvalues of `E²` are bounded below by a positive number, for every compact group
  (`LGT.RepFunctions.exists_pos_le_casimir_eigenvalue`);
* **`E²` has a gap above the constants if and only if only the constants have no electric energy**
  (`LGT.RepFunctions.exists_hasLinkGap_iff`), which fails when `D(G)` has
  more than one component;
* **for a connected group there is a gap** (`LGT.RepFunctions.exists_hasLinkGap`).

So the strong-coupling theorems of `LGTLean/Models/YangMills/StrongCoupling.lean` apply to every
compact connected group. The proof gives no value of the gap; for the classical groups see
`UnitaryGap.lean`, `SpecialUnitaryGap.lean`, `SpecialOrthogonalGap.lean` and
`CompactSymplecticGap.lean` in `LGTLean/Realization/`.

The proof uses neither highest weights nor the compactness of the resolvent of a Laplacian. The
translation of a wave function by a one-parameter group is estimated by its electric energy, and an
open subgroup `H` satisfies `‖L_h f - f‖² ≤ R² ⟨f, E² f⟩` for all `f`
(`LGTLean/Realization/GroupDisplacement.lean`). If `E² f = t f` with `t ≠ 0`, the average of
`⟨f, L_h f⟩` over `H` vanishes, and so `2 ‖f‖² ≤ R² t ‖f‖²`.

## Main results

* `LGT.RepFunctions.exists_pos_le_casimir_eigenvalue`
* `LGT.RepFunctions.exists_hasLinkGap_iff`
* `LGT.RepFunctions.exists_hasLinkGap`
-/

open Matrix ManyBody MeasureTheory Filter Topology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

/-- The electric energy commutes with the inversion of the group. -/
theorem casimir_inversion [DecidableEq ι] (hT : IsColourBasis T) (f : Space D) :
    casimir T (inversion D f) = inversion D (casimir T f) := by
  conv_lhs => rw [← sum_rightGen_mul_self hT]
  rw [casimir_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_apply_eq_comp, rightGen_apply, rightGen_apply, inversion_inversion,
    inversion_inversion]

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-! ### The motion of a wave function under translations -/

-- The topology on wave functions in this proof is that of the norm of `L²(G)`.
attribute [-instance] instTopologicalSpaceSubtype instUniformSpaceSubtype in
open scoped Matrix.Norms.L2Operator in
/-- The bounds `exists_openSubgroup_haarInner_le`, `eventually_haarInner_le` and
`exists_haarInner_le_mul` on the motion of a wave function under translations. -/
private theorem haarInner_translate_le [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) :
    (∃ (H : Subgroup G) (R : ℝ), IsOpen (H : Set G) ∧ 0 < R ∧
      (∀ X γ, IsOneParameter D X γ → ∀ s, γ s ∈ H) ∧ ∀ g ∈ H, ∀ f : Space D,
        (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
          R ^ 2 * (haarInner μ hD hU f (casimir T f)).re) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∀ f : Space D,
      (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
        ε ^ 2 * (haarInner μ hD hU f (casimir T f)).re) ∧
    ∃ C > 0, ∃ δ > 0, ∀ g, ‖D g - 1‖ < δ → ∀ f : Space D,
      (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
        (C * ‖D g - 1‖) ^ 2 * (haarInner μ hD hU f (casimir T f)).re := by
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  have hnorm : ∀ f : Space D, ‖f‖ ^ 2 = (haarInner μ hD hU f f).re := fun f ↦
    (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  set q : Space D → ℝ := fun f ↦ √(haarInner μ hD hU f (casimir T f)).re with hq
  have hq0 : ∀ f, 0 ≤ q f := fun f ↦ Real.sqrt_nonneg _
  have hq2 : ∀ f, q f ^ 2 = (haarInner μ hD hU f (casimir T f)).re := fun f ↦
    Real.sq_sqrt (haarInner_casimir_nonneg μ hD hU hTh f)
  have hL : ∀ g (f : Space D), ‖leftHom D g f‖ = ‖f‖ := fun g f ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm, hnorm, haarInner_leftHom]
  -- the electric fields of the generators
  have hE : ∀ a f, ‖leftGen D (T a) f‖ ≤ q f := fun a f ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (hq0 f) two_ne_zero).1 ?_
    rw [hq2, haarInner_casimir μ hD hU hTh, Complex.re_sum, hnorm]
    exact Finset.single_le_sum (f := fun a ↦
      (haarInner μ hD hU (leftGen D (T a) f) (leftGen D (T a) f)).re)
      (fun a _ ↦ haarInner_self_nonneg μ hD hU _) (Finset.mem_univ a)
  open scoped Matrix.Norms.L2Operator in
  let τ : ι → Matrix n n ℂ →L[ℂ] ℂ := fun a ↦ LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (T a).val)
  open scoped Matrix.Norms.L2Operator in
  set K : ℝ := ∑ a, 2 * ‖τ a‖ with hK
  have hK0 : 0 ≤ K := by
    open scoped Matrix.Norms.L2Operator in
    exact Finset.sum_nonneg fun a _ ↦ by positivity
  open scoped Matrix.Norms.L2Operator in
  have hX : ∀ (X : lieAlgebra D) f, ‖leftGen D X f‖ ≤ K * ‖X.val‖ * q f := fun X f ↦ by
    have h1 : leftGen D X f = ∑ a, (2 * (X.val * (T a).val).trace) • leftGen D (T a) f := by
      conv_lhs => rw [hT.eq_sum X, ← leftGenₗ_apply, map_sum, LinearMap.sum_apply]
      simp
    rw [h1, hK, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [norm_smul, norm_mul, Complex.norm_ofNat]
    refine mul_le_mul ?_ (hE a f) (norm_nonneg _) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((τ a).le_opNorm X.val) zero_le_two
  have hflow : ∀ X γ, IsOneParameter D X γ → ∀ s : ℝ,
      γ s ∈ smallMotions (leftHom D) q (K * |s| * ‖X‖) := fun X γ h s f ↦ by
    have hc := h.isFlowGenerator_leftHom h.mem_lieAlgebra f
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := K * ‖X‖ * q f)
      (fun t _ ↦ (hc.hasDerivAt t).hasDerivWithinAt) (fun t _ ↦ by
        rw [hL, LinearMap.smul_apply, norm_smul, Complex.norm_I, one_mul]
        exact hX ⟨X, h.mem_lieAlgebra⟩ f) convex_univ (Set.mem_univ 0) (Set.mem_univ s)
    simp only [sub_zero, Real.norm_eq_abs] at h1
    rw [show leftHom D (γ 0) = 1 from h.leftHom_zero, one_apply_eq_self] at h1
    linarith
  have hLc : ∀ f, Continuous fun g ↦ leftHom D g f := fun f ↦ by
    obtain ⟨κ, _, u, v, h⟩ := exists_apply_mul_eq f
    have h1 : ∀ g, leftHom D g f = ∑ k, (u k).val g⁻¹ • v k := fun g ↦ ext fun x ↦ by
      rw [leftHom_apply, leftTranslate_apply, h, sum_smul_apply]
    simp only [h1]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous hD (u k)).comp continuous_inv).smul continuous_const
  have hker : ∀ g, D g = 1 → leftHom D g = 1 := fun g hg ↦ LinearMap.ext fun f ↦
    ext fun x ↦ by
      have h1 : D g⁻¹ = 1 := by simpa [hg] using (map_mul D g⁻¹ g).symm
      rw [leftHom_apply, leftTranslate_apply, one_apply_eq_self]
      exact apply_eq_of_map_eq (by rw [map_mul, h1, one_mul]) f
  have hsq : ∀ (r : ℝ) (g : G) (f : Space D), ‖leftHom D g f - f‖ ≤ r * q f →
      (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
        r ^ 2 * (haarInner μ hD hU f (casimir T f)).re := fun r g f h ↦ by
    rw [← hnorm, ← hq2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine ⟨?_, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨H, R, hH, hR, hγ, h⟩ := exists_openSubgroup_norm_sub_le hq0 hL hD hU hLc hker hK0 hflow
    exact ⟨H, R, hH, hR, hγ, fun g hg f ↦ hsq R g f (h g hg f)⟩
  · filter_upwards [eventually_norm_sub_le hq0 hL hD hU hLc hker hK0 hflow hε] with g hg f
    exact hsq ε g f (hg f)
  · obtain ⟨C, hC, δ, hδ, h⟩ := exists_norm_sub_le_mul hq0 hL hD hU hLc hker hK0 hflow
    exact ⟨C, hC, δ, hδ, fun g hg f ↦ hsq _ g f (h g hg f)⟩

/-- **The electric energy controls the translations of an open subgroup**: `‖L_g f - f‖` is at most
`R ⟨f, E² f⟩^{1/2}` in `L²(G)`, for all `g` in an open subgroup that contains the one-parameter
groups. -/
theorem exists_openSubgroup_haarInner_le [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) :
    ∃ (H : Subgroup G) (R : ℝ), IsOpen (H : Set G) ∧ 0 < R ∧
      (∀ X γ, IsOneParameter D X γ → ∀ s, γ s ∈ H) ∧ ∀ g ∈ H, ∀ f : Space D,
        (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
          R ^ 2 * (haarInner μ hD hU f (casimir T f)).re :=
  (haarInner_translate_le μ hD hU hT hTh).1

/-- **The electric energy controls the translations near the identity**: for every `ε > 0`,
`‖L_g f - f‖` is at most `ε ⟨f, E² f⟩^{1/2}` in `L²(G)` for all `f` and all `g` in a neighbourhood
of the identity. -/
theorem eventually_haarInner_le [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ f : Space D,
      (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
        ε ^ 2 * (haarInner μ hD hU f (casimir T f)).re :=
  (haarInner_translate_le μ hD hU hT hTh).2.1 ε hε

open scoped Matrix.Norms.L2Operator in
/-- **The electric energy controls the translations near the identity, linearly in the distance**:
`‖L_g f - f‖ ≤ C ‖D(g) - 1‖ ⟨f, E² f⟩^{1/2}` in `L²(G)` for all `f` and all `g` with
`‖D(g) - 1‖ < δ`. -/
theorem exists_haarInner_le_mul [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) :
    ∃ C > 0, ∃ δ > 0, ∀ g, ‖D g - 1‖ < δ → ∀ f : Space D,
      (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re ≤
        (C * ‖D g - 1‖) ^ 2 * (haarInner μ hD hU f (casimir T f)).re :=
  (haarInner_translate_le μ hD hU hT hTh).2.2

/-- `‖L_g f - f‖² = 2 ‖f‖² - 2 Re ⟨f, L_g f⟩`. -/
theorem re_haarInner_leftHom_sub (g : G) (f : Space D) :
    (haarInner μ hD hU (leftHom D g f - f) (leftHom D g f - f)).re =
      2 * (haarInner μ hD hU f f).re - 2 * (haarInner μ hD hU f (leftHom D g f)).re := by
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  have hnorm : ∀ f : Space D, ‖f‖ ^ 2 = (haarInner μ hD hU f f).re := fun f ↦
    (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  have h3 := norm_sub_sq (𝕜 := ℂ) f (leftHom D g f)
  rw [norm_sub_rev, hnorm, hnorm, hnorm, haarInner_leftHom] at h3
  rw [h3]
  change _ - 2 * (haarInner μ hD hU f (leftHom D g f)).re + _ = _
  ring

/-! ### The average over an open subgroup -/

omit [μ.IsOpenPosMeasure] in
/-- The electric field of a function has no integral over a closed subgroup that contains the
one-parameter group of the generator. -/
theorem integral_restrict_leftGen {H : Subgroup G} (hH : MeasurableSet (H : Set G))
    {X : lieAlgebra D} {γ : ℝ → G} (h : IsOneParameter D X.val γ) (hγ : ∀ s, γ s ∈ H)
    (f : Space D) : integral (μ.restrict H) hD (leftGen D X f) = 0 := by
  have hinv : ∀ g ∈ H, ∀ f : Space D,
      integral (μ.restrict H) hD (leftHom D g f) = integral (μ.restrict H) hD f := by
    intro g hg f
    rw [integral_apply, integral_apply, ← integral_indicator hH, ← integral_indicator hH,
      ← integral_mul_left_eq_self ((H : Set G).indicator f.val) g⁻¹]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h1 : g⁻¹ * x ∈ (H : Set G) ↔ x ∈ (H : Set G) := H.mul_mem_cancel_left (H.inv_mem hg)
    by_cases hx : x ∈ (H : Set G)
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (h1.2 hx)]
      rfl
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h1.1 hx)]
  have h1 := (h.isFlowGenerator_leftHom X.property f).map (integral (μ.restrict H) hD)
  simp only [hinv _ (hγ _)] at h1
  have h2 := congrFun (h1.unique (HasCurveDeriv.const _)) 0
  simpa using h2

omit [μ.IsOpenPosMeasure] in
/-- The translates of an eigenfunction with a nonzero eigenvalue average to zero over an open
subgroup that contains the one-parameter groups: `∫_H f(h⁻¹ x) dh = 0`. -/
theorem integral_restrict_translate_eq_zero [DecidableEq ι] (hT : IsColourBasis T)
    {H : Subgroup G} (hH : MeasurableSet (H : Set G))
    (hγ : ∀ a, ∃ γ, IsOneParameter D (T a).val γ ∧ ∀ s, γ s ∈ H) {f : Space D} {c : ℂ} (hc : c ≠ 0)
    (hf : casimir T f = c • f) (x : G) :
    integral (μ.restrict H) hD (leftHom D x (inversion D f)) = 0 := by
  have h1 : casimir T (leftHom D x (inversion D f)) = c • leftHom D x (inversion D f) := by
    rw [← mul_apply_eq_comp, (commute_casimir_leftHom hT x).eq, mul_apply_eq_comp,
      casimir_inversion hT, hf, map_smul, map_smul]
  have h2 : integral (μ.restrict H) hD (casimir T (leftHom D x (inversion D f))) = 0 := by
    rw [casimir_apply, map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    obtain ⟨γ, h, hs⟩ := hγ a
    exact integral_restrict_leftGen μ hD hH h hs _
  rw [h1, map_smul, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

omit [μ.IsOpenPosMeasure] in
/-- For an eigenfunction with a nonzero eigenvalue the average of `⟨f, L_h f⟩` over the subgroup
vanishes. -/
theorem integral_restrict_haarInner_eq_zero [DecidableEq ι] (hT : IsColourBasis T)
    {H : Subgroup G} (hH : MeasurableSet (H : Set G))
    (hγ : ∀ a, ∃ γ, IsOneParameter D (T a).val γ ∧ ∀ s, γ s ∈ H) {f : Space D} {c : ℂ} (hc : c ≠ 0)
    (hf : casimir T f = c • f) :
    ∃ F : Space D, (∀ h, F.val h = haarInner μ hD hU f (leftHom D h f)) ∧
      ∫ h in (H : Set G), F.val h ∂μ = 0 := by
  obtain ⟨κ, _, u, v, huv⟩ := exists_apply_mul_eq f
  have h1 : ∀ g, leftHom D g f = ∑ k, (inversion D (u k)).val g • v k := fun g ↦ ext fun x ↦ by
    rw [leftHom_apply, leftTranslate_apply, huv, sum_smul_apply]
    rfl
  have hr : ∀ (g : Space D) (r : ℂ) (g' : Space D),
      haarInner μ hD hU g (r • g') = r * haarInner μ hD hU g g' := fun g r g' ↦ by
    rw [haarInner, mul_smul_comm, map_smul, smul_eq_mul]
    rfl
  refine ⟨∑ k, haarInner μ hD hU f (v k) • inversion D (u k), fun h ↦ ?_, ?_⟩
  · rw [h1, haarInner_sum_right, sum_smul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hr, mul_comm]
  · change integral (μ.restrict H) hD _ = 0
    have h2 : ∑ k, integral (μ.restrict H) hD (inversion D (u k)) • v k = 0 := ext fun x ↦ by
      have h3 := integral_restrict_translate_eq_zero μ hD hT hH hγ hc hf x
      have h4 : leftHom D x (inversion D f) = ∑ k, (v k).val x • inversion D (u k) :=
        ext fun y ↦ by
          rw [leftHom_apply, leftTranslate_apply, inversion_apply, _root_.mul_inv_rev, inv_inv,
            huv, sum_smul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [h4, map_sum] at h3
      rw [sum_smul_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h3
      rw [map_smul, smul_eq_mul, mul_comm]
    have h5 := congrArg (haarInner μ hD hU f) h2
    rw [haarInner_sum_right] at h5
    simp only [hr] at h5
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (h5.trans (by simp [haarInner]))
    rw [map_smul, smul_eq_mul, mul_comm]

/-! ### The gap -/

omit [MeasurableSpace G] [BorelSpace G]

include hD hU in
/-- **The spectrum of the electric energy of a link is discrete at zero, for every compact gauge
group**: there is `c > 0` such that every eigenvalue of `E²` is zero or at least `c`. -/
theorem exists_pos_le_casimir_eigenvalue [DecidableEq ι] (hT : IsColourBasis T) :
    ∃ c > 0, ∀ (f : Space D) (t : ℝ), casimir T f = (t : ℂ) • f → casimir T f = 0 ∨ c ≤ t := by
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [casimir_eq_casimir hT' hT]
  obtain ⟨H, R, hH, hR, hγ, h⟩ := exists_openSubgroup_haarInner_le μ hD hU hT' hTh
  refine ⟨2 / R ^ 2, by positivity, fun f t hf ↦ ?_⟩
  by_cases h0 : casimir T' f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have ht : (t : ℂ) ≠ 0 := fun ht ↦ h0 (by rw [hf, ht, zero_smul])
  have hf0 : f ≠ 0 := fun hf0 ↦ h0 (by rw [hf0, map_zero])
  obtain ⟨F, hF, hF0⟩ := integral_restrict_haarInner_eq_zero μ hD hU hT' hH.measurableSet
    (fun a ↦ by
      obtain ⟨γ, hγa⟩ := exists_isOneParameter hD hU (T' a).property (hTh a)
      exact ⟨γ, hγa, hγ _ _ hγa⟩) ht hf
  -- an element of the subgroup with `Re ⟨f, L_g f⟩ ≤ 0`
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ (H : Set G), (F.val g).re ≤ 0 := by
    have hpos : μ (H : Set G) ≠ 0 := (hH.measure_pos μ ⟨1, H.one_mem⟩).ne'
    obtain ⟨g, hg, h1⟩ := exists_le_setAverage hpos (measure_ne_top _ _)
      ((integrable μ hD F).re.integrableOn (s := (H : Set G)))
    refine ⟨g, hg, h1.trans_eq ?_⟩
    have h2 : ∫ x in (H : Set G), RCLike.re (F.val x) ∂μ =
        RCLike.re (∫ x in (H : Set G), F.val x ∂μ) :=
      integral_re (integrable μ hD F).integrableOn
    rw [setAverage_eq, h2, hF0]
    simp
  rw [hF] at hg0
  have hN : 0 < (haarInner μ hD hU f f).re := (haarInner_self_nonneg μ hD hU f).lt_of_ne'
    fun h1 ↦ hf0 ((haarInner_self_eq_zero μ hD hU).1 (by
      rw [haarInner_self] at h1 ⊢
      rw [Complex.ofReal_re] at h1
      rw [h1, Complex.ofReal_zero]))
  have h1 := h g hg f
  have h2 := re_haarInner_leftHom_sub μ hD hU g f
  have h3 : (haarInner μ hD hU f (casimir T' f)).re = t * (haarInner μ hD hU f f).re := by
    rw [hf, haarInner, mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  rw [h2, h3] at h1
  rw [div_le_iff₀ (by positivity)]
  have h4 : 2 * (haarInner μ hD hU f f).re ≤ (t * R ^ 2) * (haarInner μ hD hU f f).re := by
    linarith
  exact le_of_mul_le_mul_right h4 hN

include hD hU in
/-- **The electric energy of a link of a compact gauge group has a gap above the constants if and
only if only the constants have no electric energy.** For a finite group, or a group with several
components such as `O(N)`, the right side fails. -/
theorem exists_hasLinkGap_iff [DecidableEq ι] (hT : IsColourBasis T) :
    (∃ c, HasLinkGap T c) ↔ ∀ f : Space D, casimir T f = 0 → ∃ r, f = algebraMap ℂ _ r := by
  refine ⟨fun ⟨c, hc⟩ f ↦ hc.casimir_eq_zero_iff.1, fun h ↦ ?_⟩
  obtain ⟨c, hc, hgap⟩ := exists_pos_le_casimir_eigenvalue hD hU hT
  exact ⟨c, hc, fun f t hf ↦ (hgap f t hf).imp_left (h f)⟩

include hD hU in
/-- **Every compact connected gauge group has a link gap**: for a continuous unitary representation
`D` of a compact connected group and generators with `tr(T_a T_b) = δ_{ab}/2` there is `c > 0` such
that every eigenfunction of `E²` on the representative functions of `D` is constant or has an
eigenvalue at least `c`. -/
theorem exists_hasLinkGap [ConnectedSpace G] [DecidableEq ι] (hT : IsColourBasis T) :
    ∃ c, HasLinkGap T c := by
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  refine (exists_hasLinkGap_iff hD hU hT).2 fun f hf ↦ ?_
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [casimir_eq_casimir hT' hT] at hf
  obtain ⟨H, R, hH, -, -, h⟩ := exists_openSubgroup_haarInner_le μ hD hU hT' hTh
  have htop : (H : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, H.one_mem⟩
  refine ⟨f.val 1, ext fun g ↦ ?_⟩
  have h1 := h g⁻¹ (htop ▸ Set.mem_univ g⁻¹ : g⁻¹ ∈ (H : Set G)) f
  rw [hf, show haarInner μ hD hU f 0 = 0 by simp [haarInner], Complex.zero_re, mul_zero] at h1
  have h2 := le_antisymm h1 (haarInner_self_nonneg μ hD hU _)
  rw [haarInner_self, Complex.ofReal_re] at h2
  have h3 : leftHom D g⁻¹ f - f = 0 := (haarInner_self_eq_zero μ hD hU).1 (by
    rw [haarInner_self, h2, Complex.ofReal_zero])
  have h4 := congrArg (fun f : Space D ↦ f.val 1) (sub_eq_zero.1 h3)
  simpa using h4

end RepFunctions

end LGT

end
