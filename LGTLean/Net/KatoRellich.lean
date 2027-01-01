/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.UnboundedOperator

/-!
# The Kato–Rellich theorem

Let `T` be a self-adjoint operator with a domain on a complex Hilbert space, and `V` a symmetric
operator on the domain of `T` with `‖V x‖ ≤ a ‖x‖ + b ‖T x‖`, `b < 1`. Then `T + V` is self-adjoint
on the domain of `T` (`ManyBody.isSelfAdjoint_addOn`).

The proof is the usual one. For a real `μ ≠ 0` the operator `T + i μ` maps the domain of `T` onto
the space, with `‖(T + i μ) x‖² = ‖T x‖² + μ² ‖x‖²` (`ManyBody.exists_add_smul_I_eq`). Hence
`‖V (T + i μ)⁻¹‖ ≤ a / |μ| + b`, which is less than `1` for large `|μ|`, and
`T + V + i μ = (1 + V (T + i μ)⁻¹) (T + i μ)` is onto. A symmetric operator with this property for
`μ` and `-μ` is self-adjoint (`ManyBody.isSelfAdjoint_of_surjective`).

The file states no gauge theory and belongs in QICLean.

Source: T. Kato, *Perturbation Theory for Linear Operators*, Theorem V.4.3; M. Reed and B. Simon,
*Methods of Modern Mathematical Physics II*, Theorem X.12.

## Main definitions

* `ManyBody.addOn` — the sum of an operator with a domain and a linear map of the domain.

## Main results

* `ManyBody.isSelfAdjoint_of_surjective` — the criterion for self-adjointness.
* `ManyBody.isSelfAdjoint_addOn` — the Kato–Rellich theorem.
-/

open scoped InnerProductSpace

namespace ManyBody

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →ₗ.[ℂ] E}

/-- **The operator `T + V`** on the domain of `T`, for a linear map `V` of this domain. -/
def addOn (T : E →ₗ.[ℂ] E) (V : T.domain →ₗ[ℂ] E) : E →ₗ.[ℂ] E := ⟨T.domain, T.toFun + V⟩

theorem mem_graph_addOn {V : T.domain →ₗ[ℂ] E} {x y : E} :
    (x, y) ∈ (addOn T V).graph ↔ ∃ h : x ∈ T.domain, T ⟨x, h⟩ + V ⟨x, h⟩ = y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, h⟩
    exact ⟨z.property, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨x, h⟩, rfl, h'⟩

theorem mem_graph_addOn_self (V : T.domain →ₗ[ℂ] E) (x : T.domain) :
    (x.val, T x + V x) ∈ (addOn T V).graph :=
  mem_graph_addOn.mpr ⟨x.property, rfl⟩

/-- `(T + V) + W = T + (V + W)`; the two sums have the same domain. -/
theorem addOn_addOn (V W : T.domain →ₗ[ℂ] E) : addOn (addOn T V) W = addOn T (V + W) :=
  congrArg (LinearPMap.mk T.domain) (add_assoc _ V W)

end Sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}

/-- `‖y + i μ x‖² = ‖y‖² + μ² ‖x‖²` if `⟨y, x⟩ = ⟨x, y⟩`. -/
theorem norm_add_smul_I_sq {x y : E} (h : ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ) (μ : ℝ) :
    ‖y + (μ * Complex.I) • x‖ ^ 2 = ‖y‖ ^ 2 + μ ^ 2 * ‖x‖ ^ 2 := by
  have h1 : (⟪y, x⟫_ℂ).im = 0 := by
    have h2 := congrArg Complex.im h
    rw [← inner_conj_symm x y, Complex.conj_im] at h2
    linarith
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, norm_mul, Complex.norm_I, Complex.norm_real,
    mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  simp [h1]

variable [CompleteSpace E]

/-- **The criterion for self-adjointness.** Let `T` be densely defined and symmetric. If `T + i μ`
and `T - i μ` are onto for one real `μ`, then `T` is self-adjoint. -/
theorem isSelfAdjoint_of_surjective (hd : Dense (T.domain : Set E))
    (hs : ∀ x y a b, (x, y) ∈ T.graph → (a, b) ∈ T.graph → ⟪b, x⟫_ℂ = ⟪a, y⟫_ℂ) {μ : ℝ}
    (h1 : ∀ w, ∃ x y, (x, y) ∈ T.graph ∧ y + (μ * Complex.I) • x = w)
    (h2 : ∀ w, ∃ x y, (x, y) ∈ T.graph ∧ y - (μ * Complex.I) • x = w) : IsSelfAdjoint T := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨w, w'⟩
  change _ ∈ T.adjoint.graph ↔ _
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
  refine ⟨fun h ↦ ?_, fun h a b hab ↦ sub_eq_zero.mpr (hs _ _ _ _ h hab)⟩
  obtain ⟨x, y, hxy, hw⟩ := h2 (w' - (μ * Complex.I) • w)
  have h3 : ∀ a b, (a, b) ∈ T.graph → ⟪b + (μ * Complex.I) • a, w - x⟫_ℂ = 0 := fun a b hab ↦ by
    have h4 := sub_eq_zero.mp (h a b hab)
    have h5 : y = w' - (μ * Complex.I) • w + (μ * Complex.I) • x := by rw [← hw, sub_add_cancel]
    have h6 := hs _ _ _ _ hxy hab
    rw [h5] at h6
    simp only [inner_add_left, inner_sub_right, inner_add_right, inner_smul_left,
      inner_smul_right, map_mul, Complex.conj_ofReal, Complex.conj_I] at h4 h6 ⊢
    linear_combination h4 - h6
  obtain ⟨a, b, hab, h4⟩ := h1 (w - x)
  have h5 := h3 a b hab
  rw [h4, inner_self_eq_zero, sub_eq_zero] at h5
  subst h5
  have h6 : y = w' := sub_left_injective hw
  rwa [← h6]

/-- **`G + i μ` is onto** for a closed symmetric relation `G`, given by its graph, and a real
`μ ≠ 0`, if only `0` is orthogonal to its range. -/
theorem exists_add_smul_I_eq_of_isClosed {G : Submodule ℂ (E × E)}
    (hcl : IsClosed (G : Set (E × E))) (hs : ∀ x y, (x, y) ∈ G → ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ) {μ : ℝ}
    (hμ : μ ≠ 0)
    (h : ∀ ψ, (∀ x y, (x, y) ∈ G → ⟪y + (μ * Complex.I) • x, ψ⟫_ℂ = 0) → ψ = 0) (w : E) :
    ∃ x y, (x, y) ∈ G ∧ y + (μ * Complex.I) • x = w := by
  set F : G →L[ℂ] E := (ContinuousLinearMap.snd ℂ E E +
    (μ * Complex.I) • ContinuousLinearMap.fst ℂ E E) ∘L G.subtypeL with hF
  have : CompleteSpace G := hcl.completeSpace_coe
  have hsq : ∀ z : G, ‖F z‖ ^ 2 = ‖z.val.2‖ ^ 2 + μ ^ 2 * ‖z.val.1‖ ^ 2 := fun z ↦
    norm_add_smul_I_sq (hs _ _ z.property) μ
  have hμ0 : 0 < |μ| := abs_pos.mpr hμ
  have hanti : AntilipschitzWith (Real.toNNReal (max 1 |μ|⁻¹)) F := by
    refine AddMonoidHomClass.antilipschitz_of_bound F fun z ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 : ‖z.val.2‖ ≤ ‖F z‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        (by rw [hsq]; nlinarith [mul_nonneg (sq_nonneg μ) (sq_nonneg ‖z.val.1‖)])
    have h2 : |μ| * ‖z.val.1‖ ≤ ‖F z‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp
        (by rw [hsq, mul_pow, sq_abs]; nlinarith [sq_nonneg ‖z.val.2‖])
    refine max_le ?_ (h1.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 |μ|⁻¹) (norm_nonneg _))
    rwa [← div_eq_inv_mul, le_div_iff₀ hμ0, mul_comm]
  have hr : F.range = ⊤ := by
    have : CompleteSpace F.range := (hanti.isClosed_range F.uniformContinuous).completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    exact fun ψ hψ ↦ h ψ fun x y hxy ↦ (Submodule.mem_orthogonal _ _).mp hψ _ ⟨⟨(x, y), hxy⟩, rfl⟩
  obtain ⟨z, hz⟩ : w ∈ F.range := hr ▸ Submodule.mem_top
  exact ⟨z.val.1, z.val.2, z.property, hz⟩

/-- **`T + i μ` is onto** for a self-adjoint `T` and a real `μ ≠ 0`. -/
theorem exists_add_smul_I_eq (hT : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ≠ 0) (w : E) :
    ∃ x y, (x, y) ∈ T.graph ∧ y + (μ * Complex.I) • x = w := by
  have hsym : ∀ x y : E, (x, y) ∈ T.graph → ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := fun x y h ↦
    hT.mem_graph_iff_inner.mp h _ _ h
  refine exists_add_smul_I_eq_of_isClosed hT.isClosed hsym hμ (fun ψ hψ ↦ ?_) w
  have h1 : (ψ, (μ * Complex.I) • ψ) ∈ T.graph := by
    rw [hT.mem_graph_iff_inner]
    intro a b hab
    have h2 := hψ a b hab
    simp only [inner_add_left, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at h2 ⊢
    linear_combination h2
  have h2 := hsym _ _ h1
  simp only [inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
    Complex.conj_I] at h2
  have h3 : (2 * (μ * Complex.I)) * ⟪ψ, ψ⟫_ℂ = 0 := by linear_combination -h2
  have h4 : (2 * ((μ : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ) Complex.I_ne_zero)
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h4)

/-- `T + V + i μ` is onto for `a / |μ| + b < 1`. -/
private theorem exists_addOn_add_smul_I_eq (hT : IsSelfAdjoint T) {V : T.domain →ₗ[ℂ] E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x‖) {μ : ℝ} (hμ : μ ≠ 0)
    (h1 : a / |μ| + b < 1) (w : E) :
    ∃ x y, (x, y) ∈ (addOn T V).graph ∧ y + (μ * Complex.I) • x = w := by
  have hsq : ∀ x : T.domain, ‖T x + (μ * Complex.I) • (x : E)‖ ^ 2 =
      ‖T x‖ ^ 2 + μ ^ 2 * ‖(x : E)‖ ^ 2 := fun x ↦
    norm_add_smul_I_sq (hT.mem_graph_iff_inner.mp (T.mem_graph x) _ _ (T.mem_graph x)) μ
  have hμ0 : 0 < |μ| := abs_pos.mpr hμ
  set F : T.domain →ₗ[ℂ] E := T.toFun + (μ * Complex.I) • T.domain.subtype
  have hF : ∀ x, F x = T x + (μ * Complex.I) • (x : E) := fun _ ↦ rfl
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 := hsq x
    rw [← hF, hx, norm_zero] at h2
    have h3 : μ ^ 2 * ‖(x : E)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T x‖, sq_nonneg (μ * ‖(x : E)‖)]
    have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hμ)
    exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  have hsurj : Function.Surjective F := fun w ↦ by
    obtain ⟨x, y, hxy, hw⟩ := exists_add_smul_I_eq hT hμ w
    obtain ⟨z, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxy
    exact ⟨z, hw⟩
  set R := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).symm
  have hR : ∀ w, F (R w) = w := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).apply_symm_apply
  have hG : ∀ w, ‖(V ∘ₗ R.toLinearMap) w‖ ≤ (a / |μ| + b) * ‖w‖ := fun w ↦ by
    have h2 := hsq (R w)
    rw [← hF, hR] at h2
    have h3 : ‖T (R w)‖ ≤ ‖w‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        (by nlinarith [mul_nonneg (sq_nonneg μ) (sq_nonneg ‖(R w : E)‖)])
    have h4 : |μ| * ‖(R w : E)‖ ≤ ‖w‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp
        (by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg ‖T (R w)‖])
    calc ‖V (R w)‖ ≤ a * ‖(R w : E)‖ + b * ‖T (R w)‖ := hV _
      _ ≤ a * (‖w‖ / |μ|) + b * ‖w‖ := by
          gcongr
          rwa [le_div_iff₀ hμ0, mul_comm]
      _ = _ := by ring
  set G : E →L[ℂ] E := (V ∘ₗ R.toLinearMap).mkContinuous _ hG
  have hG1 : ‖-G‖ < 1 := by
    rw [norm_neg]
    exact (LinearMap.mkContinuous_norm_le _ (by positivity) hG).trans_lt h1
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hG1
  set w' := (↑u⁻¹ : E →L[ℂ] E) w
  have hw' : w' + G w' = w := by
    have h2 := congrArg (fun A : E →L[ℂ] E ↦ A w) u.mul_inv
    rw [hu, sub_neg_eq_add] at h2
    exact h2
  refine ⟨R w', T (R w') + V (R w'), mem_graph_addOn_self V _, ?_⟩
  rw [add_right_comm, ← hF, hR]
  exact hw'

/-- **The Kato–Rellich theorem.** Let `T` be self-adjoint and `V` symmetric on the domain of `T`
with `‖V x‖ ≤ a ‖x‖ + b ‖T x‖` and `b < 1`. Then `T + V` is self-adjoint on the domain of `T`.
Source: Kato, Theorem V.4.3; Reed and Simon, Theorem X.12. -/
theorem isSelfAdjoint_addOn (hT : IsSelfAdjoint T) {V : T.domain →ₗ[ℂ] E}
    (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b : ℝ} (hb : b < 1)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x‖) : IsSelfAdjoint (addOn T V) := by
  set a' := max a 0
  set b' := max b 0
  have hb' : b' < 1 := max_lt hb one_pos
  have hV' : ∀ x, ‖V x‖ ≤ a' * ‖(x : E)‖ + b' * ‖T x‖ := fun x ↦ (hV x).trans (by
    gcongr
    exacts [le_max_left _ _, le_max_left _ _])
  have ha0 : 0 ≤ a' := le_max_right _ _
  set μ := (a' + 1) / (1 - b') with hμ
  have h1 : 0 < 1 - b' := sub_pos.mpr hb'
  have hμ0 : 0 < μ := by positivity
  have h2 : a' / |μ| + b' < 1 := by
    rw [abs_of_pos hμ0, ← lt_sub_iff_add_lt, div_lt_iff₀ hμ0, hμ, mul_div_cancel₀ _ h1.ne']
    exact lt_add_one _
  refine isSelfAdjoint_of_surjective (μ := μ) hT.dense_domain ?_
    (exists_addOn_add_smul_I_eq hT ha0 (le_max_right _ _) hV' hμ0.ne' h2) fun w ↦ ?_
  · intro x y c d hxy hcd
    obtain ⟨hx, rfl⟩ := mem_graph_addOn.mp hxy
    obtain ⟨hc, rfl⟩ := mem_graph_addOn.mp hcd
    rw [inner_add_left, inner_add_right, hs ⟨c, hc⟩ ⟨x, hx⟩,
      hT.mem_graph_iff_inner.mp (T.mem_graph ⟨x, hx⟩) _ _ (T.mem_graph ⟨c, hc⟩)]
  · obtain ⟨x, y, hxy, h3⟩ := exists_addOn_add_smul_I_eq hT ha0 (le_max_right _ _) hV'
      (neg_ne_zero.mpr hμ0.ne') (by rwa [abs_neg]) w
    exact ⟨x, y, hxy, by rw [← h3, Complex.ofReal_neg, neg_mul, neg_smul, sub_eq_add_neg]⟩

/-- The Kato–Rellich theorem with a bound relative to `T - c`. -/
theorem isSelfAdjoint_addOn_of_sub (hT : IsSelfAdjoint T) {V : T.domain →ₗ[ℂ] E}
    (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b : ℝ} {c : ℂ} (hb0 : 0 ≤ b)
    (hb : b < 1) (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - c • (x : E)‖) :
    IsSelfAdjoint (addOn T V) := by
  refine isSelfAdjoint_addOn hT hs hb (a := a + b * ‖c‖) fun x ↦ (hV x).trans ?_
  have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le (T x) (c • (x : E))).trans_eq
    (by rw [norm_smul])) hb0
  linarith

end ManyBody
