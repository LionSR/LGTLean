/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Exponential
import LGTLean.Net.PeriodicAverage
import LGTLean.Net.ProductFormula.LocalTerms

/-!
# Conjugation by a product formula

The conjugation `B ↦ 𝒮(t) B 𝒮(t)⁻¹` by a product formula of the operators `A_k` is the product
formula of the operators `[A_k, ·]`, of the same order. The error of a product formula applied to
one vector, `ProductFormula.norm_productFormula_sub_exp_smul_le`, involves a seminorm that bounds
the operators on the path of the vector under the successive exponentials; the largest value of
`‖T z‖` over the points `z` of the path is such a seminorm. These are the tools for the error of one
observable in the Heisenberg picture.

These statements mention no gauge theory and belong in QICLean.

*Source.* Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex`, and `app.tex`, lines 198–317.

## Main definitions

* `ProductFormula.adLinear` — `X ↦ [X, ·]`.
* `ProductFormula.OnPath` — the path of a vector under a product of exponentials.
* `ProductFormula.supSeminorm` — `T ↦ sup_{z ∈ P} ‖T z‖`.

## Main results

* `ProductFormula.expProd_adLinear_apply`, `ProductFormula.IsOrder.adLinear` — the conjugation by a
  product formula is a product formula, of the same order.
* `ProductFormula.IsOrder.reverse` — the reversed formula has the same order.
-/

open NormedSpace Set Finset Filter Asymptotics
open LGT.PeriodicAverage (adCLM adCLM_apply)
open scoped Nat Topology

namespace ProductFormula

/-! ### The action by commutators -/

section Adjoint

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The commutator `X ↦ [X, ·]` as a linear map. -/
noncomputable def adLinear (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] :
    𝔸 →ₗ[ℝ] 𝔸 →L[ℝ] 𝔸 :=
  IsLinearMap.mk' adCLM
    ⟨fun X Y ↦ by ext Z; simp only [adCLM_apply, add_apply, Ring.lie_def]; noncomm_ring,
      fun c X ↦ by
        ext Z
        simp only [adCLM_apply, smul_apply, Ring.lie_def, smul_mul_assoc,
          mul_smul_comm, smul_sub]⟩

@[simp] theorem adLinear_apply (X Y : 𝔸) : adLinear 𝔸 X Y = ⁅X, Y⁆ := rfl

theorem adLinear_lie (X Y : 𝔸) : adLinear 𝔸 ⁅X, Y⁆ = ⁅adLinear 𝔸 X, adLinear 𝔸 Y⁆ := by
  ext Z
  simp only [Ring.lie_def (R := 𝔸 →L[ℝ] 𝔸), sub_apply, mul_apply_eq_comp,
    adLinear_apply, Ring.lie_def]
  noncomm_ring

variable [CompleteSpace 𝔸]

/-- `e^{t [X, ·]} B = e^{tX} B e^{-tX}`. -/
theorem exp_smul_adLinear_apply (X : 𝔸) (t : ℝ) (B : 𝔸) :
    exp (t • adLinear 𝔸 X) B = exp (t • X) * B * exp ((-t) • X) := by
  rw [← map_smul, neg_smul, ManyBody.exp_mul_mul_exp_neg_eq_tsum, ManyBody.exp_apply_eq_tsum]
  rfl

/-- If the exponentials of `X` are bounded by `e^{|u| ω}`, the conjugations by them are bounded by
`e^{2 |u| ω}`. -/
theorem ExpGrowth.adLinear {X : 𝔸} {ω : ℝ} (hX : ExpGrowth X ω) :
    ExpGrowth (adLinear 𝔸 X) (2 * ω) := fun u ↦ by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun B ↦ ?_
  rw [exp_smul_adLinear_apply, show |u| * (2 * ω) = |u| * ω + |-u| * ω by rw [abs_neg]; ring,
    Real.exp_add]
  refine (norm_mul₃_le).trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hX u) (norm_nonneg B))
    (hX (-u)) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- A product of exponentials of commutators is the conjugation by the product of exponentials. -/
theorem expProd_adLinear_apply (r : List 𝔸) (t : ℝ) (B : 𝔸) :
    expProd (r.map (adLinear 𝔸)) t B = expProd r t * B * expProd r.reverse (-t) := by
  induction r generalizing B with
  | nil => simp
  | cons X r ih =>
    rw [List.map_cons, expProd_cons, mul_apply_eq_comp, exp_smul_adLinear_apply, ih,
      expProd_cons, List.reverse_cons, expProd_append, expProd_cons, expProd_nil, one_mul]
    simp only [mul_assoc]

/-- The reversed product of exponentials has the same order. -/
theorem IsOrder.reverse {r : List 𝔸} {H : 𝔸} {p : ℕ} (h : IsOrder (expProd r) H p) :
    IsOrder (expProd r.reverse) H p := by
  have h1 : (fun t : ℝ ↦ expProd r (-t) - exp ((-t) • H)) =O[𝓝 0] fun t : ℝ ↦ t ^ (p + 1) := by
    have h2 := h.comp_tendsto (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg (G := ℝ)).tendsto 0)
    refine h2.trans (IsBigO.of_bound 1 (.of_forall fun t ↦ ?_))
    simp
  have h3 : ContinuousAt (expProd r.reverse) 0 := (analyticAt_expProd _ 0).continuousAt
  have h4 : ContinuousAt (fun t : ℝ ↦ exp (t • H)) 0 := (analyticAt_exp_smul H 0).continuousAt
  have h5 := ((h3.isBigO_one ℝ).mul h1).mul (h4.isBigO_one ℝ)
  simp only [one_mul, mul_one] at h5
  refine h5.neg_left.congr_left fun t ↦ ?_
  have h6 : expProd r.reverse t * expProd r (-t) = 1 := by
    simpa using expProd_mul_reverse_neg r.reverse t
  rw [mul_sub, sub_mul, h6, one_mul, mul_assoc, exp_neg_smul_mul_exp_smul, mul_one, neg_sub]

/-- **The conjugation by a formula of order `p` has order `p`.** -/
theorem IsOrder.adLinear {r : List 𝔸} {H : 𝔸} {p : ℕ} (h : IsOrder (expProd r) H p) :
    IsOrder (expProd (r.map (adLinear 𝔸))) (adLinear 𝔸 H) p := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have h1 : (fun t : ℝ ↦ expProd r.reverse (-t) - exp ((-t) • H)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ (p + 1) :=
    (h.reverse.comp_tendsto hneg).trans (IsBigO.of_bound 1 (.of_forall fun t ↦ by simp))
  have h2 : (fun t : ℝ ↦ expProd r.reverse (-t)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((analyticAt_expProd r.reverse 0).continuousAt.isBigO_one ℝ).comp_tendsto hneg
  have h3 : (fun t : ℝ ↦ exp (t • H)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    (analyticAt_exp_smul H 0).continuousAt.isBigO_one ℝ
  have h5 := h.norm_left.mul h2.norm_left
  have h6 := h3.norm_left.mul h1.norm_left
  simp only [mul_one, one_mul] at h5 h6
  have h4 := h5.add h6
  refine (IsBigO.of_bound 1 (.of_forall fun t ↦ ?_)).trans h4
  rw [one_mul, Real.norm_of_nonneg (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B ↦ ?_
  rw [sub_apply, expProd_adLinear_apply, exp_smul_adLinear_apply,
    show expProd r t * B * expProd r.reverse (-t) - exp (t • H) * B * exp ((-t) • H) =
      (expProd r t - exp (t • H)) * B * expProd r.reverse (-t) +
        exp (t • H) * B * (expProd r.reverse (-t) - exp ((-t) • H)) by noncomm_ring, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul₃_le.trans_eq (by ring))
    (norm_mul₃_le.trans_eq (by ring)))

end Adjoint

/-! ### The path of a vector and the seminorm of the path -/

section Path

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {E : Type*} [NormedAddCommGroup E]
  [Module 𝔸 E]

/-- `z` is a point of the path of `y` under the product of exponentials `e^{tX_s} ⋯ e^{tX_1}`:
`z = e^{tuX_j} e^{tX_{j-1}} ⋯ e^{tX_1} y` for some `j` and `0 ≤ u ≤ 1`, or the end point. -/
inductive OnPath (t : ℝ) : List 𝔸 → E → E → Prop
  | nil (y : E) : OnPath t [] y y
  | here {X : 𝔸} {r : List 𝔸} {y : E} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      OnPath t (X :: r) y (exp ((t * u) • X) • y)
  | later {X : 𝔸} {r : List 𝔸} {y z : E} (h : OnPath t r (exp (t • X) • y) z) :
      OnPath t (X :: r) y z

/-- The end point lies on the path. -/
theorem onPath_end (t : ℝ) (r : List 𝔸) (y : E) : OnPath t r y (expProd r t • y) := by
  induction r generalizing y with
  | nil => simpa using OnPath.nil y
  | cons X r ih => rw [expProd_cons, mul_smul]; exact (ih _).later

/-- A seminorm that bounds the elements of the algebra at every point of the path. -/
theorem pathBound_of_onPath {ν : Seminorm ℝ 𝔸} {t : ℝ} {r : List 𝔸} {y : E}
    (h : ∀ z, OnPath t r y z → ∀ T : 𝔸, ‖T • z‖ ≤ ν T) :
    PathBound ν t r (r.map fun _ ↦ 0) y 1 := by
  induction r generalizing y with
  | nil => exact .nil fun T ↦ by simpa using h y (.nil y) T
  | cons X r ih =>
    refine .cons (fun u hu T ↦ by simpa using h _ (.here hu) T) ?_
    rw [mul_zero, Real.exp_zero, mul_one]
    exact ih fun z hz ↦ h z hz.later

variable [IsBoundedSMul 𝔸 E]

/-- Exponentials that are contractions do not increase the norm along the path. -/
theorem OnPath.norm_le {t : ℝ} {r : List 𝔸} {y z : E} (h : OnPath t r y z)
    (hr : ∀ X ∈ r, ExpGrowth X 0) : ‖z‖ ≤ ‖y‖ := by
  have key : ∀ {X : 𝔸}, ExpGrowth X 0 → ∀ (u : ℝ) (y : E), ‖exp (u • X) • y‖ ≤ ‖y‖ :=
    fun hX u y ↦ (norm_smul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg y) (expGrowth_zero_iff.mp hX u))
  induction h with
  | nil y => exact le_rfl
  | here hu => exact key (hr _ List.mem_cons_self) _ _
  | later h ih =>
    exact (ih fun X hX ↦ hr X (List.mem_cons_of_mem _ hX)).trans
      (key (hr _ List.mem_cons_self) _ _)

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝔸 E]

/-- `T ↦ sup_{z ∈ P} ‖T z‖` for a set `P` of vectors. It is meaningful for a bounded set `P`. -/
noncomputable def supSeminorm (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [Module 𝔸 E]
    [IsScalarTower ℝ 𝔸 E] (P : Set E) : Seminorm ℝ 𝔸 :=
  ⨆ z : P, (normSeminorm ℝ E).comp ((LinearMap.toSpanSingleton 𝔸 E z.val).restrictScalars ℝ)

theorem supSeminorm_apply {P : Set E} {β : ℝ} (hP : ∀ z ∈ P, ‖z‖ ≤ β) (T : 𝔸) :
    supSeminorm 𝔸 P T = ⨆ z : P, ‖T • z.val‖ := by
  rw [supSeminorm, Seminorm.iSup_apply]
  · rfl
  · refine Seminorm.bddAbove_range_iff.mpr fun T ↦ ⟨‖T‖ * β, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (norm_smul_le T z.val).trans (mul_le_mul_of_nonneg_left (hP z z.property) (norm_nonneg T))

theorem norm_smul_le_supSeminorm {P : Set E} {β : ℝ} (hP : ∀ z ∈ P, ‖z‖ ≤ β) (T : 𝔸) {z : E}
    (hz : z ∈ P) : ‖T • z‖ ≤ supSeminorm 𝔸 P T := by
  rw [supSeminorm_apply hP]
  refine le_ciSup (f := fun z : P ↦ ‖T • z.val‖) ⟨‖T‖ * β, ?_⟩ ⟨z, hz⟩
  rintro _ ⟨z, rfl⟩
  exact (norm_smul_le T z.val).trans (mul_le_mul_of_nonneg_left (hP z z.property) (norm_nonneg T))

theorem supSeminorm_le {P : Set E} (hP0 : P.Nonempty) {β : ℝ} (hP : ∀ z ∈ P, ‖z‖ ≤ β) {T : 𝔸}
    {C : ℝ} (h : ∀ z ∈ P, ‖T • z‖ ≤ C) : supSeminorm 𝔸 P T ≤ C := by
  have := hP0.to_subtype
  rw [supSeminorm_apply hP]
  exact ciSup_le fun z ↦ h z z.property

variable [CompleteSpace 𝔸]

/-- **One exponential.** If the exponentials of `X` are contractions,
`‖T e^{θX} y‖ ≤ ‖T y‖ + |θ| sup_{0≤s≤1} ‖[T, X] e^{θsX} y‖`. -/
theorem norm_smul_exp_smul_le {X T : 𝔸} (hX : ExpGrowth X 0) {y : E} {θ C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖⁅T, X⁆ • exp ((θ * s) • X) • y‖ ≤ C) :
    ‖T • exp (θ • X) • y‖ ≤ ‖T • y‖ + |θ| * C := by
  have hc : ∀ u : ℝ, ∀ y : E, ‖exp (u • X) • y‖ ≤ ‖y‖ := fun u y ↦ (norm_smul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg y) (expGrowth_zero_iff.mp hX u))
  set f : ℝ → 𝔸 := fun s ↦ exp ((-(θ * s)) • X) * T * exp ((θ * s) • X)
  have h1 : ∀ s, HasDerivAt (fun s : ℝ ↦ exp ((θ * s) • X)) (θ • (X * exp ((θ * s) • X))) s :=
    fun s ↦ (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (θ * s)).scomp s
      (by simpa using (hasDerivAt_id s).const_mul θ)
  have h2 : ∀ s, HasDerivAt (fun s : ℝ ↦ exp ((-(θ * s)) • X))
      ((-θ) • (exp ((-(θ * s)) • X) * X)) s := fun s ↦
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-(θ * s))).scomp (h := fun s : ℝ ↦ -(θ * s)) s
      (by simpa using ((hasDerivAt_id s).const_mul θ).fun_neg)
  have hd : ∀ s, HasDerivAt f (θ • (exp ((-(θ * s)) • X) * (⁅T, X⁆ * exp ((θ * s) • X)))) s :=
    fun s ↦ (((h2 s).mul_const T).mul (h1 s)).congr_deriv (by
      rw [Ring.lie_def, neg_smul]
      simp only [smul_mul_assoc, mul_smul_comm, neg_mul, sub_mul, mul_sub, smul_sub, mul_assoc]
      abel)
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s ↦ f s • y)
    (C := |θ| * C) (fun s _ ↦ (hasDerivAt_smul_vector (hd s) y).hasDerivWithinAt) fun s hs ↦ by
      rw [smul_assoc, norm_smul, Real.norm_eq_abs, mul_smul, mul_smul]
      exact mul_le_mul_of_nonneg_left ((hc _ _).trans (hC s ⟨hs.1, hs.2.le⟩)) (abs_nonneg θ)
  have h4 : exp (θ • X) • f 1 • y = T • exp (θ • X) • y := by
    simp only [f, mul_one]
    rw [mul_smul, mul_smul, ← mul_smul (exp (θ • X)), exp_smul_mul_exp_neg_smul, one_smul]
  have h5 : f 0 • y = T • y := by simp [f]
  rw [← h4]
  refine (hc θ _).trans ?_
  have h6 := norm_sub_norm_le (f 1 • y) (f 0 • y)
  rw [h5] at h6 h3
  linarith

omit [NormedAlgebra ℝ 𝔸] [NormedSpace ℝ E] [IsScalarTower ℝ 𝔸 E] [CompleteSpace 𝔸] in
/-- **Telescoping.** The error of `N` steps on a vector is the sum of the errors of the steps on the
vectors reached so far, if the exact steps are contractions. -/
theorem norm_pow_smul_sub_pow_smul_le {U V : 𝔸} (hV : ‖V‖ ≤ 1) (y : E) (N : ℕ) :
    ‖U ^ N • y - V ^ N • y‖ ≤ ∑ m ∈ range N, ‖(U - V) • U ^ m • y‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : U ^ (N + 1) • y - V ^ (N + 1) • y =
        V • (U ^ N • y - V ^ N • y) + (U - V) • U ^ N • y := by
      rw [pow_succ', pow_succ', mul_smul, mul_smul, smul_sub, sub_smul]
      abel
    rw [h1, sum_range_succ]
    exact (norm_add_le _ _).trans (add_le_add ((norm_smul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hV).trans ih)) le_rfl)

end Path

section Nested

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Nested norms of commutators with the commutators `[A_k, ·]`. -/
theorem nestedNorm_adLinear {κ : Type*} [Fintype κ] (ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸))
    (A : κ → 𝔸) (c : κ → ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν (fun k ↦ adLinear 𝔸 (A k)) c n (adLinear 𝔸 X) =
      nestedNorm (ν.comp (adLinear 𝔸)) A c n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [nestedNorm, ← adLinear_lie, ih]

omit [NormedAlgebra ℝ 𝔸] in
/-- The norm of a double commutator. -/
theorem norm_lie_lie_le (X Y B : 𝔸) :
    ‖⁅⁅X, Y⁆, B⁆‖ ≤ 2 * (‖⁅X, B⁆‖ * ‖Y‖ + ‖X‖ * ‖⁅Y, B⁆‖) := by
  have h1 : ⁅⁅X, Y⁆, B⁆ = ⁅X, ⁅Y, B⁆⁆ - ⁅Y, ⁅X, B⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h2 : ‖⁅X, ⁅Y, B⁆⁆‖ ≤ 2 * ‖X‖ * ‖⁅Y, B⁆‖ := norm_lie_le_of_le le_rfl le_rfl
  have h3 : ‖⁅Y, ⁅X, B⁆⁆‖ ≤ 2 * ‖Y‖ * ‖⁅X, B⁆‖ := norm_lie_le_of_le le_rfl le_rfl
  rw [h1]
  exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))

end Nested

end ProductFormula
