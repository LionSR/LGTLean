/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Exponential
import LGTLean.Net.PeriodicAverage
import LGTLean.Net.ProductFormula.LocalTerms

/-!
# Trotter error of a local observable

The error of a product formula in the operator norm is proportional to the number of terms of the
Hamiltonian. The error of the time evolution of one observable `O` in the Heisenberg picture is not:
only the terms near `O` matter. This file proves such a bound for any finite family of local terms
`h_a`, `a ∈ T`, that is `h_a` and `h_b` commute unless `r a b`, for a symmetric relation `r` with
`∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`. For a product formula `𝒮` of order `p ≥ 1` for the parts
`A_k = ∑_{grp a = k} h_a`, with contractive exponentials, `∑_{j : k_j = k} |a_j| ≤ c`, and
`N ≥ 8 g c |t|`,

`‖𝒮(t/N)^N O 𝒮(t/N)^{-N} - e^{tH} O e^{-tH}‖ ≤
  c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ∑_a ‖[h_a, O]‖`,

and `∑_a ‖[h_a, O]‖ ≤ 2 ‖O‖ ∑_{a ∈ s} ‖h_a‖` if `O` commutes with every `h_a`, `a ∉ s`. Neither the
number of terms nor the number of parts appears, and the index set and the relation are arbitrary.

The conjugation by `𝒮(t)` is the product formula of the operators `[A_k, ·]` applied to the vector
`O`, so that `ProductFormula.norm_productFormula_sub_exp_smul_le` applies with the seminorm
`X ↦ sup_z ‖[X, z]‖`, `z` running through the path of `O` under the exponentials. It remains to
bound the nested commutators in this seminorm.

* `ψ(X) = sup_z ‖[X, z]‖` obeys `ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))`. The sum of the nested
  commutators of length `p + 1` is then at most `(p+1)! (2g)^p ∑_a ψ(h_a)`
  (`ProductFormula.sum_nestedNorm_le_of_local`).
* `[h_a, z]` changes along an exponential of `A_k` at the rate `[[h_a, A_k], z]`, which involves
  only the terms related to `h_a`. Hence `∑_a ψ(h_a) ≤ ∑_a ‖[h_a, O]‖ + 4 g c |t| ∑_a ψ(h_a)`, a
  Lieb–Robinson bound for the sum of the commutators, in which no distance is needed.

**Comparison with the source.** The source treats interactions on `ℤ^d` that decay as a power
`1/x^α` of the distance, `α > 2d`, and compares `𝒮` with the evolution of the part `H_lc` of the
Hamiltonian in the light cone of the observable (`prop:pf-local-obs`), using a Lieb–Robinson bound
as an input. Its error does not depend on the volume and is polynomial in `t`, but the light cone
has radius proportional to the number `r` of steps, so that, with the best width of the shells, the
bound tends to zero as `r → ∞` only for `p > (α - d)(d - 1)/(α - 2d)`. The bound here has no light
cone: it tends to zero as `N^{-p}` in any dimension, holds for any terms of finite strength `g` (a
power law with `α > d`), and has explicit constants; its dependence on time is exponential,
`e^{8gc|t|}`. The two are not comparable, and the source's proposition is not formalized as stated
(`docs/paper-gaps/cstwz19_local_observables.tex`).

These statements mention no gauge theory and belong in QICLean.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex`, and `app.tex`, lines 199–310.

## Main definitions

* `ProductFormula.adLinear` — `X ↦ [X, ·]`.
* `ProductFormula.OnPath` — the path of a vector under a product of exponentials.
* `ProductFormula.supSeminorm` — `T ↦ sup_{z ∈ P} ‖T z‖`.

## Main results

* `ProductFormula.expProd_adLinear_apply`, `ProductFormula.IsOrder.adLinear` — the conjugation by a
  product formula is a product formula, of the same order.
* `ProductFormula.IsOrder.reverse` — the reversed formula has the same order.
* `ProductFormula.sum_nestedNorm_le_of_local` — nested commutators of local terms in a seminorm that
  obeys the product rule.
* `ProductFormula.norm_conj_productFormula_pow_sub_le` — the error of the conjugation by `N` steps.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le` — the error of a local observable for
  self-adjoint terms in a C*-algebra.
* `ProductFormula.norm_heisenberg_suzuki_pow_sub_le` — the same for Suzuki's formulas.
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

/-! ### Nested commutators measured by a seminorm that obeys the product rule -/

section Nested

/-- The growth of the nested commutators through one of `m` related terms, in the proof of
`sum_nestedNorm_le_of_local`. -/
private def chainWeight {T : Type*} [Fintype T] (r : T → T → Prop) [DecidableRel r]
    (x q : T → ℝ) (g : ℝ) : ℕ → ℕ → T → ℝ
  | 0, _, _ => 0
  | n + 1, m, a => 2 * ((2 * g) ^ n * (m + 1).ascFactorial n) * ∑ b with r a b, q b +
      2 * (m * g) * chainWeight r x q g n (m + 1) a +
      2 * ∑ b with r a b, x b * chainWeight r x q g n (m + 1) b

/-- Moving the weights through a symmetric relation. -/
private theorem sum_mul_sum_related_le {T : Type*} [Fintype T] {r : T → T → Prop} [DecidableRel r]
    (hr : ∀ a b, r a b → r b a) {x f : T → ℝ} {g : ℝ} (hg : ∀ a, ∑ b with r a b, x b ≤ g)
    (hf : ∀ a, 0 ≤ f a) : ∑ a, x a * ∑ b with r a b, f b ≤ g * ∑ a, f a := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun b _ ↦ ?_
  have h1 : ∑ a, x a * (if r a b then f b else 0) = (∑ a with r b a, x a) * f b := by
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h : r a b
    · rw [ite_eq_left h, ite_eq_left (hr a b h)]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hr b a h'), mul_zero, zero_mul]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hg b) (hf b)

variable {T : Type*} [Fintype T] {r : T → T → Prop} [DecidableRel r]

private theorem chainWeight_nonneg {x q : T → ℝ} {g : ℝ} (hx : ∀ a, 0 ≤ x a) (hq : ∀ a, 0 ≤ q a)
    (hg0 : 0 ≤ g) (n m : ℕ) (a : T) : 0 ≤ chainWeight r x q g n m a := by
  induction n generalizing m a with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 : 0 ≤ ∑ b with r a b, q b := sum_nonneg fun b _ ↦ hq b
    have h2 := ih (m + 1) a
    have h3 : 0 ≤ ∑ b with r a b, x b * chainWeight r x q g n (m + 1) b :=
      sum_nonneg fun b _ ↦ mul_nonneg (hx b) (ih (m + 1) b)
    rw [chainWeight]
    positivity

private theorem sum_mul_chainWeight_le (hr : ∀ a b, r a b → r b a) {x q : T → ℝ} {g : ℝ}
    (hx : ∀ a, 0 ≤ x a) (hq : ∀ a, 0 ≤ q a) (hg0 : 0 ≤ g) (hg : ∀ a, ∑ b with r a b, x b ≤ g)
    (n m : ℕ) : ∑ a, x a * chainWeight r x q g n m a ≤
      (2 * g) ^ n * (n * (m + 1).ascFactorial (n - 1)) * ∑ a, q a := by
  induction n generalizing m with
  | zero => simp [chainWeight]
  | succ n ih =>
    set w := chainWeight r x q g n (m + 1)
    have h1 := sum_mul_sum_related_le hr hg hq
    have h2 := sum_mul_sum_related_le hr hg fun a ↦
      mul_nonneg (hx a) (chainWeight_nonneg (r := r) hx hq hg0 n (m + 1) a)
    have h3 := ih (m + 1)
    have h4 : ((m : ℝ) + 1) * (n * (m + 1 + 1).ascFactorial (n - 1)) =
        n * (m + 1).ascFactorial n := by
      rcases n with - | n
      · simp
      · rw [Nat.add_sub_cancel, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
        push_cast
        ring
    set D : ℝ := (2 * g) ^ n * (m + 1).ascFactorial n with hD
    have hD0 : 0 ≤ D := by positivity
    calc ∑ a, x a * chainWeight r x q g (n + 1) m a
        = 2 * D * ∑ a, x a * ∑ b with r a b, q b + 2 * (m * g) * ∑ a, x a * w a +
            2 * ∑ a, x a * ∑ b with r a b, x b * w b := by
          simp only [chainWeight, mul_sum (s := univ), ← sum_add_distrib]
          exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ 2 * D * (g * ∑ a, q a) + 2 * (m * g) * ∑ a, x a * w a +
            2 * (g * ∑ a, x a * w a) := by gcongr
      _ = 2 * g * D * ∑ a, q a + 2 * g * (m + 1) * ∑ a, x a * w a := by ring
      _ ≤ 2 * g * D * ∑ a, q a + 2 * g * (m + 1) *
            ((2 * g) ^ n * (n * (m + 1 + 1).ascFactorial (n - 1)) * ∑ a, q a) := by gcongr
      _ = 2 * g * D * ∑ a, q a + 2 * g * (2 * g) ^ n *
            ((m + 1) * (n * (m + 1 + 1).ascFactorial (n - 1))) * ∑ a, q a := by ring
      _ = _ := by
          rw [h4, hD, Nat.add_sub_cancel, pow_succ]
          push_cast
          ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {h : T → 𝔸} {ψ : Seminorm ℝ 𝔸}
  (hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y))
  (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
include hψ hc hg

private theorem nestedNorm_le_chainWeight (hg0 : 0 ≤ g) (n : ℕ) {m : ℕ} {s : Finset T}
    (hs : s.card ≤ m) {X : 𝔸} (hX : ∀ b, (∀ a ∈ s, ¬r a b) → Commute (h b) X) :
    nestedNorm ψ h (fun _ ↦ 1) n X ≤ ψ X * ((2 * g) ^ n * m.ascFactorial n) +
      ‖X‖ * ∑ a ∈ s, chainWeight r (fun a ↦ ‖h a‖) (fun a ↦ ψ (h a)) g n m a := by
  classical
  induction n generalizing m s X with
  | zero => simp [nestedNorm, chainWeight]
  | succ n ih =>
    set D : ℝ := (2 * g) ^ n * (m + 1).ascFactorial n with hD
    set w := chainWeight r (fun a ↦ ‖h a‖) (fun a ↦ ψ (h a)) g n (m + 1) with hw
    have hw0 : ∀ a, 0 ≤ w a := chainWeight_nonneg (r := r) (fun a ↦ norm_nonneg (h a))
      (fun a ↦ apply_nonneg ψ (h a)) hg0 n (m + 1)
    have hD0 : 0 ≤ D := by positivity
    have hψ0 : 0 ≤ ψ X := apply_nonneg ψ X
    have hW : 0 ≤ ∑ a ∈ s, w a := sum_nonneg fun a _ ↦ hw0 a
    set C : ℝ := 2 * D * ψ X + 2 * ‖X‖ * ∑ a ∈ s, w a with hC
    have hC0 : 0 ≤ C := by positivity
    have h1 : ∀ b, nestedNorm ψ h (fun _ ↦ 1) n ⁅h b, X⁆ ≤
        (if ∃ a ∈ s, r a b then ψ (h b) else 0) * (2 * D * ‖X‖) +
          (if ∃ a ∈ s, r a b then ‖h b‖ else 0) * C +
          (if ∃ a ∈ s, r a b then ‖h b‖ * w b else 0) * (2 * ‖X‖) := fun b ↦ by
      split_ifs with hb
      · refine (ih (m := m + 1) (s := insert b s) ((card_insert_le _ _).trans (by omega))
          fun c hcs ↦ ?_).trans ?_
        · have h2 : Commute (h c) (h b) := (hc b c (hcs b (mem_insert_self b s))).symm
          have h3 : Commute (h c) X := hX c fun a ha ↦ hcs a (mem_insert_of_mem ha)
          rw [Ring.lie_def]
          exact (h2.mul_right h3).sub_right (h3.mul_right h2)
        · have h4 : ∑ a ∈ insert b s, w a ≤ w b + ∑ a ∈ s, w a := by
            by_cases hbs : b ∈ s
            · rw [Finset.insert_eq_of_mem hbs]
              exact le_add_of_nonneg_left (hw0 b)
            · rw [sum_insert hbs]
          have h5 : ‖⁅h b, X⁆‖ ≤ 2 * ‖h b‖ * ‖X‖ := norm_lie_le_of_le le_rfl le_rfl
          calc _ ≤ 2 * (ψ (h b) * ‖X‖ + ‖h b‖ * ψ X) * D +
                2 * ‖h b‖ * ‖X‖ * (w b + ∑ a ∈ s, w a) := by
                refine add_le_add (mul_le_mul_of_nonneg_right (hψ _ _) hD0)
                  (mul_le_mul h5 h4 (sum_nonneg fun a _ ↦ hw0 a) (by positivity))
            _ = _ := by rw [hC]; ring
      · push Not at hb
        rw [(hX b hb).lie_eq, nestedNorm_zero]
        simp
    have h2 : ∑ b, (if ∃ a ∈ s, r a b then ‖h b‖ else 0) ≤ m * g := by
      refine ((sum_exists_related_le (fun b ↦ norm_nonneg (h b)) s).trans
        (sum_le_sum fun a _ ↦ hg a)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hg0
    have h3 : (m : ℝ) * (m + 1).ascFactorial n = m.ascFactorial (n + 1) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      push_cast
      rfl
    have h4 := sum_exists_related_le (r := r) (fun b ↦ apply_nonneg ψ (h b)) s
    have h5 := sum_exists_related_le (r := r) (fun b ↦ mul_nonneg (norm_nonneg (h b)) (hw0 b)) s
    simp only [nestedNorm, one_mul]
    refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
    calc _ ≤ (∑ a ∈ s, ∑ b with r a b, ψ (h b)) * (2 * D * ‖X‖) + m * g * C +
          (∑ a ∈ s, ∑ b with r a b, ‖h b‖ * w b) * (2 * ‖X‖) := by gcongr
      _ = _ := by
          have h6 : ∑ a ∈ s, chainWeight r (fun a ↦ ‖h a‖) (fun a ↦ ψ (h a)) g (n + 1) m a =
              2 * D * ∑ a ∈ s, ∑ b with r a b, ψ (h b) + 2 * (m * g) * ∑ a ∈ s, w a +
                2 * ∑ a ∈ s, ∑ b with r a b, ‖h b‖ * w b := by
            simp only [chainWeight, sum_add_distrib, mul_sum (s := s)]
            rfl
          rw [h6, ← h3, hC, hD, pow_succ]
          ring

/-- **The nested commutators of a sum of local terms, measured by a seminorm that obeys the product
rule** `ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))`, such as `ψ(X) = ‖[X, B]‖`. If `h_a` and `h_b` commute
unless `r a b`, the relation is symmetric and `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, then
`∑_{a_1, …, a_{p+1}} ψ([h_{a_{p+1}}, … [h_{a_2}, h_{a_1}]]) ≤ (p+1)! (2g)^p ∑_a ψ(h_a)`. The right
side involves only the terms on which `ψ` does not vanish. -/
theorem sum_nestedNorm_le_of_local (hr : ∀ a b, r a b → r b a) (p : ℕ) :
    ∑ a, nestedNorm ψ h (fun _ ↦ 1) p (h a) ≤ (p + 1)! * (2 * g) ^ p * ∑ a, ψ (h a) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · simp
  have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ norm_nonneg (h b)).trans (hg a₀)
  refine (sum_le_sum fun a _ ↦ nestedNorm_le_chainWeight hψ hc hg hg0 p (m := 1) (s := {a})
    (by simp) fun b hb ↦ (hc a b (hb a (mem_singleton_self a))).symm).trans ?_
  simp only [sum_singleton]
  rw [sum_add_distrib, ← sum_mul]
  refine (add_le_add le_rfl (sum_mul_chainWeight_le hr (fun a ↦ norm_nonneg (h a))
    (fun a ↦ apply_nonneg ψ (h a)) hg0 hg p 1)).trans_eq ?_
  have h1 : (p : ℝ) * (1 + 1).ascFactorial (p - 1) = p * p ! := by
    rcases p with - | p
    · simp
    · rw [Nat.add_sub_cancel, Nat.ascFactorial_eq_div, Nat.factorial_one, Nat.div_one,
        add_comm 1 p]
  rw [h1, Nat.one_ascFactorial, Nat.factorial_succ]
  push_cast
  ring

end Nested

/-! ### The error of a local observable -/

section Observable

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsBoundedSMul (E →L[ℝ] E) E :=
  .of_norm_smul_le fun T y ↦ T.le_opNorm y

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsScalarTower ℝ (E →L[ℝ] E) E :=
  ⟨fun _ _ _ ↦ rfl⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
/-- `‖[[X, Y], B]‖ ≤ 2 (‖[X, B]‖ ‖Y‖ + ‖X‖ ‖[Y, B]‖)`. -/
private theorem norm_lie_lie_le (X Y B : 𝔸) :
    ‖⁅⁅X, Y⁆, B⁆‖ ≤ 2 * (‖⁅X, B⁆‖ * ‖Y‖ + ‖X‖ * ‖⁅Y, B⁆‖) := by
  have h1 : ⁅⁅X, Y⁆, B⁆ = ⁅X, ⁅Y, B⁆⁆ - ⁅Y, ⁅X, B⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h2 : ‖⁅X, ⁅Y, B⁆⁆‖ ≤ 2 * ‖X‖ * ‖⁅Y, B⁆‖ := norm_lie_le_of_le le_rfl le_rfl
  have h3 : ‖⁅Y, ⁅X, B⁆⁆‖ ≤ 2 * ‖Y‖ * ‖⁅X, B⁆‖ := norm_lie_le_of_le le_rfl le_rfl
  rw [h1]
  exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))

/-- The nested norms of the commutators with the `A_k`. -/
private theorem nestedNorm_adLinear {κ : Type*} [Fintype κ] (ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸))
    (A : κ → 𝔸) (c : κ → ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν (fun k ↦ adLinear 𝔸 (A k)) c n (adLinear 𝔸 X) =
      nestedNorm (ν.comp (adLinear 𝔸)) A c n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [nestedNorm, ← adLinear_lie, ih]

variable [CompleteSpace 𝔸] {T κ : Type*} [Fintype T] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ}
  {r : T → T → Prop} [DecidableRel r] (hc : ∀ a b, ¬r a b → Commute (h a) (h b))
  (hA : ∀ k, ExpGrowth (∑ a with grp a = k, h a) 0)
include hc hA

/-- The commutators with the terms along the path of `y` under the conjugations of a product
formula, in terms of a bound `v` for them along the whole path. -/
private theorem norm_lie_onPath_le {t₀ t : ℝ} (ht : |t| ≤ t₀) {v : T → ℝ} (hv : ∀ a, 0 ≤ v a)
    {l : List (ℝ × κ)} {y z : 𝔸}
    (hz : OnPath t (exponents (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l) y z)
    (hw : ∀ w, OnPath t (exponents (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l) y w →
      ∀ a, ‖⁅h a, w⁆‖ ≤ v a) (a : T) :
    ‖⁅h a, z⁆‖ ≤ ‖⁅h a, y⁆‖ +
      t₀ * ∑ b with r a b, weight l (grp b) * (2 * (v a * ‖h b‖ + ‖h a‖ * v b)) := by
  have ht0 : 0 ≤ t₀ := (abs_nonneg t).trans ht
  have hq : ∀ b, 0 ≤ 2 * (v a * ‖h b‖ + ‖h a‖ * v b) := fun b ↦ by
    have := hv a
    have := hv b
    positivity
  have hpart : ∀ (k : κ) (w : 𝔸), (∀ a, ‖⁅h a, w⁆‖ ≤ v a) →
      ‖⁅⁅h a, ∑ b with grp b = k, h b⁆, w⁆‖ ≤
        ∑ b with r a b, if k = grp b then 2 * (v a * ‖h b‖ + ‖h a‖ * v b) else 0 := by
    intro k w hw
    have h1 : ⁅⁅h a, ∑ b with grp b = k, h b⁆, w⁆ =
        ∑ b, if k = grp b then ⁅⁅h a, h b⁆, w⁆ else 0 := by
      simp only [Ring.lie_def, mul_sum, sum_mul, ← sum_sub_distrib]
      rw [sum_filter]
      exact sum_congr rfl fun b _ ↦ by simp only [eq_comm]
    rw [h1, sum_filter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
    by_cases hk : k = grp b
    · rw [ite_eq_left hk, ite_eq_left hk]
      by_cases hab : r a b
      · rw [ite_eq_left hab]
        refine (norm_lie_lie_le _ _ _).trans ?_
        have h2 := hw a
        have h3 := hw b
        gcongr
      · rw [ite_eq_right hab, (hc a b hab).lie_eq, Ring.lie_def]
        simp
    · simp [hk]
  induction l generalizing y with
  | nil =>
    cases hz
    simp
  | cons x l ih =>
    have hX : ExpGrowth (x.1 • adLinear 𝔸 (∑ a with grp a = x.2, h a)) 0 := by
      simpa using (hA x.2).adLinear.smul x.1
    have hseg : ∀ θ : ℝ, |θ| ≤ t₀ → (∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
        ‖⁅h b, exp ((θ * s) • x.1 • adLinear 𝔸 (∑ a with grp a = x.2, h a)) • y⁆‖ ≤ v b) →
        ‖⁅h a, exp (θ • x.1 • adLinear 𝔸 (∑ a with grp a = x.2, h a)) • y⁆‖ ≤ ‖⁅h a, y⁆‖ +
          t₀ * ∑ b with r a b, (if x.2 = grp b then |x.1| else 0) *
            (2 * (v a * ‖h b‖ + ‖h a‖ * v b)) := by
      intro θ hθ hs
      refine (norm_smul_exp_smul_le (T := adLinear 𝔸 (h a)) hX fun s hs' ↦ ?_).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hθ
          (sum_nonneg fun b _ ↦ mul_nonneg (by split_ifs <;> positivity) (hq b))))
      have h1 : ⁅adLinear 𝔸 (h a), x.1 • adLinear 𝔸 (∑ a with grp a = x.2, h a)⁆ =
          x.1 • adLinear 𝔸 ⁅h a, ∑ a with grp a = x.2, h a⁆ := by
        rw [adLinear_lie]
        simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [h1, smul_assoc, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hpart x.2 _ (hs s hs')) (abs_nonneg _)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    have hsplit : t₀ * ∑ b with r a b, weight (x :: l) (grp b) *
          (2 * (v a * ‖h b‖ + ‖h a‖ * v b)) =
        t₀ * ∑ b with r a b, (if x.2 = grp b then |x.1| else 0) *
            (2 * (v a * ‖h b‖ + ‖h a‖ * v b)) +
          t₀ * ∑ b with r a b, weight l (grp b) * (2 * (v a * ‖h b‖ + ‖h a‖ * v b)) := by
      rw [← mul_add, ← sum_add_distrib]
      simp only [weight_cons, add_mul]
    have hrest : 0 ≤ t₀ * ∑ b with r a b, weight l (grp b) *
        (2 * (v a * ‖h b‖ + ‖h a‖ * v b)) :=
      mul_nonneg ht0 (sum_nonneg fun b _ ↦ mul_nonneg (weight_nonneg l _) (hq b))
    rw [hsplit]
    cases hz with
    | @here _ _ _ u hu =>
      have h1 := hseg (t * u) (by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_right (abs_nonneg t) hu.2).trans ht) fun s hs b ↦
          hw _ (by
            rw [mul_assoc]
            exact .here ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_right hu.1 hs.2).trans hu.2⟩) b
      linarith
    | later hz =>
      have h1 := hseg t ht fun s hs b ↦ hw _ (.here hs) b
      have h2 := ih hz fun w hw' ↦ hw w hw'.later
      linarith

variable {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g) (hr : ∀ a b, r a b → r b a)
  {l : List (ℝ × κ)} {c : ℝ} (hc0 : 0 ≤ c) (hl : ∀ k, weight l k ≤ c)
include hg hr hc0 hl

/-- One step of a product formula, as conjugation. -/
private theorem norm_conj_step_le [Finite κ] (hg0 : 0 ≤ g) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p) {τ : ℝ}
    (hτ : 8 * g * c * |τ| ≤ 1) (B : 𝔸) :
    ‖(productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l τ -
        exp (τ • adLinear 𝔸 (∑ a, h a))) • B‖ ≤
      c * p ! * (2 * g * c) ^ p * |τ| ^ (p + 1) *
        (Real.exp (8 * g * c * |τ|) * ∑ a, ‖⁅h a, B⁆‖) ∧
    ∑ a, ‖⁅h a, productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l τ • B⁆‖ ≤
      Real.exp (8 * g * c * |τ|) * ∑ a, ‖⁅h a, B⁆‖ := by
  have := Fintype.ofFinite κ
  set L := exponents (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l with hL
  have hLg : ∀ X ∈ L, ExpGrowth X 0 := by
    intro X hX
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hX
    simpa using (hA x.2).adLinear.smul x.1
  set P : Set 𝔸 := {z | ∃ u ∈ Icc (0 : ℝ) 1, OnPath (τ * u) L B z} with hPdef
  have hP : ∀ z ∈ P, ‖z‖ ≤ ‖B‖ := fun z ⟨u, _, hz⟩ ↦ hz.norm_le hLg
  have hPe : productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l τ • B ∈ P :=
    ⟨1, right_mem_Icc.mpr zero_le_one, by rw [mul_one]; exact onPath_end τ L B⟩
  set ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸) := supSeminorm (𝔸 →L[ℝ] 𝔸) P with hν
  set ψ : Seminorm ℝ 𝔸 := ν.comp (adLinear 𝔸) with hψdef
  have hle : ∀ X, ∀ z ∈ P, ‖⁅X, z⁆‖ ≤ ψ X := fun X z hz ↦
    norm_smul_le_supSeminorm hP (adLinear 𝔸 X) hz
  have hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y) := fun X Y ↦
    supSeminorm_le ⟨_, hPe⟩ hP fun z hz ↦ (norm_lie_lie_le X Y z).trans (by
      have h1 := hle X z hz
      have h2 := hle Y z hz
      gcongr)
  -- the commutators along the path
  have hsum : ∑ a, ψ (h a) ≤ Real.exp (8 * g * c * |τ|) * ∑ a, ‖⁅h a, B⁆‖ := by
    have h1 : ∀ a, ψ (h a) ≤ ‖⁅h a, B⁆‖ +
        |τ| * ∑ b with r a b, c * (2 * (ψ (h a) * ‖h b‖ + ‖h a‖ * ψ (h b))) := fun a ↦ by
      refine supSeminorm_le ⟨_, hPe⟩ hP fun z ⟨u, hu, hz⟩ ↦ ?_
      refine (norm_lie_onPath_le hc hA (t₀ := |τ|) (by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact mul_le_of_le_one_right (abs_nonneg τ) hu.2) (fun a ↦ apply_nonneg ψ (h a)) hz
        (fun w hw a ↦ hle (h a) w ⟨u, hu, hw⟩) a).trans ?_
      gcongr
      exact hl _
    have h2 : ∑ a, ∑ b with r a b, c * (2 * (ψ (h a) * ‖h b‖ + ‖h a‖ * ψ (h b))) ≤
        4 * g * c * ∑ a, ψ (h a) := by
      have h3 := sum_mul_sum_related_le hr hg fun a ↦ apply_nonneg ψ (h a)
      have h4 : ∑ a, ψ (h a) * ∑ b with r a b, ‖h b‖ ≤ (∑ a, ψ (h a)) * g := by
        rw [sum_mul]
        exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hg a) (apply_nonneg ψ _)
      calc _ = 2 * c * (∑ a, ψ (h a) * ∑ b with r a b, ‖h b‖ +
            ∑ a, ‖h a‖ * ∑ b with r a b, ψ (h b)) := by
            simp only [mul_add, mul_sum, sum_add_distrib]
            congr 1 <;> exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
        _ ≤ 2 * c * ((∑ a, ψ (h a)) * g + g * ∑ a, ψ (h a)) := by gcongr
        _ = _ := by ring
    have h5 := sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h1 a
    rw [sum_add_distrib, ← mul_sum] at h5
    set W := ∑ a, ψ (h a)
    have h6 : 0 ≤ W := sum_nonneg fun a _ ↦ apply_nonneg ψ (h a)
    set ρ := 4 * g * c * |τ| with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have h7 : W * (1 - ρ) ≤ ∑ a, ‖⁅h a, B⁆‖ := by
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg τ)
      rw [hρ]
      linarith
    have h8 : 1 ≤ Real.exp (2 * ρ) * (1 - ρ) := by
      have h9 := Real.add_one_le_exp (2 * ρ)
      have h10 : ρ ≤ 1 / 2 := by rw [hρ]; linarith
      nlinarith
    calc W ≤ W * (Real.exp (2 * ρ) * (1 - ρ)) := le_mul_of_one_le_right h6 h8
      _ = Real.exp (2 * ρ) * (W * (1 - ρ)) := by ring
      _ ≤ Real.exp (2 * ρ) * ∑ a, ‖⁅h a, B⁆‖ := by gcongr
      _ = _ := by rw [hρ]; ring_nf
  refine ⟨?_, (sum_le_sum fun a _ ↦ hle (h a) _ hPe).trans hsum⟩
  have hS' : IsOrder (productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l)
      (adLinear 𝔸 (∑ a, h a)) p := by
    have h1 := IsOrder.adLinear hS
    rwa [show (exponents (fun k ↦ ∑ a with grp a = k, h a) l).map (adLinear 𝔸) = L by
      simp [hL, exponents]] at h1
  have h1 := norm_productFormula_sub_exp_smul_le (E := 𝔸) (ω := fun _ ↦ 0) (ν := ν) (y := B)
    (M := 1) (t := τ) (fun k ↦ by simpa using (hA k).adLinear) hl hp hS'
    ContinuousLinearMap.norm_id_le zero_le_one fun u hu ↦ by
      have h2 := pathBound_of_onPath (ν := ν) (t := τ * u) (r := L) (y := B)
        fun z hz T ↦ norm_smul_le_supSeminorm hP T ⟨u, hu, hz⟩
      have h3 : (l.map fun x ↦ |x.1| * (0 : ℝ)) = L.map fun _ ↦ 0 := by
        rw [hL, exponents, List.map_map]
        exact List.map_congr_left fun x _ ↦ mul_zero _
      rwa [h3]
  refine h1.trans ?_
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one]
  have h2 : ∑ k, nestedNorm ν (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) (fun _ ↦ 1) p
      (adLinear 𝔸 (∑ a with grp a = k, h a)) ≤ (p + 1)! * (2 * g) ^ p * ∑ a, ψ (h a) := by
    simp only [nestedNorm_adLinear]
    exact (sum_nestedNorm_parts_le ψ h grp p).trans (sum_nestedNorm_le_of_local hψ hc hg hr p)
  calc _ ≤ c ^ (p + 1) / (p + 1) * |τ| ^ (p + 1) * ((p + 1)! * (2 * g) ^ p *
        (Real.exp (8 * g * c * |τ|) * ∑ a, ‖⁅h a, B⁆‖)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring

private theorem norm_conj_pow_sub_le_aux [Finite κ] (hg0 : 0 ≤ g) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p) {t : ℝ}
    {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * c * |t| ≤ N) (B : 𝔸) :
    ‖productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l (t / N) ^ N • B -
        exp ((t / N) • adLinear 𝔸 (∑ a, h a)) ^ N • B‖ ≤
      c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * c * |t|) *
        ∑ a, ‖⁅h a, B⁆‖ := by
  have := Fintype.ofFinite κ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  set τ := t / N with hτdef
  set U := productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l τ with hU
  have hτ : |τ| = |t| / N := by rw [hτdef, abs_div, Nat.abs_cast]
  have hτ1 : 8 * g * c * |τ| ≤ 1 := by
    rw [hτ, ← mul_div_assoc]
    exact (div_le_one hN').mpr hN
  set q := Real.exp (8 * g * c * |τ|) with hq
  set W := ∑ a, ‖⁅h a, B⁆‖ with hW
  have hW0 : 0 ≤ W := sum_nonneg fun a _ ↦ norm_nonneg _
  have hq1 : 1 ≤ q := Real.one_le_exp (by positivity)
  have hstep := norm_conj_step_le hc hA hg hr hc0 hl hg0 hp hS hτ1
  have hpow : ∀ m, ∑ a, ‖⁅h a, U ^ m • B⁆‖ ≤ q ^ m * W := fun m ↦ by
    induction m with
    | zero => simp [hW]
    | succ m ih =>
      rw [pow_succ', mul_smul, pow_succ', mul_assoc]
      exact (hstep (U ^ m • B)).2.trans (by gcongr)
  have hH : ExpGrowth (adLinear 𝔸 (∑ a, h a)) 0 := by
    have h1 : (exponents (fun k ↦ ∑ a with grp a = k, h a) l).sum = ∑ a, h a :=
      (isOrder_one_iff _ _).mp (hS.mono hp)
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
    · have : IsEmpty T := ⟨fun a ↦ hκ.elim (grp a)⟩
      refine expGrowth_zero_iff.mpr fun u ↦ ?_
      rw [univ_eq_empty, sum_empty, map_zero, smul_zero, exp_zero]
      exact ContinuousLinearMap.norm_id_le
    · have h2 := expGrowth_sum (hA k).norm_one_le (expGrowth_exponents hA l)
      rw [h1] at h2
      simpa using h2.adLinear
  refine (norm_pow_smul_sub_pow_smul_le (expGrowth_zero_iff.mp hH τ) B N).trans ?_
  set K := c * p ! * (2 * g * c) ^ p * |τ| ^ (p + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hle : ∀ m ∈ range N, ‖(U - exp (τ • adLinear 𝔸 (∑ a, h a))) • U ^ m • B‖ ≤
      K * (q ^ N * W) := fun m hm ↦ by
    refine (hstep (U ^ m • B)).1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    calc _ ≤ q * (q ^ m * W) := by gcongr; exact hpow m
      _ = q ^ (m + 1) * W := by ring
      _ ≤ q ^ N * W := by
          gcongr
          exact Nat.succ_le_of_lt (mem_range.mp hm)
  refine (sum_le_card_nsmul _ _ _ hle).trans_eq ?_
  rw [card_range, nsmul_eq_mul, hq, ← Real.exp_natCast_mul, hK, hτ, div_pow, pow_succ (N : ℝ)]
  have h3 : (N : ℝ) * (8 * g * c * (|t| / N)) = 8 * g * c * |t| := by field_simp
  rw [h3]
  field_simp

/-- **The error of a product formula on one observable, for a sum of local terms.** Let `h_a`,
`a ∈ T`, be finitely many elements of a complete normed algebra such that `h_a` and `h_b` commute
unless `r a b`, for a symmetric relation `r` with `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, and let
the terms be grouped into parts `A_k = ∑_{grp a = k} h_a` such that every `e^{uA_k}`, `u` real, is a
contraction. Let the product formula `𝒮` of the list `l` have order `p ≥ 1` for `H = ∑_a h_a`, with
`∑_{j : k_j = k} |a_j| ≤ c` for every `k`. Then `N ≥ 8 g c |t|` steps satisfy, for every element
`B`,

`‖𝒮(t/N)^N B 𝒮(t/N)^{-N} - e^{tH} B e^{-tH}‖ ≤
  c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ∑_a ‖[h_a, B]‖`,

where the inverse of `𝒮(t/N)` is the formula of the reversed list at `-t/N`. The right side does not
involve the number of terms: only the terms that do not commute with `B` contribute. -/
theorem norm_conj_productFormula_pow_sub_le [Finite κ] {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p) {t : ℝ}
    {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * c * |t| ≤ N) (B : 𝔸) :
    ‖productFormula (fun k ↦ ∑ a with grp a = k, h a) l (t / N) ^ N * B *
          productFormula (fun k ↦ ∑ a with grp a = k, h a) l.reverse (-(t / N)) ^ N -
        exp (t • ∑ a, h a) * B * exp ((-t) • ∑ a, h a)‖ ≤
      c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * c * |t|) *
        ∑ a, ‖⁅h a, B⁆‖ := by
  set S := productFormula (fun k ↦ ∑ a with grp a = k, h a) l (t / N) with hSdef
  set S' := productFormula (fun k ↦ ∑ a with grp a = k, h a) l.reverse (-(t / N)) with hS'def
  have hU : ∀ (m : ℕ) (B : 𝔸),
      productFormula (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l (t / N) ^ m • B =
        S ^ m * B * S' ^ m := fun m B ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := expProd_adLinear_apply (exponents (fun k ↦ ∑ a with grp a = k, h a) l) (t / N)
        (S ^ m * B * S' ^ m)
      rw [← exponents_reverse, show (exponents (fun k ↦ ∑ a with grp a = k, h a) l).map
        (adLinear 𝔸) = exponents (fun k ↦ adLinear 𝔸 (∑ a with grp a = k, h a)) l by
          simp [exponents]] at h1
      rw [pow_succ', mul_smul, ih]
      refine h1.trans ?_
      rw [pow_succ', pow_succ]
      simp only [mul_assoc]
      rfl
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hV : exp ((t / N) • adLinear 𝔸 (∑ a, h a)) ^ N • B =
      exp (t • ∑ a, h a) * B * exp ((-t) • ∑ a, h a) := by
    let _ : NormedAlgebra ℚ (𝔸 →L[ℝ] 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hN'.ne']
    exact exp_smul_adLinear_apply _ t B
  rw [← hU, ← hV]
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · refine (norm_conj_pow_sub_le_aux hc hA (g := 0) (fun a ↦ hT.elim a) hr hc0 hl le_rfl hp hS hN0
      (by simp) B).trans_eq ?_
    simp
  · exact norm_conj_pow_sub_le_aux hc hA hg hr hc0 hl
      ((sum_nonneg fun b _ ↦ norm_nonneg (h b)).trans (hg a₀)) hp hS hN0 hN B

end Observable

/-! ### Self-adjoint terms in a C*-algebra -/

section SelfAdjoint

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- The adjoint of a product formula for skew-adjoint elements. -/
theorem star_productFormula_neg_I_smul {κ : Type*} {A : κ → 𝔸} (hA : ∀ k, IsSelfAdjoint (A k))
    (l : List (ℝ × κ)) (t : ℝ) :
    star (productFormula (fun k ↦ (-Complex.I) • A k) l t) =
      productFormula (fun k ↦ (-Complex.I) • A k) l.reverse (-t) := by
  have h1 : ∀ (k : κ) (u : ℝ), star (exp (u • (-Complex.I) • A k)) =
      exp ((-u) • (-Complex.I) • A k) := fun k u ↦ by
    rw [star_exp, star_smul, star_smul, (hA k).star_eq, star_trivial]
    simp
  induction l with
  | nil => simp [productFormula]
  | cons x l ih =>
    have h2 := h1 x.2 (t * x.1)
    rw [List.reverse_cons, productFormula_append, ← ih]
    simp only [productFormula, exponents_cons, exponents_nil, expProd_cons, expProd_nil, one_mul,
      star_mul, smul_smul _ x.1]
    rw [h2, neg_mul]

variable {T κ : Type*} [Fintype T] [Finite κ] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ}
  {r : T → T → Prop} [DecidableRel r]

/-- **The error of a product formula in the Heisenberg picture, independent of the volume.** Let
`h_a`, `a ∈ T`, be finitely many elements of a C*-algebra such that `h_a` and `h_b` commute unless
`r a b`, for a symmetric relation `r` with `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, and let the
parts `∑_{grp a = k} h_a` be self-adjoint. Let `𝒮` be a product formula of order `p ≥ 1` for these
parts of `H = ∑_a h_a`, with `∑_{j : k_j = k} |a_j| ≤ c` for every `k`, and let the observable `O`
commute with every `h_a`, `a ∉ s`. Then `N ≥ 8 g c |t|` steps satisfy

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤
  2 c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ‖O‖ ∑_{a ∈ s} ‖h_a‖`.

The number of terms does not appear. -/
theorem norm_heisenberg_productFormula_pow_sub_le
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hr : ∀ a b, r a b → r b a) {l : List (ℝ × κ)} {c : ℝ} (hc0 : 0 ≤ c)
    (hl : ∀ k, weight l k ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l)
      ((-Complex.I) • ∑ a, h a) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * c * |t| ≤ N)
    {O : 𝔸} {s : Finset T} (hO : ∀ a ∉ s, Commute (h a) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * c * |t|) *
        (‖O‖ * ∑ a ∈ s, ‖h a‖) := by
  have hn : ∀ X : 𝔸, ‖(-Complex.I) • X‖ = ‖X‖ := fun X ↦ by simp [norm_smul]
  have hrev := IsOrder.reverse hS
  rw [← exponents_reverse] at hrev
  simp only [smul_sum] at hS hrev ⊢
  have h1 := norm_conj_productFormula_pow_sub_le (h := fun a ↦ (-Complex.I) • h a) (grp := grp)
    (r := r) (t := -t) (N := N) (l := l.reverse) (p := p) (g := g) (c := c)
    (fun a b hab ↦ ((hc a b hab).smul_left _).smul_right _)
    (fun k ↦ by simpa only [smul_sum] using expGrowth_neg_I_smul (hh k))
    (by simpa only [hn] using hg) hr hc0 (fun k ↦ by rw [weight_reverse]; exact hl k) hp hrev hN0
    (by rwa [abs_neg]) O
  have h2 := star_productFormula_neg_I_smul hh l (t / N)
  simp only [smul_sum] at h2
  rw [List.reverse_reverse, neg_div, neg_neg, ← h2, ← star_pow, abs_neg, neg_neg] at h1
  have h3 : ∀ u : ℝ, u • ∑ a, (-Complex.I) • h a = ∑ a, (-Complex.I * u) • h a := fun u ↦ by
    rw [smul_sum]
    exact sum_congr rfl fun a _ ↦ by rw [← Complex.coe_smul, smul_smul, mul_comm]
  rw [h3, h3] at h1
  have h4 : ∀ u : ℂ, u • ∑ a, h a = ∑ a, u • h a := fun u ↦ smul_sum
  refine le_trans (le_of_eq ?_) (h1.trans ?_)
  · push_cast
    simp only [neg_mul, mul_neg, neg_neg]
  · have h5 : ∑ a, ‖⁅(-Complex.I) • h a, O⁆‖ ≤ 2 * (‖O‖ * ∑ a ∈ s, ‖h a‖) := by
      have h6 : ∀ a, ‖⁅(-Complex.I) • h a, O⁆‖ = ‖⁅h a, O⁆‖ := fun a ↦ by
        rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, hn, Ring.lie_def]
      simp only [h6]
      rw [← sum_subset (subset_univ s) fun a _ ha ↦ by rw [(hO a ha).lie_eq, norm_zero],
        mul_sum, mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      exact (norm_lie_le_of_le le_rfl le_rfl).trans_eq (by ring)
    rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
    · simp [Finset.eq_empty_of_isEmpty s]
    have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ norm_nonneg (h b)).trans (hg a₀)
    exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq (by ring)

/-- **Suzuki's formulas in the Heisenberg picture.** For local terms with self-adjoint parts as in
`norm_heisenberg_productFormula_pow_sub_le`, any order `order` of the parts, and `c = (7/3)^k`,
`N ≥ 8 g c |t|` steps of `𝒮_{2k+2}` have error at most
`2 c (2k+2)! (2gc)^{2k+2} |t|^{2k+3}/N^{2k+2} e^{8gc|t|} ‖O‖ ∑_{a ∈ s} ‖h_a‖` on an observable `O`
that commutes with every `h_a`, `a ∉ s`. -/
theorem norm_heisenberg_suzuki_pow_sub_le [Fintype κ]
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hr : ∀ a b, r a b → r b a) {order : List κ} (horder : order.Perm univ.toList) (k : ℕ)
    {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * (7 / 3) ^ k * |t| ≤ N)
    {O : 𝔸} {s : Finset T} (hO : ∀ a ∉ s, Commute (h a) O) :
    ‖star (productFormula (fun j ↦ (-Complex.I) • ∑ a with grp a = j, h a) (suzukiList order k)
          (t / N) ^ N) * O *
          productFormula (fun j ↦ (-Complex.I) • ∑ a with grp a = j, h a) (suzukiList order k)
            (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * (7 / 3) ^ k * (2 * k + 2)! * (2 * g * (7 / 3) ^ k) ^ (2 * k + 2) *
        (|t| ^ (2 * k + 3) / N ^ (2 * k + 2)) * Real.exp (8 * g * (7 / 3) ^ k * |t|) *
          (‖O‖ * ∑ a ∈ s, ‖h a‖) := by
  have hcount : ∀ j, order.count j = 1 := fun j ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ j))]
  have hS := isOrder_suzukiList (fun j ↦ (-Complex.I) • ∑ a with grp a = j, h a) order k
  rw [gen_smul, gen_eq_sum _ horder, sum_fiberwise univ grp h] at hS
  exact norm_heisenberg_productFormula_pow_sub_le hh hc hg hr (by positivity) (fun j ↦ by
    simpa [hcount j] using weight_suzukiList_le order k j) (by omega) hS hN0 hN hO

end SelfAdjoint

end ProductFormula
