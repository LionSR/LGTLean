/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathSymmetry
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Conditional entropy for heat baths

For a strictly positive continuous density `F` relative to a weighted product measure,
`entropy A F` is the entropy lost on resampling `A`. Neither the weight nor the density
needs to be normalized. The formulas use unnormalized relative entropy, including its
affine terms, so that all the pointwise inequalities are valid before integration.

A transitive coordinatewise symmetry on a set `M` gives an exact entropy inequality
for adjoining a site `e` when all other sites of `M` are already present. Project the
density off `M`, then off the original set. The second projection is invariant, hence
independent of `e`. Data processing bounds the extra entropy by the entropy on `M`.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath

/-! ### Scalar inequalities -/

/-- The relative entropy integrand with both linear terms. -/
def divergence (x y : ℝ) : ℝ := x * (Real.log x - Real.log y) - x + y

namespace divergence

variable {x y z u v : ℝ}

theorem eq_klFun (hx : 0 < x) (hy : 0 < y) :
    divergence x y = y * InformationTheory.klFun (x / y) := by
  rw [divergence, InformationTheory.klFun_apply, Real.log_div hx.ne' hy.ne']
  field_simp
  ring

theorem nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ divergence x y := by
  rw [eq_klFun hx hy]
  exact mul_nonneg hy.le (InformationTheory.klFun_nonneg (by positivity))

theorem tangent (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    x * (Real.log u - Real.log v) - y * (u / v - 1) ≤ divergence x y := by
  have h := nonneg hx (mul_pos hy (div_pos hu hv))
  rw [divergence, Real.log_mul hy.ne' (div_pos hu hv).ne', Real.log_div hu.ne' hv.ne'] at h
  unfold divergence
  linarith only [h]

/-- A one-sided triangle bound with a quadratic error. -/
theorem triangle (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    divergence x z ≤ 2 * divergence x y + ((y - z) / Real.sqrt z) ^ 2 := by
  have h := nonneg hx (show 0 < y ^ 2 / z by positivity)
  rw [divergence, Real.log_div (by positivity) hz.ne', Real.log_pow] at h
  rw [divergence, divergence, div_pow, Real.sq_sqrt hz.le]
  push_cast at h
  field_simp at h ⊢
  linarith only [h]

theorem sqrt_le (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ divergence x y := by
  have h := nonneg (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  rw [divergence, Real.log_sqrt hx.le, Real.log_sqrt hy.le] at h
  have h' := mul_nonneg (Real.sqrt_nonneg x) h
  rw [mul_add, mul_sub, ← mul_assoc, Real.mul_self_sqrt hx.le] at h'
  rw [divergence, sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  linarith only [h']

end divergence

namespace Weight

variable {E G : Type*} [TopologicalSpace G]

@[ext] theorem ext {F H : Weight E G} (he : F.val = H.val) : F = H := by
  cases F
  cases H
  cases he
  rfl

/-- Logarithm of a positive continuous function. -/
def logVal (F : Weight E G) : C(E → G, ℝ) :=
  ⟨fun x ↦ Real.log (F.val x), F.val.continuous.log (fun x ↦ (F.pos x).ne')⟩

/-- Positive square root of a density. -/
def root (F : Weight E G) : C(E → G, ℝ) :=
  ⟨fun x ↦ Real.sqrt (F.val x), F.val.continuous.sqrt⟩

/-- Density difference in the norm with reciprocal weight. -/
def standardized (F H : Weight E G) : C(E → G, ℝ) :=
  ⟨fun x ↦ (F.val x - H.val x) / H.root x, (F.val.continuous.sub H.val.continuous).div
    H.root.continuous (fun x ↦ (Real.sqrt_pos.mpr (H.pos x)).ne')⟩

@[simp] theorem root_sq (F : Weight E G) : F.root ^ 2 = F.val := by
  ext x
  exact Real.sq_sqrt (F.pos x).le

theorem off_root {A : Finset E} {F : Weight E G} (h : Off A F.val) : Off A F.root :=
  fun _ _ he ↦ congrArg Real.sqrt (h he)

theorem off_logVal {A : Finset E} {F : Weight E G} (h : Off A F.val) : Off A F.logVal :=
  fun _ _ he ↦ congrArg Real.log (h he)

theorem off_standardized {A : Finset E} {F H : Weight E G} (h : Off A F.val)
    (hh : Off A H.val) : Off A (F.standardized H) :=
  fun _ _ he ↦ congrArg₂ (· / ·) (h.sub hh he) (off_root hh he)

variable [MeasurableSpace G] [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] (μ : E → Measure G)
  [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G) {A B : Finset E}

/-- Integration against the weighted product measure. -/
def mass : C(E → G, ℝ) →ₗ[ℝ] ℝ :=
  (mean μ).comp (LinearMap.mulLeft ℝ W.val)

omit [DecidableEq E] [T2Space G] in
theorem mass_mono : Monotone (W.mass μ) := by
  intro f g h
  exact mean_mono μ (mul_le_mul_of_nonneg_left h (fun x ↦ (W.pos x).le))

/-- A positive conditional expectation, regarded as a density. -/
def cond (A : Finset E) (F : Weight E G) : Weight E G where
  val := W.proj μ A F.val
  pos x := div_pos ((Weight.mk (W.val * F.val) fun y ↦ mul_pos (W.pos y) (F.pos y)).marginal
    μ A |>.pos x) ((W.marginal μ A).pos x)

@[simp] theorem cond_val (A : Finset E) (F : Weight E G) :
    (W.cond μ A F).val = W.proj μ A F.val := rfl

theorem cond_off (A : Finset E) (F : Weight E G) : Off A (W.cond μ A F).val :=
  W.proj_off μ A _

theorem cond_fixed {F : Weight E G} (h : Off A F.val) : W.cond μ A F = F :=
  Weight.ext (W.proj_fixed μ h)

theorem cond_cond (h : A ⊆ B) (F : Weight E G) :
    W.cond μ B (W.cond μ A F) = W.cond μ B F :=
  Weight.ext (W.proj_proj μ h F.val)

theorem mass_proj_mul (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    W.mass μ (W.proj μ A f * g) = W.mass μ (f * g) := by
  have h := W.orthogonal μ f hg
  rw [sub_mul, mul_sub, map_sub, sub_eq_zero] at h
  exact h.symm

@[simp] theorem mass_proj (A : Finset E) (f : C(E → G, ℝ)) :
    W.mass μ (W.proj μ A f) = W.mass μ f := by
  simpa using W.mass_proj_mul μ f (Off.one A)

theorem proj_mono (A : Finset E) : Monotone (W.proj μ A) := by
  intro f g h x
  change W.proj μ A f x ≤ W.proj μ A g x
  rw [proj_apply, proj_apply]
  exact div_le_div_of_nonneg_right
    (resample_mono μ A (mul_le_mul_of_nonneg_left h (fun y ↦ (W.pos y).le)) x)
    ((W.marginal μ A).pos x).le

theorem proj_mul (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    W.proj μ A (f * g) = W.proj μ A f * g := by
  apply W.proj_eq μ A _ ((W.proj_off μ A _).mul hg)
  rw [← mul_assoc, ← mul_assoc, mul_comm _ g, resample_mul μ hg,
    mul_comm (W.val * W.proj μ A f) g, resample_mul μ hg, resample_proj]

theorem proj_standardized (F : Weight E G) {H : Weight E G} (hh : Off A H.val) :
    W.proj μ A (F.standardized H) = (W.cond μ A F).standardized H := by
  have he (D : Weight E G) : D.standardized H * H.root = D.val - H.val := by
    ext x
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (H.pos x)).ne'
  exact ContinuousMap.ext fun x ↦ mul_right_cancel₀ (Real.sqrt_pos.mpr (H.pos x)).ne'
    (show (W.proj μ A (F.standardized H) * H.root) x =
      ((W.cond μ A F).standardized H * H.root) x by
      rw [← W.proj_mul μ _ (off_root hh), he, map_sub, W.proj_fixed μ hh, he, cond_val])

/-- Unnormalized relative entropy for two positive continuous densities. -/
def rel (F H : Weight E G) : ℝ :=
  W.mass μ (F.val * (F.logVal - H.logVal) - F.val + H.val)

/-- Conditional entropy of `F` on `A`, integrated over the exterior. -/
def entropy (A : Finset E) (F : Weight E G) : ℝ :=
  W.rel μ F (W.cond μ A F)

/-- Approximate tensorization for positive continuous densities, with no dependence on
the values of the exterior spins. -/
def Tensorizes (A : Finset E) (K : ℝ) : Prop :=
  ∀ F, W.entropy μ A F ≤ K * ∑ e ∈ A, W.entropy μ {e} F

variable (F H : Weight E G)

omit [DecidableEq E] [T2Space G] in
theorem rel_nonneg : 0 ≤ W.rel μ F H := by
  rw [← (W.mass μ).map_zero]
  exact W.mass_mono μ fun x ↦ divergence.nonneg (F.pos x) (H.pos x)

theorem entropy_nonneg (A : Finset E) : 0 ≤ W.entropy μ A F := W.rel_nonneg μ _ _

@[simp] theorem entropy_empty : W.entropy μ ∅ F = 0 := by
  unfold entropy rel
  simp [show W.cond μ ∅ F = F from Weight.ext (W.proj_empty μ _)]

omit [DecidableEq E] [T2Space G] in
theorem rel_triangle (D : Weight E G) :
    W.rel μ F D ≤ 2 * W.rel μ F H + W.sq μ (H.standardized D) := by
  unfold rel
  change _ ≤ (2 : ℝ) • W.mass μ _ + W.mass μ (H.standardized D ^ 2)
  rw [← map_smul, ← map_add]
  exact W.mass_mono μ fun x ↦ divergence.triangle (F.pos x) (H.pos x) (D.pos x)

omit [DecidableEq E] [T2Space G] in
theorem sq_root_le_rel : W.sq μ (F.root - H.root) ≤ W.rel μ F H :=
  W.mass_mono μ fun x ↦ divergence.sqrt_le (F.pos x) (H.pos x)

theorem energy_root_le_entropy (A : Finset E) :
    W.energy μ A F.root ≤ W.entropy μ A F :=
  (W.energy_le μ _ (off_root (W.cond_off μ A F))).trans (W.sq_root_le_rel μ _ _)
/-- Data processing for conditional expectation. -/
theorem rel_cond_le (A : Finset E) :
    W.rel μ (W.cond μ A F) (W.cond μ A H) ≤ W.rel μ F H := by
  let U := W.cond μ A F
  let V := W.cond μ A H
  let g : C(E → G, ℝ) := ⟨fun x ↦ U.val x / V.val x - 1,
    (U.val.continuous.div V.val.continuous (fun x ↦ (V.pos x).ne')).sub continuous_const⟩
  have hu : Off A U.val := W.cond_off μ _ _
  have hv : Off A V.val := W.cond_off μ _ _
  have hg : Off A g := fun _ _ h ↦ congrArg (· - 1) (congrArg₂ (· / ·) (hu h) (hv h))
  have he : V.val * g = U.val - V.val := by
    ext x
    change V.val x * (U.val x / V.val x - 1) = U.val x - V.val x
    rw [mul_sub, mul_div_cancel₀ _ (V.pos x).ne', mul_one]
  have h := (off_logVal hu).sub (off_logVal hv)
  calc
    _ = W.mass μ (U.val * (U.logVal - V.logVal) - V.val * g) := by
      rw [he, sub_sub_eq_add_sub]
      unfold rel U V
      congr 1
      abel
    _ = W.mass μ (F.val * (U.logVal - V.logVal) - H.val * g) := by
      rw [map_sub, map_sub, ← W.mass_proj_mul μ F.val h, ← W.mass_proj_mul μ H.val hg]
      rfl
    _ ≤ W.rel μ F H := by
      apply W.mass_mono μ
      exact fun x ↦ divergence.tangent (F.pos x) (H.pos x) (U.pos x) (V.pos x)

/-- The chain rule with an arbitrary exterior reference density. -/
theorem entropy_add_rel (hh : Off A H.val) :
    W.entropy μ A F + W.rel μ (W.cond μ A F) H = W.rel μ F H := by
  have h := (off_logVal (W.cond_off μ A F)).sub (off_logVal hh)
  let U := W.cond μ A F
  have he : U.val * (U.logVal - H.logVal) =
      W.proj μ A F.val * (U.logVal - H.logVal) := rfl
  unfold entropy rel
  change W.mass μ (F.val * (F.logVal - U.logVal) - F.val + U.val) +
    W.mass μ (U.val * (U.logVal - H.logVal) - U.val + H.val) = _
  rw [he, map_add, map_sub, map_add, map_sub, W.mass_proj_mul μ F.val h]
  simp only [map_add, map_sub, mul_sub]
  abel

theorem entropy_le_rel (hh : Off A H.val) : W.entropy μ A F ≤ W.rel μ F H :=
  (le_add_of_nonneg_right (W.rel_nonneg μ (W.cond μ A F) H)).trans_eq
    (W.entropy_add_rel μ F H hh)

theorem entropy_add_entropy_cond (h : A ⊆ B) :
    W.entropy μ A F + W.entropy μ B (W.cond μ A F) = W.entropy μ B F := by
  unfold entropy
  rw [W.cond_cond μ h]
  exact W.entropy_add_rel μ F _ ((W.cond_off μ B F).subset h)

theorem entropy_mono (h : A ⊆ B) : W.entropy μ A F ≤ W.entropy μ B F :=
  W.entropy_le_rel μ _ _ ((W.cond_off μ B F).subset h)

theorem entropy_cond_le (h : Off A (W.cond μ B (W.cond μ A F)).val) :
    W.entropy μ A (W.cond μ B F) ≤ W.entropy μ A F :=
  (W.entropy_le_rel μ _ _ h).trans (W.rel_cond_le μ _ _ _)

/-- Integrating coordinates ignored by the density does not change its
conditional entropy on a region containing all these coordinates. -/
theorem entropy_marginal (h : B ⊆ A) (hf : Off B F.val) :
    (W.marginal μ B).entropy μ A F = W.entropy μ A F := by
  have he : (W.marginal μ B).cond μ A F = W.cond μ A F :=
    Weight.ext (W.proj_marginal μ h hf)
  unfold entropy rel
  rw [he]
  let X := W.cond μ A F
  let g := F.val * (F.logVal - X.logVal) - F.val + X.val
  have hx := (W.cond_off μ A F).subset h
  have hg : Off B g := by
    intro x y hxy
    unfold g X
    rw [add_apply, add_apply, hx hxy,
      (((hf.mul ((off_logVal hf).sub (off_logVal hx))).sub hf) hxy)]
  change mean μ (resample μ B W.val * g) = mean μ (W.val * g)
  rw [← mean_resample μ B (W.val * g), mul_comm W.val, resample_mul μ hg, mul_comm]

/-- Entropy tensorizes across two regions if their successive resamplings have erased
all dependence on the union. The regions need not be disjoint. -/
theorem entropy_union_le_of_off (h : Off (A ∪ B) (W.cond μ A (W.cond μ B F)).val) :
    W.entropy μ (A ∪ B) F ≤ W.entropy μ A F + W.entropy μ B F := by
  rw [← W.entropy_add_entropy_cond μ F (subset_union_left (s₁ := A) (s₂ := B))]
  exact add_le_add le_rfl ((W.entropy_le_rel μ _ _ h).trans (W.rel_cond_le μ _ _ A))

variable {W}

theorem Cut.entropy_cond_le (h : W.Cut B A 1) :
    W.entropy μ A (W.cond μ B F) ≤ W.entropy μ A F :=
  W.entropy_cond_le μ F (h.proj_off μ (W.cond_off μ A F))

theorem entropy_le_mul {U : Weight E G} {b : ℝ} (h : ∀ x, W.val x ≤ b * U.val x)
    (A : Finset E) : W.entropy μ A F ≤ b * U.entropy μ A F := by
  let D := U.cond μ A F
  refine (W.entropy_le_rel μ F D (U.cond_off μ A F)).trans ?_
  change mean μ _ ≤ b • mean μ _
  rw [← map_smul]
  exact mean_mono μ fun x ↦ by
    change W.val x * divergence (F.val x) (D.val x) ≤ b * (U.val x * divergence _ _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _) (divergence.nonneg (F.pos x) (D.pos x))

/-- Comparing to a product across a cut costs only the oscillation ratio. -/
theorem Cut.entropy_union_le {r : ℝ} (h : W.Cut A B r) (hr : 0 ≤ r) :
    W.entropy μ (A ∪ B) F ≤ r * (W.entropy μ A F + W.entropy μ B F) := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let U : Weight E G := ⟨L.val * D.val, fun x ↦ mul_pos (L.pos x) (D.pos x)⟩
  have hc : U.Cut A B 1 :=
    ⟨L, D, hL, hD, fun x ↦ ⟨le_rfl, (one_mul _).symm.le⟩⟩
  have hm (S : Finset E) : U.entropy μ S F ≤ W.entropy μ S F :=
    (U.entropy_le_mul μ F (U := W) (b := 1)
      (fun x ↦ (hw x).1.trans (one_mul _).symm.le) S).trans (one_mul _).le
  refine (W.entropy_le_mul μ F (U := U) (fun x ↦ (hw x).2) _).trans
    (mul_le_mul_of_nonneg_left ?_ hr)
  have he := (U.cond_off μ A (U.cond μ B F)).union (hc.proj_off μ (U.cond_off μ B F))
  exact (U.entropy_union_le_of_off μ F he).trans (add_le_add (hm _) (hm _))

variable {M : Finset E} {H' : Type*} [Group H'] [TopologicalSpace H']

/-- Integrate a subset of the overlap before comparing the two blocks. -/
theorem entropy_union_of_marginal {q : ℝ} (hA : M ⊆ A) (hB : M ⊆ B)
    (hc : (W.marginal μ M).Cut A B q) (hq : 1 ≤ q) :
    W.entropy μ (A ∪ B) F ≤ q * (W.entropy μ A F + W.entropy μ B F) := by
  have hu := hA.trans (subset_union_left (s₂ := B))
  have hg := W.cond_off μ M F
  have h := hc.entropy_union_le μ (W.cond μ M F) (zero_le_one.trans hq)
  rw [W.entropy_marginal μ _ hu hg, W.entropy_marginal μ _ hA hg,
    W.entropy_marginal μ _ hB hg] at h
  rw [← W.entropy_add_entropy_cond μ F hu, ← W.entropy_add_entropy_cond μ F hA,
    ← W.entropy_add_entropy_cond μ F hB]
  nlinarith only [h, W.entropy_nonneg μ F M, mul_nonneg
    (sub_nonneg.mpr hq) (W.entropy_nonneg μ F M)]

theorem Tensorizes.union_of_marginal {μ : E → Measure G} [∀ e, IsProbabilityMeasure (μ e)]
    {W : Weight E G} {K : ℝ} (ha : W.Tensorizes μ A K) (hb : W.Tensorizes μ B K)
    (hK : 0 ≤ K) (hA : M ⊆ A) (hB : M ⊆ B) {q : ℝ} (hc : (W.marginal μ M).Cut A B q)
    (hq : 1 ≤ q) : W.Tensorizes μ (A ∪ B) (2 * q * K) := by
  intro F
  have h (S : Finset E) (hs : S ⊆ A ∪ B) (hp : W.Tensorizes μ S K) :
      W.entropy μ S F ≤ K * ∑ e ∈ A ∪ B, W.entropy μ {e} F :=
    (hp F).trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ ↦ W.entropy_nonneg μ _ _)) hK)
  refine (entropy_union_of_marginal μ F hA hB hc hq).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (h A subset_union_left ha) (h B subset_union_right hb))
    (zero_le_one.trans hq)).trans_eq ?_
  ring

/-- A transitive symmetry on `M` controls the entropy increment when one additional site
becomes active. Only the symmetry of the conditional expectations is needed. -/
theorem Symmetry.entropy_insert (σ : Symmetry μ W H' M) {e : E}
    (ht : ∀ a b, ∃ h, σ.act e h a = b) (hm : M ⊆ insert e A) :
    W.entropy μ (insert e A) F ≤ W.entropy μ A F + W.entropy μ M F := by
  rw [← W.entropy_add_entropy_cond μ F (subset_insert e A)]
  refine add_le_add le_rfl (le_trans ?_ (W.rel_cond_le μ F (W.cond μ M F) A))
  apply W.entropy_le_rel μ
  have hf := σ.proj_fixed (σ.fixed_of_off (W.cond_off μ M F)) A
  exact σ.off_insert ht hm hf (W.cond_off μ A _)

variable {μ} {K K' : ℝ}

theorem Tensorizes.mono (h : W.Tensorizes μ A K) (hK : K ≤ K') : W.Tensorizes μ A K' :=
  fun F ↦ (h F).trans (mul_le_mul_of_nonneg_right hK
    (sum_nonneg fun e _ ↦ W.entropy_nonneg μ _ {e}))

/-- Extending by overlapping supports. If the entropy increment is charged to a support
only when its last site is inserted, each support is charged at most once. Only the
maximum number `D` of supports containing a given site enters the bound. -/
theorem Tensorizes.extend_of_increments {ι : Type*} (h : W.Tensorizes μ A K) (hK : 0 ≤ K)
    (hab : A ⊆ B) (I : Finset ι) (M : ι → Finset E) (hsub : ∀ v ∈ I, M v ⊆ B)
    (hK' : 0 ≤ K')
    (hinc : ∀ v ∈ I, ∀ e ∈ M v, ∀ S, M v ⊆ insert e S → ∀ F,
      W.entropy μ (insert e S) F ≤ W.entropy μ S F + K' * ∑ b ∈ M v, W.entropy μ {b} F)
    {D : ℕ} (hdeg : ∀ e ∈ B, #{v ∈ I | e ∈ M v} ≤ D)
    (hclose : ∀ S, A ⊆ S → (∀ v ∈ I, ∀ e ∈ M v, M v ⊆ insert e S → e ∈ S) → B ⊆ S) :
    W.Tensorizes μ B (K + K' * D) := by
  classical
  intro F
  let z := fun v ↦ K' * ∑ b ∈ M v, W.entropy μ {b} F
  let J (S : Finset E) := I.filter fun v ↦ M v ⊆ S
  let P (S : Finset E) := W.entropy μ S F ≤ W.entropy μ A F + ∑ v ∈ J S, z v
  have hz (v : ι) : 0 ≤ z v := mul_nonneg hK' (sum_nonneg fun _ _ ↦ W.entropy_nonneg μ F _)
  have h₀ : P A := le_add_of_nonneg_right (sum_nonneg fun v _ ↦ hz v)
  have h₁ : P B := by
    refine extend_by_insert h₀ hab ?_
    intro S has _ hS hmax
    refine hclose S has ?_
    intro v hv e he hm
    by_cases he' : e ∈ S
    · exact he'
    apply hmax e (hsub _ hv he)
    have hnew : v ∉ J S := fun h ↦ he' ((mem_filter.mp h).2 he)
    have hJ : insert v (J S) ⊆ J (insert e S) := by
      refine insert_subset (mem_filter.mpr ⟨hv, hm⟩) ?_
      intro w hw
      obtain ⟨hw, h⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hw, h.trans (subset_insert _ _)⟩
    have hcost := sum_le_sum_of_subset_of_nonneg hJ (f := z) (fun v _ _ ↦ hz v)
    rw [sum_insert hnew, add_comm] at hcost
    refine (hinc v hv e he S hm F).trans ?_
    refine (add_le_add_left hS (z v)).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl hcost
  have h₂ : ∑ v ∈ J B, z v ≤ ∑ v ∈ I, z v :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ ↦ hz v)
  let y (e : E) := W.entropy μ {e} F
  have hy (e) : 0 ≤ y e := W.entropy_nonneg μ F _
  have hsum : ∑ v ∈ I, ∑ e ∈ M v, y e ≤ D * ∑ e ∈ B, y e := by
    calc
      _ = ∑ v ∈ I, ∑ e ∈ B, if e ∈ M v then y e else 0 := by
        refine sum_congr rfl fun v hv ↦ ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub v hv)]
      _ ≤ _ := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun e he ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg e he)) (hy e)
  have h₃ : ∑ v ∈ I, z v ≤ K' * (D * ∑ e ∈ B, y e) := by
    unfold z
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hK'
  have h₄ : W.entropy μ A F ≤ K * ∑ e ∈ B, y e :=
    (h F).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hab fun e _ _ ↦ hy e) hK)
  rw [add_mul, mul_assoc]
  exact h₁.trans (add_le_add h₄ (h₂.trans h₃))

/-- It suffices to bound the entropy of the whole supporting region. -/
theorem Tensorizes.extend {ι : Type*} (h : W.Tensorizes μ A K) (hK : 0 ≤ K)
    (hab : A ⊆ B) (I : Finset ι) (M : ι → Finset E) (hsub : ∀ v ∈ I, M v ⊆ B)
    (hK' : 0 ≤ K') (hs : ∀ v ∈ I, W.Tensorizes μ (M v) K')
    (hinc : ∀ v ∈ I, ∀ e ∈ M v, ∀ S, M v ⊆ insert e S → ∀ F,
      W.entropy μ (insert e S) F ≤ W.entropy μ S F + W.entropy μ (M v) F)
    {D : ℕ} (hdeg : ∀ e ∈ B, #{v ∈ I | e ∈ M v} ≤ D)
    (hclose : ∀ S, A ⊆ S → (∀ v ∈ I, ∀ e ∈ M v, M v ⊆ insert e S → e ∈ S) → B ⊆ S) :
    W.Tensorizes μ B (K + K' * D) := by
  refine h.extend_of_increments hK hab I M hsub hK' ?_ hdeg hclose
  intro v hv e he S hm F
  exact (hinc v hv e he S hm F).trans (add_le_add le_rfl (hs v hv F))

/-- Bounded perturbation for conditional entropy tensorization. -/
theorem Tensorizes.mul_factor {U : Weight E G} (h : U.Tensorizes μ A K) (hK : 0 ≤ K)
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) {φ : C(E → G, ℝ)}
    (hφ : ∀ x, a ≤ φ x ∧ φ x ≤ r * a) (he : ∀ x, W.val x = φ x * U.val x) :
    W.Tensorizes μ A (r * K) := by
  intro F
  have h₁ (x) : W.val x ≤ r * a * U.val x := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (hφ x).2 (U.pos x).le
  have h₂ (x) : U.val x ≤ a⁻¹ * W.val x := by
    rw [he, le_inv_mul_iff₀ ha]
    exact mul_le_mul_of_nonneg_right (hφ x).1 (U.pos x).le
  have hs := sum_le_sum (s := A) fun e _ ↦ U.entropy_le_mul μ F h₂ {e}
  rw [← mul_sum] at hs
  refine (W.entropy_le_mul μ F h₁ A).trans ?_
  refine (mul_le_mul_of_nonneg_left ((h F).trans (mul_le_mul_of_nonneg_left hs hK))
    (by positivity : 0 ≤ r * a)).trans_eq ?_
  field_simp

variable (μ W)

theorem proj_root_le (A : Finset E) :
    W.proj μ A F.root ≤ (W.cond μ A F).root := by
  let p := W.proj μ A F.root
  have hp : Off A p := W.proj_off μ _ _
  have h : 0 ≤ W.proj μ A ((F.root - p) ^ 2) := by
    rw [← (W.proj μ A).map_zero]
    exact W.proj_mono μ A (fun x ↦ _root_.sq_nonneg _)
  rw [sub_sq, F.root_sq, map_add, map_sub, mul_assoc, two_mul, map_add, ← two_mul,
    W.proj_mul μ F.root hp, pow_two, W.proj_fixed μ (hp.mul hp)] at h
  have he : p ^ 2 ≤ (W.cond μ A F).val := by
    rw [pow_two]
    change 0 ≤ (W.cond μ A F).val - 2 * (p * p) + p * p at h
    rwa [two_mul, ← sub_sub, sub_add_cancel, sub_nonneg] at h
  intro x
  exact Real.le_sqrt_of_sq_le (he x)

/-- Hellinger distance contracts under conditional expectation. The
pointwise step is conditional Cauchy–Schwarz on the two square roots. -/
theorem root_distance_cond_le (A : Finset E) :
    W.sq μ ((W.cond μ A F).root - (W.cond μ A H).root) ≤ W.sq μ (F.root - H.root) := by
  let U := W.cond μ A F
  let V := W.cond μ A H
  have h : W.proj μ A (F.root * H.root) ≤ U.root * V.root := by
    intro x
    let a := U.root x
    let b := V.root x
    have ha : 0 < a := Real.sqrt_pos.mpr (U.pos _)
    have hb : 0 < b := Real.sqrt_pos.mpr (V.pos _)
    have hs : (2 * a * b) • (F.root * H.root) ≤ (b ^ 2) • F.val + (a ^ 2) • H.val := by
      rw [← F.root_sq, ← H.root_sq]
      intro y
      change 2 * a * b * (F.root y * H.root y) ≤ b ^ 2 * F.root y ^ 2 + a ^ 2 * H.root y ^ 2
      nlinarith only [_root_.sq_nonneg (b * F.root y - a * H.root y)]
    have ht := W.proj_mono μ A hs
    rw [map_add, map_smul, map_smul, map_smul] at ht
    have hu : 2 * a * b * W.proj μ A (F.root * H.root) x ≤ b ^ 2 * U.val x + a ^ 2 * V.val x :=
      ht x
    rw [← U.root_sq, ← V.root_sq] at hu
    change 2 * a * b * W.proj μ A (F.root * H.root) x ≤ b ^ 2 * a ^ 2 + a ^ 2 * b ^ 2 at hu
    exact le_of_mul_le_mul_left (hu.trans_eq (show b ^ 2 * a ^ 2 + a ^ 2 * b ^ 2 =
      2 * a * b * (a * b) by ring)) (by positivity)
  have h' := W.mass_mono μ h
  rw [mass_proj] at h'
  change W.mass μ ((U.root - V.root) ^ 2) ≤ W.mass μ ((F.root - H.root) ^ 2)
  rw [sub_sq, sub_sq, root_sq, root_sq, root_sq, root_sq, mul_assoc, mul_assoc,
    two_mul, two_mul]
  unfold U V at *
  simp only [map_add, map_sub, cond_val, mass_proj]
  linarith only [h']

/-- Hellinger distance of a marginal from the conditional mean is controlled by
the conditional variance of the square root of the original density. -/
theorem sq_root_cond_le (h : B ⊆ A) :
    W.sq μ ((W.cond μ B F).root - (W.cond μ A F).root) ≤ 2 * W.energy μ A F.root := by
  let p := W.proj μ A F.root
  let g := (W.cond μ A F).root
  have hg : Off A g := off_root (W.cond_off μ A F)
  have hp : Off A p := W.proj_off μ A _
  have hp0 : 0 ≤ p := by
    unfold p
    rw [← (W.proj μ A).map_zero]
    exact W.proj_mono μ A (fun x ↦ Real.sqrt_nonneg _)
  have hg0 : 0 ≤ g := fun x ↦ Real.sqrt_nonneg _
  have h₁ : W.mass μ (p ^ 2) ≤ W.mass μ ((W.cond μ B F).root * g) := by
    rw [pow_two]
    refine (W.mass_mono μ (mul_le_mul_of_nonneg_left (W.proj_root_le μ F A) hp0)).trans ?_
    rw [W.mass_proj_mul μ F.root hg, ← W.mass_proj_mul μ F.root (hg.subset h)]
    exact W.mass_mono μ (mul_le_mul_of_nonneg_right (W.proj_root_le μ F B) hg0)
  have h₂ := W.energy_add_sq_proj μ A F.root
  change W.energy μ A F.root + W.mass μ (p ^ 2) = W.mass μ (F.root ^ 2) at h₂
  rw [root_sq] at h₂
  change W.mass μ (((W.cond μ B F).root - (W.cond μ A F).root) ^ 2) ≤ _
  rw [sub_sq, root_sq, root_sq, mul_assoc, map_add, map_sub, two_mul, map_add, ← two_mul,
    cond_val, cond_val, mass_proj, mass_proj]
  unfold g at h₁
  linarith only [h₁, h₂]

/-! ### Smoothing across a bounded cut -/

/-- Two-sided comparison of weights bounds the change in a conditional mean. -/
theorem cond_le_cond {U : Weight E G} {b c : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ x, W.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * W.val x) (A : Finset E) :
    (W.cond μ A F).val ≤ (b * c) • (U.cond μ A F).val := by
  have h₃ : resample μ A (W.val * F.val) ≤ b • resample μ A (U.val * F.val) := by
    rw [← map_smul]
    apply resample_mono
    intro x
    change W.val x * F.val x ≤ b * (U.val x * F.val x)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₁ x) (F.pos x).le
  have h₄ : resample μ A U.val ≤ c • resample μ A W.val := by
    rw [← map_smul]
    exact resample_mono μ A (fun x ↦ h₂ x)
  intro x
  change W.proj μ A F.val x ≤ b * c * U.proj μ A F.val x
  rw [proj_apply, proj_apply, ← mul_div_assoc]
  apply (div_le_div_iff₀ ((W.marginal μ A).pos x) ((U.marginal μ A).pos x)).mpr
  have hu : 0 ≤ resample μ A (U.val * F.val) x :=
    ((Weight.mk (U.val * F.val) fun y ↦ mul_pos (U.pos y) (F.pos y)).marginal μ A |>.pos x).le
  refine (mul_le_mul (h₃ x) (h₄ x) ((U.marginal μ A).pos x).le (mul_nonneg hb hu)).trans_eq ?_
  change b * resample μ A (U.val * F.val) x * (c * resample μ A W.val x) =
    b * c * resample μ A (U.val * F.val) x * resample μ A W.val x
  ring

variable {W}

/-- Whatever the input density on the first side of a cut, projecting it onto the
other side gives a likelihood ratio at most `r²` relative to its conditional mean. -/
theorem Cut.cond_le {r : ℝ} (h : W.Cut A B r) (hr : 0 ≤ r) (hf : Off B F.val) :
    (W.cond μ A F).val ≤ r ^ 2 • (W.cond μ (A ∪ B) F).val := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let U : Weight E G := ⟨L.val * D.val, fun x ↦ mul_pos (L.pos x) (D.pos x)⟩
  have hc : U.Cut A B 1 :=
    ⟨L, D, hL, hD, fun x ↦ ⟨le_rfl, (one_mul _).symm.le⟩⟩
  have h₁ (x) : W.val x ≤ r * U.val x := (hw x).2
  have h₂ (x) : U.val x ≤ 1 * W.val x := (hw x).1.trans (one_mul _).symm.le
  have h₃ := W.cond_le_cond μ F hr h₁ h₂ A
  have h₄ := W.proj_mono μ (A ∪ B) (U.cond_le_cond μ F zero_le_one h₂ h₁ A)
  have hg := (U.cond_off μ A F).union (hc.proj_off μ hf)
  rw [W.proj_fixed μ hg, one_mul, map_smul, W.cond_val μ,
    W.proj_proj μ subset_union_left] at h₄
  rw [mul_one] at h₃
  rw [pow_two, mul_smul]
  exact h₃.trans (smul_le_smul_of_nonneg_left h₄ hr)

/-! ### Densities that can vanish -/

end Weight

/-- The entropy integrand with the continuous convention `0 log 0 = 0`. -/
def xlogx {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ f x * Real.log (f x), Real.continuous_mul_log.comp f.continuous⟩

namespace Weight

variable {E G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Fintype E] [DecidableEq E]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G)

/-- Entropy of an arbitrary nonnegative continuous test function conditional on the
exterior of `A`. At `A = univ` this is the usual entropy, times the partition function. -/
def entropyOf (A : Finset E) (f : C(E → G, ℝ)) : ℝ :=
  W.mass μ (xlogx f) - W.mass μ (xlogx (W.proj μ A f))

theorem entropy_eq_entropyOf (A : Finset E) (F : Weight E G) :
    W.entropy μ A F = W.entropyOf μ A F.val := by
  have h (U : Weight E G) : xlogx U.val = U.val * U.logVal := rfl
  have hv := W.mass_proj_mul μ F.val (off_logVal (W.cond_off μ A F))
  unfold entropyOf
  rw [h, show W.proj μ A F.val = (W.cond μ A F).val from rfl, h]
  unfold entropy rel
  rw [mul_sub, map_add, map_sub, map_sub, cond_val, mass_proj, hv]
  abel

omit [DecidableEq E] [T2Space G] in
private theorem continuous_mass_xlogx (f : C(E → G, ℝ)) :
    Continuous fun t : ℝ ↦ W.mass μ (xlogx (f + t • 1)) := by
  have hc : Continuous fun p : ℝ × (E → G) ↦ W.val p.2 *
      ((f p.2 + p.1) * Real.log (f p.2 + p.1)) :=
    (W.val.continuous.comp continuous_snd).mul (Real.continuous_mul_log.comp
      ((f.continuous.comp continuous_snd).add continuous_fst))
  have h := continuous_parametric_integral_of_continuous (μ := Measure.pi μ)
    (f := fun t x ↦ W.val x * ((f x + t) * Real.log (f x + t))) hc isCompact_univ
  change Continuous fun t : ℝ ↦ ∫ x,
    (W.val * xlogx (f + t • (1 : C(E → G, ℝ))) : C(E → G, ℝ)) x ∂Measure.pi μ
  simpa [xlogx] using h

theorem continuous_entropyOf_add (A : Finset E) (f : C(E → G, ℝ)) :
    Continuous fun t : ℝ ↦ W.entropyOf μ A (f + t • 1) := by
  simp only [entropyOf, map_add, map_smul, W.proj_fixed μ (Off.one A)]
  exact (W.continuous_mass_xlogx μ f).sub (W.continuous_mass_xlogx μ _)

private theorem le_at_zero {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, 0 < t → x t ≤ y t) : x 0 ≤ y 0 :=
  (isClosed_le hx hy).closure_subset_iff.mpr
    (show Set.Ioi 0 ⊆ {t | x t ≤ y t} from fun t ht ↦ h t ht)
    (by simp [closure_Ioi] : (0 : ℝ) ∈ closure (Set.Ioi 0))

private def regularize (f : C(E → G, ℝ)) (hf : 0 ≤ f) (t : ℝ) (ht : 0 < t) :
    Weight E G where
  val := f + t • 1
  pos x := by simpa using add_pos_of_nonneg_of_pos (show 0 ≤ f x from hf x) ht

variable {W}

theorem entropyOf_le_mul {U : Weight E G} {b : ℝ} (h : ∀ x, W.val x ≤ b * U.val x)
    (A : Finset E) {f : C(E → G, ℝ)} (hf : 0 ≤ f) :
    W.entropyOf μ A f ≤ b * U.entropyOf μ A f := by
  have hc : Continuous fun t : ℝ ↦ b * U.entropyOf μ A (f + t • 1) :=
    continuous_const.mul (U.continuous_entropyOf_add μ A f)
  have hh := le_at_zero (W.continuous_entropyOf_add μ A f) hc fun t ht ↦ by
    simpa only [entropy_eq_entropyOf, regularize] using
      W.entropy_le_mul μ (regularize f hf t ht) h A
  simpa using hh

variable {μ} {A : Finset E} {K : ℝ}

/-- Approximate tensorization extends with the same constant to all nonnegative
continuous densities, including squares of real continuous observables. -/
theorem Tensorizes.entropyOf_le (h : W.Tensorizes μ A K) {f : C(E → G, ℝ)} (hf : 0 ≤ f) :
    W.entropyOf μ A f ≤ K * ∑ e ∈ A, W.entropyOf μ {e} f := by
  have hc : Continuous fun t : ℝ ↦ K * ∑ e ∈ A, W.entropyOf μ {e} (f + t • 1) :=
    continuous_const.mul (continuous_finsetSum _ (fun e _ ↦ W.continuous_entropyOf_add μ {e} f))
  have hh := le_at_zero (W.continuous_entropyOf_add μ A f) hc fun t ht ↦ by
    simpa only [entropy_eq_entropyOf, regularize] using h (regularize f hf t ht)
  simpa using hh

end Weight
end LGT.HeatBath
