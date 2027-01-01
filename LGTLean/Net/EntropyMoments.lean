/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainEntropy
import LGTLean.Net.HeatBathComparison

/-!
# Entropy and conditional product moments

Let `P` integrate out a block, and let nonnegative functions `Rᵢ ≤ r` have
conditional product moments `P (∏ᵢ∈S Rᵢ) = 1` for every subset. The sum of
the relative entropies of `P (Rᵢ F)` against `P F` costs at most `r` times
the entropy of `F` in that block. Full conditional independence of the
functions is unnecessary.

The proof uses the conditional entropy variational inequality. Convexity
replaces each exponential by an affine response, whose product can be
integrated exactly using just the specified moments.
-/

noncomputable section

open Finset Real MeasureTheory

namespace LGT.HeatBath.Weight

variable {E G ι : Type*} [TopologicalSpace G]

private def expMap (f : C(E → G, ℝ)) : C(E → G, ℝ) :=
  ⟨fun x ↦ exp (f x), f.continuous.rexp⟩

private theorem expMap_apply (f : C(E → G, ℝ)) (x) : expMap f x = exp (f x) := rfl

private theorem entropy_dual {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u : ℝ) :
    x * u ≤ divergence x y + y * exp u - y := by
  have h := divergence.nonneg hx (mul_pos hy (exp_pos u))
  rw [divergence, log_mul hy.ne' (exp_pos u).ne', log_exp] at h
  unfold divergence
  linarith only [h]

variable [DecidableEq E] [Fintype E] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G)
  {D : Finset E} {s : Finset ι} {r : ℝ}

private theorem mass_le_entropy (F : Weight E G) {u : C(E → G, ℝ)}
    (hu : W.proj μ D (expMap u) ≤ 1) :
    W.mass μ (F.val * u) ≤ W.entropy μ D F := by
  let H := W.cond μ D F
  have h : F.val * u ≤
      (F.val * (F.logVal - H.logVal) - F.val + H.val) + expMap u * H.val - H.val := by
    intro x
    change F.val x * u x ≤ divergence (F.val x) (H.val x) + exp (u x) * H.val x - H.val x
    simpa only [mul_comm (H.val x)] using
      entropy_dual (F.pos x) (H.pos x) (u x)
  have hp : W.mass μ (expMap u * H.val) ≤ W.mass μ H.val := by
    rw [← W.mass_proj_mul μ _ (show Off D H.val from W.cond_off μ _ _)]
    exact W.mass_mono μ fun x ↦ mul_le_of_le_one_left (H.pos x).le (hu x)
  refine (W.mass_mono μ h).trans ?_
  rw [map_sub, map_add]
  change W.entropy μ D F + W.mass μ (expMap u * H.val) - W.mass μ H.val ≤ W.entropy μ D F
  linarith only [hp]

/-- All squarefree products of the likelihood ratios have conditional
mean one. In particular the ratios need not be independent. -/
def ProductMoments (D : Finset E) (s : Finset ι) (R : ι → C(E → G, ℝ)) : Prop :=
  ∀ t ⊆ s, W.proj μ D (∏ i ∈ t, R i) = 1

variable {μ W} {R : ι → C(E → G, ℝ)}

theorem ProductMoments.affine (h : W.ProductMoments μ D s R)
    {b : ι → C(E → G, ℝ)} (hb : ∀ i ∈ s, Off D (b i)) :
    W.proj μ D (∏ i ∈ s, (1 + R i * b i)) = ∏ i ∈ s, (1 + b i) := by
  rw [prod_one_add, prod_one_add, map_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have hs := mem_powerset.mp ht
  rw [prod_mul_distrib, W.proj_mul μ _ (Off.prod fun i hi ↦ hb i (hs hi)), h t hs, one_mul]

private theorem affine_exp {r x y z : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxr : x ≤ r)
    (hy : 0 < y) (hz : 0 < z) :
    exp (r⁻¹ * (x * (log y - log z))) ≤ 1 + x * (r⁻¹ * ((y - z) / z)) := by
  have hu : 0 ≤ x / r := div_nonneg hx hr.le
  have hv := sub_nonneg.mpr ((div_le_one hr).mpr hxr)
  have ht := convexOn_exp.2 (Set.mem_univ (log y - log z)) (Set.mem_univ 0) hu hv
    (add_sub_cancel _ _)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, exp_zero,
    mul_one, exp_sub, exp_log hy, exp_log hz] at ht
  rw [show r⁻¹ * (x * (log y - log z)) = x / r * (log y - log z) by ring]
  refine ht.trans_eq ?_
  field_simp
  ring

private theorem ProductMoments.mgf (h : W.ProductMoments μ D s R)
    {u b : ι → C(E → G, ℝ)} (hb : ∀ i ∈ s, Off D (b i))
    (hu : ∀ i ∈ s, ∀ x, exp (u i x) ≤ 1 + R i x * b i x) :
    W.proj μ D (expMap (∑ i ∈ s, u i - ∑ i ∈ s, b i)) ≤ 1 := by
  let f := expMap (-(∑ i ∈ s, b i))
  have hf : Off D f := by
    intro x y hxy
    simp only [f, expMap_apply, neg_apply, sum_apply,
      sum_congr rfl (fun i hi ↦ hb i hi hxy)]
  have hm : expMap (∑ i ∈ s, u i - ∑ i ∈ s, b i) ≤
      (∏ i ∈ s, (1 + R i * b i)) * f := by
    intro x
    change expMap (∑ i ∈ s, u i - ∑ i ∈ s, b i) x ≤ ((∏ i ∈ s, (1 + R i * b i)) * f) x
    simp only [f, expMap_apply, neg_apply, prod_apply, add_apply, mul_apply,
      one_apply, sum_apply, sub_eq_add_neg, exp_add]
    rw [exp_sum]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun i hi ↦ hu i hi x)) (exp_pos _).le
  refine (W.proj_mono μ D hm).trans ?_
  rw [W.proj_mul μ _ hf, h.affine hb]
  intro x
  change ((∏ i ∈ s, (1 + b i)) * f) x ≤ 1
  simp only [f, expMap_apply, neg_apply, sum_apply, prod_apply, add_apply, mul_apply,
    one_apply, exp_neg, ← div_eq_mul_inv]
  rw [div_le_one (exp_pos _), exp_sum]
  refine prod_le_prod₀ ?_ fun i _ ↦ by rw [add_comm]; exact add_one_le_exp _
  intro i hi
  have h₁ := h {i} (singleton_subset_iff.mpr hi)
  rw [prod_singleton] at h₁
  have h₂ : 0 ≤ 1 + R i * b i := fun y ↦ (exp_pos _).le.trans (hu i hi y)
  have h₃ := W.proj_mono μ D h₂
  rw [map_zero, map_add, W.proj_fixed μ (Off.one _), W.proj_mul μ _ (hb i hi),
    h₁, one_mul] at h₃
  exact h₃ x

/-- Conditional relative entropy comparison. Only products of distinct
indices appear in the assumption. The same coefficient works for every
number of indices. -/
theorem ProductMoments.sum_rel (h : W.ProductMoments μ D s R)
    (hr : 0 < r) (hR : ∀ i ∈ s, ∀ x, 0 ≤ R i x ∧ R i x ≤ r)
    (F : Weight E G) {Y : ι → Weight E G}
    (hY : ∀ i ∈ s, W.proj μ D (R i * F.val) = (Y i).val) :
    ∑ i ∈ s, W.rel μ (Y i) (W.cond μ D F) ≤ r * W.entropy μ D F := by
  let H := W.cond μ D F
  let c (i : ι) : C(E → G, ℝ) :=
    ⟨fun x ↦ ((Y i).val x - H.val x) / H.val x,
      ((Y i).val.continuous.sub H.val.continuous).div H.val.continuous
        (fun x ↦ (H.pos x).ne')⟩
  let b (i : ι) := r⁻¹ • c i
  let u (i : ι) := r⁻¹ • (R i * ((Y i).logVal - H.logVal))
  have hh : Off D H.val := W.cond_off μ _ _
  have hy (i) (hi : i ∈ s) : Off D (Y i).val := by rw [← hY i hi]; exact W.proj_off μ _ _
  have he (i) (hi : i ∈ s) : Off D (c i) := by
    intro x y hxy
    exact congrArg₂ (· / ·) (((hy i hi).sub hh) hxy) (hh hxy)
  have hb (i) (hi : i ∈ s) : Off D (b i) :=
    fun _ _ hxy ↦ congrArg (r⁻¹ * ·) (he i hi hxy)
  have hu (i) (hi : i ∈ s) (x) : exp (u i x) ≤ 1 + R i x * b i x :=
    affine_exp hr (hR i hi x).1 (hR i hi x).2 ((Y i).pos x) (H.pos x)
  have hsum := mass_le_entropy μ W F (h.mgf hb hu)
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, map_sum] at hsum
  have hm (i) (hi : i ∈ s) :
      W.mass μ (F.val * u i - F.val * b i) = r⁻¹ * W.rel μ (Y i) H := by
    have h₁ : W.mass μ (R i * F.val * ((Y i).logVal - H.logVal)) =
        W.mass μ ((Y i).val * ((Y i).logVal - H.logVal)) := by
      rw [← W.mass_proj_mul μ _ ((off_logVal (hy i hi)).sub (off_logVal hh)), hY i hi]
    have h₂ : W.mass μ (F.val * c i) = W.mass μ ((Y i).val - H.val) := by
      rw [← W.mass_proj_mul μ _ (he i hi)]
      congr 1
      ext x
      exact mul_div_cancel₀ _ (H.pos x).ne'
    unfold u b rel
    rw [mul_smul_comm, mul_smul_comm, ← smul_sub, map_smul, smul_eq_mul,
      map_sub, mul_left_comm F.val, ← mul_assoc, h₁, h₂]
    simp only [map_add, map_sub]
    ring
  rw [sum_congr rfl hm, ← mul_sum] at hsum
  exact (inv_mul_le_iff₀ hr).mp hsum

variable (μ W) {A B : Finset E}

/-- The change of density induced by replacing one block by fresh
reference spins. -/
def marginalRatio (A : Finset E) : C(E → G, ℝ) :=
  ⟨fun x ↦ resample μ A W.val x / W.val x, (resample μ A W.val).continuous.div
    W.val.continuous (fun x ↦ (W.pos x).ne')⟩

theorem marginalRatio_pos (A : Finset E) (x) : 0 < W.marginalRatio μ A x :=
  div_pos ((W.marginal μ A).pos x) (W.pos x)

theorem mul_marginalRatio (A : Finset E) :
    W.val * W.marginalRatio μ A = resample μ A W.val := by
  ext x
  exact mul_div_cancel₀ _ (W.pos x).ne'

variable {W}

theorem Cut.off_marginalRatio (h : W.Cut A B 1) : Off B (W.marginalRatio μ A) := by
  obtain ⟨L, U, hL, hU, hh⟩ := h
  have he : W.val = U.val * L.val := by
    ext x
    exact ((hh x).1.antisymm ((hh x).2.trans_eq (one_mul _))).symm.trans (mul_comm _ _)
  have hR : W.marginalRatio μ A = L.marginalRatio μ A := by
    ext x
    change resample μ A W.val x / W.val x = resample μ A L.val x / L.val x
    rw [he, resample_mul μ hU, mul_apply, mul_apply, mul_div_mul_left _ _ (U.pos x).ne']
  rw [hR]
  exact fun _ _ hxy ↦ congrArg₂ (· / ·) (resample_off_of_off μ A hL hxy) (hL hxy)

theorem Cut.marginal_le (h : W.Cut A A r) (hr : 0 ≤ r) (x) :
    (W.marginal μ A).val x ≤ r * W.val x := by
  obtain ⟨L, U, hL, hU, hh⟩ := h
  have ho := hL.mul hU
  have hp : W.val ≤ r • (L.val * U.val) := fun y ↦ (hh y).2
  have hm := resample_mono μ A hp
  rw [map_smul, resample_fixed μ ho] at hm
  exact (hm x).trans (mul_le_mul_of_nonneg_left (hh _).1 hr)

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Cut.extend_left (h : W.Cut A A r) (D : Finset E) : W.Cut D A r := by
  obtain ⟨L, U, hL, hU, hh⟩ := h
  refine ⟨⟨L.val * U.val, fun x ↦ mul_pos (L.pos x) (U.pos x)⟩, ⟨1, fun _ ↦ one_pos⟩,
    hL.mul hU, Off.one _, ?_⟩
  intro x
  simpa only [one_apply, mul_one, mul_apply] using hh x

variable {μ} {T : ι → Finset E}

private theorem marginalRatio_prod (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W.Cut (T i) (T j) 1) :
    W.val * ∏ i ∈ s, W.marginalRatio μ (T i) = resample μ (s.biUnion T) W.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, mul_one, biUnion_empty]
    exact (resample_fixed μ (fun x y h ↦ congrArg W.val (funext fun i ↦ h i (by simp)))).symm
  | @insert i s hi ih =>
    have ho : Off (T i) (∏ j ∈ s, W.marginalRatio μ (T j)) := by
      refine Off.prod fun j hj ↦ ?_
      exact (hs j (mem_insert_of_mem hj) i (mem_insert_self _ _)
        (by rintro rfl; contradiction)).off_marginalRatio μ
    have he := ih (fun j hj k hk ↦ hs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    rw [prod_insert hi, ← mul_assoc, W.mul_marginalRatio μ, biUnion_insert,
      ← resample_resample, ← he, mul_comm W.val, resample_mul μ ho, mul_comm]

/-- Conditional cuts and a flat marginal imply product moments. -/
theorem productMoments_of_cuts
    (ho : Off (s.biUnion T) (resample μ D W.val))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W.Cut (T i) (T j) 1) :
    W.ProductMoments μ D s (fun i ↦ W.marginalRatio μ (T i)) := by
  intro t ht
  apply W.proj_eq μ D _ (Off.one _)
  have ht' : t.biUnion T ⊆ s.biUnion T := biUnion_subset_biUnion_of_subset_left T ht
  rw [marginalRatio_prod (fun i hi j hj ↦ hs i (ht hi) j (ht hj)), mul_one,
    resample_resample, union_comm, ← resample_resample, resample_fixed μ (ho.subset ht')]

variable (μ W)

private theorem resample_flat (ho : Off A (resample μ D W.val)) :
    resample μ D (W.marginal μ A).val = resample μ D W.val := by
  change resample μ D (resample μ A W.val) = _
  rw [resample_resample, union_comm, ← resample_resample, resample_fixed μ ho]

private theorem proj_ratio (ho : Off A (resample μ D W.val)) (F : Weight E G) :
    W.proj μ D (W.marginalRatio μ A * F.val) =
      ((W.marginal μ A).cond μ D F).val := by
  rw [cond_val]
  ext x
  rw [proj_apply, proj_apply, W.resample_flat μ ho, ← mul_assoc, W.mul_marginalRatio μ]
  rfl

private theorem cond_flat (ho : Off A (resample μ D W.val)) (F : Weight E G) :
    (W.marginal μ A).cond μ D (W.cond μ A F) = W.cond μ (D ∪ A) F := by
  apply Weight.ext
  rw [cond_val, cond_val, cond_val]
  ext x
  rw [proj_apply, proj_apply, W.resample_flat μ ho]
  change resample μ D (resample μ A W.val * W.proj μ A F.val) x / _ = _
  rw [mul_comm _ (W.proj μ A F.val), proj_mul_resample, resample_resample,
    ← resample_resample μ D A W.val]
  exact congrArg (fun q ↦ resample μ (D ∪ A) (W.val * F.val) x / q x)
    (W.resample_flat μ ho).symm

variable {W}

private theorem Cut.hellinger_flat (h : W.Cut A A r) (hr : 0 ≤ r)
    (ho : Off A (resample μ D W.val)) (F : Weight E G) :
    W.sq μ ((W.cond μ D F).root - (W.cond μ (D ∪ A) F).root) ≤
      2 * (r * W.entropy μ A F +
        W.rel μ ((W.marginal μ A).cond μ D F) (W.cond μ D F)) := by
  let U := W.marginal μ A
  let H := W.cond μ D F
  let Y := U.cond μ D F
  let Z := W.cond μ (D ∪ A) F
  have hy : Off D Y.val := U.cond_off μ _ _
  have hz : Off D Z.val := (W.cond_off μ _ _).subset subset_union_left
  have he : U.marginal μ D = W.marginal μ D := Weight.ext (W.resample_flat μ ho)
  have hd := (off_root hy).sub (off_root hz)
  have h₁ : W.sq μ (Y.root - Z.root) ≤ r * W.entropy μ A F := by
    rw [← W.sq_marginal μ hd, ← he, U.sq_marginal μ hd]
    have hl := U.root_distance_cond_le μ F (W.cond μ A F) D
    rw [show U.cond μ D (W.cond μ A F) = Z from W.cond_flat μ ho F] at hl
    exact hl.trans ((U.sq_le_mul μ (h.marginal_le μ hr) _).trans
      (mul_le_mul_of_nonneg_left (W.sq_root_le_rel μ _ _) hr))
  have h₂ := W.sq_sub_le μ (Y.root - Z.root) (Y.root - H.root)
  rw [show Y.root - Z.root - (Y.root - H.root) = H.root - Z.root by abel] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (W.sq_root_le_rel μ _ _)) zero_le_two)

/-- Local entropy on the exterior after integrating a common block.
One copy of the block entropy suffices for the entire family. -/
theorem entropy_increments_le (hr : 1 ≤ r) (ho : Off (s.biUnion T) (resample μ D W.val))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W.Cut (T i) (T j) 1)
    (hc : ∀ i ∈ s, W.Cut (T i) (T i) r) (F : Weight E G) :
    ∑ i ∈ s, (W.entropy μ (D ∪ T i) F - W.entropy μ D F) ≤
      (2 + 16 * (1 + 2 * log r) * r) * (W.entropy μ D F + ∑ i ∈ s, W.entropy μ (T i) F) := by
  let Y := fun i ↦ (W.marginal μ (T i)).cond μ D F
  let H := W.cond μ D F
  have hr' := zero_lt_one.trans_le hr
  have hl := log_nonneg hr
  have hA (i) (hi : i ∈ s) : Off (T i) (resample μ D W.val) :=
    ho.subset (subset_biUnion_of_mem T hi)
  have hR (i) (hi : i ∈ s) (x) : 0 ≤ W.marginalRatio μ (T i) x ∧
      W.marginalRatio μ (T i) x ≤ r :=
    ⟨(W.marginalRatio_pos μ _ _).le,
      (div_le_iff₀ (W.pos x)).mpr ((hc i hi).marginal_le μ hr'.le x)⟩
  have hm := (productMoments_of_cuts ho hs).sum_rel hr' hR F
    (Y := Y) (fun i hi ↦ W.proj_ratio μ (hA i hi) F)
  have hi (i) (hi : i ∈ s) :
      W.entropy μ (D ∪ T i) F - W.entropy μ D F ≤
        2 * W.entropy μ (T i) F + 16 * (1 + 2 * log r) *
          (r * W.entropy μ (T i) F + W.rel μ (Y i) H) := by
    have h₁ := ((hc i hi).extend_left D).entropy_split_of_hellinger μ hr F
    have h₂ := mul_le_mul_of_nonneg_left ((hc i hi).hellinger_flat μ hr'.le (hA i hi) F)
      (show 0 ≤ 8 * (1 + 2 * log r) by positivity)
    unfold Y H
    linarith only [h₁, h₂]
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hm) (by positivity))).trans ?_
  nlinarith only [W.entropy_nonneg μ F D]

theorem entropy_increments_le_quad (hr : 1 ≤ r) (ho : Off (s.biUnion T) (resample μ D W.val))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W.Cut (T i) (T j) 1)
    (hc : ∀ i ∈ s, W.Cut (T i) (T i) r) (F : Weight E G) :
    ∑ i ∈ s, (W.entropy μ (D ∪ T i) F - W.entropy μ D F) ≤
      34 * r ^ 2 * (W.entropy μ D F + ∑ i ∈ s, W.entropy μ (T i) F) := by
  refine (entropy_increments_le μ hr ho hs hc F).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (W.entropy_nonneg μ F _)
    (sum_nonneg fun _ _ ↦ W.entropy_nonneg μ F _))
  have hp := zero_lt_one.trans_le hr
  nlinarith only [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hp) hp.le,
    one_le_pow₀ (n := 2) hr, hr]

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem cut_of_off (h : Off B W.val) : W.Cut A B 1 :=
  ⟨W, ⟨1, fun _ ↦ one_pos⟩, h, Off.one A, fun _ ↦ by simp⟩

theorem tensorizes_of_off (h : Off A W.val) : W.Tensorizes μ A 1 := by
  intro F
  rw [one_mul]
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hc : W.Cut {i} A 1 := cut_of_off (h.subset (subset_insert i A))
    have ht := hc.entropy_union_le μ F zero_le_one
    rw [one_mul, singleton_union] at ht
    rw [sum_insert hi]
    exact ht.trans (add_le_add le_rfl (ih (h.subset (subset_insert i A))))

variable (W)

/-- Exact entropy decomposition into a block and its exterior. -/
theorem entropy_cond_marginal (D A : Finset E) (F : Weight E G) :
    (W.marginal μ D).entropy μ A (W.cond μ D F) =
      W.entropy μ (D ∪ A) F - W.entropy μ D F := by
  let U := W.marginal μ D
  let H := W.cond μ D F
  have hf : Off D H.val := W.cond_off μ _ _
  have he : U.entropy μ D H = 0 := by
    rw [entropy, U.cond_fixed μ hf, rel]
    simp
  have hc : U.Cut D A 1 := (cut_of_off (resample_off μ D W.val)).symm
  have hh := hc.entropy_union_le μ H zero_le_one
  rw [he, zero_add, one_mul] at hh
  have ha := (U.entropy_mono μ H (subset_union_right (s₁ := D) (s₂ := A))).antisymm hh
  rw [ha, W.entropy_marginal μ H subset_union_left hf,
    ← W.entropy_add_entropy_cond μ F subset_union_left, add_sub_cancel_left]

variable {W μ} {K : ℝ}

/-- Transfer tensorization of a marginal to entropy increments of the
original law. The marginal may contain many fewer active coordinates. -/
theorem Tensorizes.entropy_increments (h : (W.marginal μ D).Tensorizes μ A K)
    (F : Weight E G) :
    W.entropy μ (D ∪ A) F ≤ W.entropy μ D F +
      K * ∑ e ∈ A, (W.entropy μ (D ∪ {e}) F - W.entropy μ D F) := by
  have h' := h (W.cond μ D F)
  simp_rw [entropy_cond_marginal] at h'
  exact sub_le_iff_le_add'.mp h'

/-- Adding coordinates with flat marginal. Within each color class the
coordinates have pairwise conditional cuts of ratio one. The loss depends
on the number of colors and the single-coordinate bound, independently
of the number of coordinates. -/
theorem Tensorizes.extend_flat [Fintype ι] (h : W.Tensorizes μ D K)
    (hK : 0 ≤ K) (hr : 1 ≤ r) (ho : Off A (resample μ D W.val))
    (hc : ∀ i ∈ A, W.Cut {i} {i} r)
    (c : E → ι)
    (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i = c j → W.Cut {i} {j} 1) :
    W.Tensorizes μ (D ∪ A) ((1 + Fintype.card ι * (34 * r ^ 2)) * (K + 1)) := by
  classical
  intro F
  let X (e : E) := W.entropy μ {e} F
  let Y (e : E) := W.entropy μ (D ∪ {e}) F - W.entropy μ D F
  let S := ∑ e ∈ D ∪ A, X e
  let L := W.entropy μ D F + ∑ e ∈ A, X e
  have hX (i : E) : 0 ≤ X i := W.entropy_nonneg μ F _
  have hl : W.entropy μ D F ≤ L := le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hX i)
  have hL : L ≤ (K + 1) * S := by
    rw [add_mul, one_mul]
    exact add_le_add ((h F).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ ↦ hX i)) hK))
      (sum_le_sum_of_subset_of_nonneg subset_union_right (fun i _ _ ↦ hX i))
  have hb (j : ι) : ∑ e ∈ A with c e = j, Y e ≤ 34 * r ^ 2 * L := by
    let T := A.filter (fun e ↦ c e = j)
    have ht : T ⊆ A := filter_subset _ _
    have hm : Off (T.biUnion fun e ↦ {e}) (resample μ D W.val) := by
      rw [biUnion_singleton_eq_self]
      exact ho.subset ht
    refine (entropy_increments_le_quad μ hr hm ?_ (fun i hi ↦ hc i (ht hi)) F).trans ?_
    · intro i hi k hk hik
      exact hp i (ht hi) k (ht hk) hik
        ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ ↦ hX i))) (by positivity)
  have hs := sum_le_sum (s := univ) fun j _ ↦ hb j
  erw [Finset.sum_fiberwise A c Y, sum_const, card_univ, nsmul_eq_mul] at hs
  have ht := (tensorizes_of_off μ (W := W.marginal μ D) ho).entropy_increments F
  rw [one_mul] at ht
  refine (ht.trans (add_le_add hl hs)).trans ?_
  change L + Fintype.card ι * (34 * r ^ 2 * L) ≤ (1 + _ * _) * (K + 1) * S
  rw [mul_assoc (1 + _), ← mul_assoc (Fintype.card ι : ℝ), ← one_add_mul]
  exact mul_le_mul_of_nonneg_left hL (by positivity)

end LGT.HeatBath.Weight
