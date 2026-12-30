/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ControlledEntropy
import LGTLean.Net.EntanglementEntropy
import LGTLean.Net.SiteProducts
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.ProductVacuum.CutNorm
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Entropy.Conditional.ControlledContinuity
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.ManyBody.Sites.CutMatrix

/-!
# The entropy of a state with infinitely many states of a site, from finite boxes

Let `Ω` be a unit vector of `ℓ²(E → κ)`, with `E` a finite set of sites and `κ` any set. For finite
sets `s e ⊆ κ` let `Ω_s` be the normalized restriction of `Ω` to the configurations with states in
`s e` at every site `e` (`LGT.BoxEntropy.boxState`).

**The transfer** (`LGT.BoxEntropy.abs_regionEntropy_boxState_sub_le`). Let `Φ` be a unit vector on
the box `s` with `‖Ω - Φ‖ ≤ δ`, and `B` a set of sites. Closeness in norm alone does not bound the
entropy of `Ω`, since the space of a site has infinite dimension. Let `f : κ → ℕ` be a height, with
heights of at most `M_e` in `s e`, let the weight of `Ω` on `f(k_e) > M_e + j` for some `e ∈ B` be
at most `((δ/2) exp(-j/4))²`, and let the logarithm of the number of states of `B` with heights of
at most `M_e + j` be at most `D (1 + j)^a`. Then

`|S(Ω_{s'}) - S(Φ)| ≤ C_a √δ (1 + D)` for all `s' ⊇ s`,

`S` the entropy of `B`, and `C_a` a function of `a` only. The bound contains neither `s'` nor the
other sites. The same holds for the **mutual information** `I(B : J)` with any set `J` of sites
disjoint from `B` (`LGT.BoxEntropy.abs_regionMutualInformation_boxState_sub_le`).

*Proof.* The continuity bound of the entropy contains the dimension of the space of `B` only. So the
sets outside `B` can first be enlarged to `s'` at the cost of one step. Then the heights in `B` are
raised one by one. The distance of two successive restrictions decreases exponentially in `j`, and
the logarithm of the dimension grows like a power of `j`, so the errors have a finite sum.

**The entropy without a cutoff** (`LGT.BoxEntropy.configEntropy`), in `[0, ∞]`, is the limit of the
entropies of `Ω_s` as the finite sets `s e` grow
(`LGT.BoxEntropy.tendsto_regionEntropy_boxState`).

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `LGT.BoxEntropy.boxState` — the normalized restriction to a box.
* `LGT.BoxEntropy.configEntropy` — the entropy of a set of sites without a cutoff.
-/

open LGT.FluxTail ManyBody Matrix Entropy Filter Topology
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace BoxEntropy

variable {E κ : Type*} [Fintype E] [DecidableEq E] [DecidableEq κ]

/-- A vector on the box `s` as one on the box `s'`. -/
def boxExtend {s : E → Finset κ} (s' : E → Finset κ) (v : EuclideanSpace ℂ (Config fun e ↦ s e)) :
    EuclideanSpace ℂ (Config fun e ↦ s' e) :=
  boxRestr (boxConfig s') (boxIncl (boxConfig s) v)

omit [Fintype E] [DecidableEq E] [DecidableEq κ] in
theorem mem_range_boxConfig {s : E → Finset κ} {k : E → κ} :
    k ∈ Set.range (boxConfig s) ↔ ∀ e, k e ∈ s e :=
  ⟨by rintro ⟨x, rfl⟩ e; exact (x e).property, fun h ↦ ⟨fun e ↦ ⟨k e, h e⟩, rfl⟩⟩

omit [Fintype E] [DecidableEq E] [DecidableEq κ] in
theorem range_boxConfig_mono {s s' : E → Finset κ} (hs : ∀ e, s e ⊆ s' e) :
    Set.range (boxConfig s) ⊆ Set.range (boxConfig s') := fun _ hk ↦
  mem_range_boxConfig.2 fun e ↦ hs e (mem_range_boxConfig.1 hk e)

omit [DecidableEq κ] in
theorem boxIncl_boxExtend {s s' : E → Finset κ} (hs : ∀ e, s e ⊆ s' e)
    (v : EuclideanSpace ℂ (Config fun e ↦ s e)) :
    boxIncl (boxConfig s') (boxExtend s' v) = boxIncl (boxConfig s) v := by
  rw [boxExtend, boxIncl_boxRestr]
  refine lp.ext <| funext fun l ↦ ?_
  by_cases hl : l ∈ Set.range (boxConfig s')
  · rw [cut_apply_of_mem hl]
  · rw [cut_apply_of_notMem hl, boxIncl_apply_of_notMem]
    exact fun h ↦ hl (range_boxConfig_mono hs h)

/-! ### The entropy on a larger box -/

section Include

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The inclusion of the configurations of a smaller box. -/
def includeConfig {m m' : ι → Finset κ} (hm : ∀ i, m i ⊆ m' i) (a : Config fun i ↦ m i) :
    Config fun i ↦ m' i := fun i ↦ ⟨a i, hm i (a i).property⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem includeConfig_injective {m m' : ι → Finset κ} (hm : ∀ i, m i ⊆ m' i) :
    Function.Injective (includeConfig hm) := fun a a' h ↦ funext fun i ↦ by
  have h1 := congrArg Subtype.val (congrFun h i)
  exact Subtype.ext h1

/-- The matrix of the inclusion of configurations. -/
def includeMatrix {m m' : ι → Finset κ} (hm : ∀ i, m i ⊆ m' i) :
    Matrix (Config fun i ↦ m' i) (Config fun i ↦ m i) ℂ :=
  Matrix.of fun a b ↦ if a = includeConfig hm b then 1 else 0

theorem includeMatrix_conjTranspose_mul {m m' : ι → Finset κ} (hm : ∀ i, m i ⊆ m' i) :
    (includeMatrix hm)ᴴ * includeMatrix hm =
      (1 : Matrix (Config fun i ↦ m i) (Config fun i ↦ m i) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, includeMatrix, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    (includeConfig_injective hm).eq_iff]

variable {m m' : ι → Finset κ} (hm : ∀ i, m i ⊆ m' i) {k k' : ι' → Finset κ} (hk : ∀ i, k i ⊆ k' i)
  (C : Matrix (Config fun i ↦ m i) (Config fun i ↦ k i) ℂ)

theorem include_mul_mul_apply_include (a : Config fun i ↦ m i) (b : Config fun i ↦ k i) :
    (includeMatrix hm * C * (includeMatrix hk)ᴴ) (includeConfig hm a) (includeConfig hk b) =
      C a b := by
  simp [Matrix.mul_apply, includeMatrix, (includeConfig_injective hm).eq_iff,
    (includeConfig_injective hk).eq_iff, apply_ite star]

theorem include_mul_mul_apply_of_left {a : Config fun i ↦ m' i} (ha : ∀ a', a ≠ includeConfig hm a')
    (b : Config fun i ↦ k' i) : (includeMatrix hm * C * (includeMatrix hk)ᴴ) a b = 0 := by
  simp [Matrix.mul_apply, includeMatrix, ha]

theorem include_mul_mul_apply_of_right (a : Config fun i ↦ m' i) {b : Config fun i ↦ k' i}
    (hb : ∀ b', b ≠ includeConfig hk b') :
    (includeMatrix hm * C * (includeMatrix hk)ᴴ) a b = 0 := by
  simp [Matrix.mul_apply, includeMatrix, hb]

end Include

omit [Fintype E] [DecidableEq κ] in
theorem val_cutEquiv_symm (s : E → Finset κ) (B : Finset E) (a : RegionConfig (fun e ↦ s e) B)
    (b : ComplConfig (fun e ↦ s e) B) (e : E) :
    boxConfig s ((cutEquiv (fun e ↦ s e) B).symm (a, b)) e =
      if h : e ∈ B then (a ⟨e, h⟩ : κ) else b ⟨e, h⟩ := by
  change (((cutEquiv _ B).symm (a, b) e : s e) : κ) = _
  by_cases he : e ∈ B <;> simp [he]

theorem cutMatrix_boxExtend {s s' : E → Finset κ} (hs : ∀ e, s e ⊆ s' e) (B : Finset E)
    (v : EuclideanSpace ℂ (Config fun e ↦ s e)) :
    ManyBody.cutMatrix B (WithLp.ofLp (boxExtend s' v)) =
      includeMatrix (fun e : {e // e ∈ B} ↦ hs e) * ManyBody.cutMatrix B (WithLp.ofLp v) *
        (includeMatrix fun e : {e // e ∉ B} ↦ hs e)ᴴ := by
  ext a b
  have hval := val_cutEquiv_symm s' B a b
  have hout (h : ¬∀ e, boxConfig s' ((cutEquiv _ B).symm (a, b)) e ∈ s e) :
      ManyBody.cutMatrix B (WithLp.ofLp (boxExtend s' v)) a b = 0 :=
    boxIncl_apply_of_notMem _ v fun h' ↦ h (mem_range_boxConfig.1 h')
  by_cases ha : ∃ a', a = includeConfig (fun e : {e // e ∈ B} ↦ hs e) a'
  · by_cases hb : ∃ b', b = includeConfig (fun e : {e // e ∉ B} ↦ hs e) b'
    · obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      rw [include_mul_mul_apply_include]
      have h1 : boxConfig s' ((cutEquiv _ B).symm (includeConfig (fun e : {e // e ∈ B} ↦ hs e) a',
          includeConfig (fun e : {e // e ∉ B} ↦ hs e) b')) =
            boxConfig s ((cutEquiv _ B).symm (a', b')) := by
        funext e
        rw [hval, val_cutEquiv_symm]
        rfl
      exact (congrArg (fun x ↦ (boxIncl (boxConfig s) v : ℓ²(E → κ, ℂ)) x) h1).trans
        (boxIncl_apply_self _ v _)
    · rw [include_mul_mul_apply_of_right _ _ _ a fun b' h ↦ hb ⟨b', h⟩]
      refine hout fun h ↦ hb ⟨fun e ↦ ⟨b e, ?_⟩, rfl⟩
      have h2 := h e.val
      rwa [hval, dite_eq_right e.property] at h2
  · rw [include_mul_mul_apply_of_left _ _ _ (fun a' h ↦ ha ⟨a', h⟩) b]
    refine hout fun h ↦ ha ⟨fun e ↦ ⟨a e, ?_⟩, rfl⟩
    have h2 := h e.val
    rwa [hval, dite_eq_left e.property] at h2

/-- **More states with amplitude zero do not change the entropy.** -/
theorem regionEntropy_boxExtend {s s' : E → Finset κ} (hs : ∀ e, s e ⊆ s' e) (B : Finset E)
    (v : EuclideanSpace ℂ (Config fun e ↦ s e)) :
    regionEntropy (boxExtend s' v) B = regionEntropy v B := by
  have h1 : regionState (boxExtend s' v) B =
      singleKrausMap (includeMatrix fun e : {e // e ∈ B} ↦ hs e) (regionState v B) := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose, regionState_eq_cutMatrix_mul_conjTranspose,
      cutMatrix_boxExtend hs, singleKrausMap_apply]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (includeMatrix fun e : {e // e ∉ B} ↦ hs e)ᴴ,
      includeMatrix_conjTranspose_mul, Matrix.one_mul]
  rw [regionEntropy, regionEntropy, ← vonNeumannEntropy_singleKraus_isometry
    (includeMatrix fun e : {e // e ∈ B} ↦ hs e) (includeMatrix_conjTranspose_mul _) _
    (regionState_isHermitian B v)]
  exact vonNeumannEntropy_congr h1 _ _

omit [Fintype E] [DecidableEq κ] in
/-- The logarithm of the dimension of the space of `B`. -/
theorem log_exp_mul_card_le (s : E → Finset κ) (B : Finset E) :
    Real.log (Real.exp 1 * Fintype.card (RegionConfig (fun e ↦ s e) B)) ≤
      1 + ∑ e ∈ B, Real.log (s e).card := by
  have hcard : (Fintype.card (RegionConfig (fun e ↦ s e) B) : ℝ) = ∏ e ∈ B, ((s e).card : ℝ) := by
    rw [Fintype.card_pi, ← Finset.prod_coe_sort B fun e ↦ ((s e).card : ℝ)]
    push_cast
    exact Finset.prod_congr rfl fun e _ ↦ by rw [Fintype.card_coe]
  have h0 : 0 ≤ ∑ e ∈ B, Real.log (s e).card :=
    Finset.sum_nonneg fun e _ ↦ Real.log_natCast_nonneg _
  rw [hcard]
  by_cases h : ∀ e ∈ B, ((s e).card : ℝ) ≠ 0
  · rw [Real.log_mul (Real.exp_ne_zero 1) (Finset.prod_ne_zero_iff.2 h), Real.log_exp,
      Real.log_prod h]
  · push Not at h
    obtain ⟨e, he, h⟩ := h
    rw [Finset.prod_eq_zero he h, mul_zero, Real.log_zero]
    linarith

/-- A quantity that does not change with states of amplitude zero, and with a continuity bound
`c √d log (e dim B)` in the trace distance `d`, has such a bound between two boxes. -/
private theorem abs_sub_le_of_boxes
    {F : ∀ s : E → Finset κ, EuclideanSpace ℂ (Config fun e ↦ s e) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {B : Finset E}
    (hext : ∀ {s s' : E → Finset κ}, (∀ e, s e ⊆ s' e) → ∀ v, F s' (boxExtend s' v) = F s v)
    (hF : ∀ {s : E → Finset κ} {ψ φ : EuclideanSpace ℂ (Config fun e ↦ s e)}, ‖ψ‖ = 1 → ‖φ‖ = 1 →
      |F s ψ - F s φ| ≤ c * √(Matrix.traceDistance
        (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)))
        (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))) *
          Real.log (Real.exp 1 * Fintype.card (RegionConfig (fun e ↦ s e) B)))
    {s s' : E → Finset κ} (hs : ∀ e, s e ⊆ s' e) {u : EuclideanSpace ℂ (Config fun e ↦ s e)}
    {w : EuclideanSpace ℂ (Config fun e ↦ s' e)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {d D : ℝ}
    (hd : ‖boxIncl (boxConfig s) u - boxIncl (boxConfig s') w‖ ≤ d)
    (hD : ∑ e ∈ B, Real.log (s' e).card ≤ D) :
    |F s' w - F s u| ≤ c * √d * (1 + D) := by
  have hu' : ‖boxExtend s' u‖ = 1 := by
    rw [← (boxIncl (boxConfig s')).norm_map, boxIncl_boxExtend hs, LinearIsometry.norm_map, hu]
  have h1 := hF hw hu'
  rw [hext hs] at h1
  have h2 : ‖w - boxExtend s' u‖ ≤ d := by
    rw [← (boxIncl (boxConfig s')).norm_map, map_sub, boxIncl_boxExtend hs, norm_sub_rev]
    exact hd
  have h3 := (log_exp_mul_card_le s' B).trans (add_le_add_right hD 1)
  have h4 : 0 ≤ ∑ e ∈ B, Real.log (s' e).card :=
    Finset.sum_nonneg fun e _ ↦ Real.log_natCast_nonneg _
  have h5 : 0 ≤ 1 + D := by linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  gcongr
  exact (Matrix.traceDistance_vecMulVec_le_norm_sub hw hu').trans h2

/-! ### The normalized restriction -/

/-- **The normalized restriction of a vector to a box.** -/
def boxState (Ω : ℓ²(E → κ, ℂ)) (s : E → Finset κ) : EuclideanSpace ℂ (Config fun e ↦ s e) :=
  (‖cut (Set.range (boxConfig s)) Ω‖ : ℂ)⁻¹ • boxRestr (boxConfig s) Ω

omit [DecidableEq κ] in
theorem boxIncl_boxState (Ω : ℓ²(E → κ, ℂ)) (s : E → Finset κ) :
    boxIncl (boxConfig s) (boxState Ω s) =
      (‖cut (Set.range (boxConfig s)) Ω‖ : ℂ)⁻¹ • cut (Set.range (boxConfig s)) Ω := by
  rw [boxState, map_smul, boxIncl_boxRestr]

omit [Fintype E] [DecidableEq E] [DecidableEq κ] in
private theorem half_le_norm_cut {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s : E → Finset κ}
    (h : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖cut (Set.range (boxConfig s)) Ω‖ := by
  have h1 := norm_sub_norm_le Ω (cut (Set.range (boxConfig s)) Ω)
  rw [sub_cut_apply, hΩ] at h1
  linarith

omit [DecidableEq κ] in
theorem norm_boxState {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s : E → Finset κ}
    (h : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) : ‖boxState Ω s‖ = 1 := by
  have h0 := half_le_norm_cut hΩ h
  rw [← (boxIncl (boxConfig s)).norm_map, boxIncl_boxState]
  exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 (by linarith))

omit [DecidableEq κ] in
theorem norm_sub_boxIncl_boxState_le {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s : E → Finset κ}
    (h : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) :
    ‖Ω - boxIncl (boxConfig s) (boxState Ω s)‖ ≤
      2 * ‖cut (Set.range (boxConfig s))ᶜ Ω‖ := by
  have h0 := half_le_norm_cut hΩ h
  have h3 := norm_inv_norm_smul_sub_le_two_mul hΩ (Φ := cut (Set.range (boxConfig s)) Ω)
    (norm_pos_iff.1 (by linarith))
  rwa [← boxIncl_boxState, norm_sub_rev, norm_sub_rev (cut _ _), sub_cut_apply] at h3

omit [DecidableEq κ] in
/-- Two restrictions, one of them contained in the other, differ after normalization by at most four
times the weight between them. -/
theorem norm_boxIncl_boxState_sub_le {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s s' : E → Finset κ}
    (hs : ∀ e, s e ⊆ s' e) (h : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) :
    ‖boxIncl (boxConfig s) (boxState Ω s) - boxIncl (boxConfig s') (boxState Ω s')‖ ≤
      4 * ‖cut (Set.range (boxConfig s) : Set (E → κ))ᶜ (cut (Set.range (boxConfig s')) Ω)‖ := by
  have hsub := Set.compl_subset_compl.2 (range_boxConfig_mono hs)
  have h' : ‖cut (Set.range (boxConfig s'))ᶜ Ω‖ ≤ 1 / 2 := (norm_cut_le_of_subset hsub Ω).trans h
  have ha := half_le_norm_cut hΩ h
  have hb := half_le_norm_cut hΩ h'
  set b := cut (Set.range (boxConfig s')) Ω with hbdef
  have hab : cut (Set.range (boxConfig s)) b = cut (Set.range (boxConfig s)) Ω := by
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (boxConfig s)
    · rw [cut_apply_of_mem hl, cut_apply_of_mem hl, hbdef,
        cut_apply_of_mem (range_boxConfig_mono hs hl)]
    · rw [cut_apply_of_notMem hl, cut_apply_of_notMem hl]
  have hb0 : 0 < ‖b‖ := by linarith
  -- the unit vector of the larger window
  set ψ : ℓ²(E → κ, ℂ) := (‖b‖ : ℂ)⁻¹ • b with hψ
  have hψ1 : ‖ψ‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 hb0)
  set a : ℓ²(E → κ, ℂ) := (‖b‖ : ℂ)⁻¹ • cut (Set.range (boxConfig s)) Ω with haDef
  have hna : ‖a‖ = ‖b‖⁻¹ * ‖cut (Set.range (boxConfig s)) Ω‖ := by
    rw [haDef, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  have hna0 : 0 < ‖a‖ := by rw [hna]; exact mul_pos (inv_pos.2 hb0) (by linarith)
  have h3 := norm_inv_norm_smul_sub_le_two_mul hψ1 (Φ := a) (norm_pos_iff.1 hna0)
  have h4 : (‖a‖ : ℂ)⁻¹ • a = (‖cut (Set.range (boxConfig s)) Ω‖ : ℂ)⁻¹ •
      cut (Set.range (boxConfig s)) Ω := by
    have hbc : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    rw [hna, haDef, smul_smul]
    congr 1
    push_cast
    rw [mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ hbc, one_mul]
  have h5 : a - ψ = -((‖b‖ : ℂ)⁻¹ • cut (Set.range (boxConfig s))ᶜ b) := by
    rw [haDef, hψ, ← smul_sub, ← hab, ← sub_cut_apply, ← smul_neg, neg_sub]
  rw [boxIncl_boxState, boxIncl_boxState, ← h4]
  refine h3.trans ?_
  rw [h5, norm_neg, norm_smul, norm_inv, Complex.norm_real, norm_norm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h6 : ‖b‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hb0 two_pos]
    linarith
  linarith

private theorem exp_neg_div_eight_le (j : ℕ) : Real.exp (-(j / 8 : ℝ)) ≤ (8 / 9) ^ j := by
  have h1 : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
    have h2 := Real.add_one_le_exp (1 / 8 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at h2 ⊢
    linarith
  calc Real.exp (-(j / 8 : ℝ)) = Real.exp (-(1 / 8 : ℝ)) ^ j := by
        rw [← Real.exp_natCast_mul]
        ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 j

omit [DecidableEq κ] in
/-- The weight of `Ω` outside a box is at most its distance from any vector on the box. -/
theorem norm_cut_compl_le_norm_sub (Ω : ℓ²(E → κ, ℂ)) {s : E → Finset κ}
    (Φ : EuclideanSpace ℂ (Config fun e ↦ s e)) :
    ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ ‖Ω - boxIncl (boxConfig s) Φ‖ := by
  have h1 : cut (Set.range (boxConfig s))ᶜ Ω =
      cut (Set.range (boxConfig s))ᶜ (Ω - boxIncl (boxConfig s) Φ) := by
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (boxConfig s)
    · rw [cut_apply_of_notMem (by simpa using hl), cut_apply_of_notMem (by simpa using hl)]
    · rw [cut_apply_of_mem hl, cut_apply_of_mem hl]
      change _ = Ω l - boxIncl (boxConfig s) Φ l
      rw [boxIncl_apply_of_notMem _ _ hl, sub_zero]
  rw [h1]
  exact norm_cut_apply_le _ _

/-- The constant of the transfer, a function of the power in the growth of the logarithm of the
number of states. -/
def transferConst (a : ℕ) : ℝ := 2 + 3 / 2 * ∑' i : ℕ, ((i : ℝ) + 2) ^ a * (8 / 9) ^ i

theorem summable_transferConst (a : ℕ) :
    Summable fun i : ℕ ↦ ((i : ℝ) + 2) ^ a * (8 / 9 : ℝ) ^ i := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ a * (8 / 9 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one a (by norm_num)
  refine (((summable_nat_add_iff 2).2 h1).mul_left ((8 / 9 : ℝ) ^ 2)⁻¹).congr fun i ↦ ?_
  push_cast
  rw [pow_add]
  field_simp

theorem two_le_transferConst (a : ℕ) : 2 ≤ transferConst a :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity))

omit [DecidableEq κ] in
/-- **The transfer for a quantity with a continuity bound**: the summation over the heights. -/
private theorem abs_boxState_sub_le
    {F : ∀ s : E → Finset κ, EuclideanSpace ℂ (Config fun e ↦ s e) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {B : Finset E}
    (hF : ∀ {s s' : E → Finset κ}, (∀ e, s e ⊆ s' e) →
      ∀ {u : EuclideanSpace ℂ (Config fun e ↦ s e)} {w : EuclideanSpace ℂ (Config fun e ↦ s' e)},
        ‖u‖ = 1 → ‖w‖ = 1 → ∀ {d D : ℝ}, ‖boxIncl (boxConfig s) u - boxIncl (boxConfig s') w‖ ≤ d →
          ∑ e ∈ B, Real.log (s' e).card ≤ D → |F s' w - F s u| ≤ c * √d * (1 + D))
    {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s : E → Finset κ}
    {Φ : EuclideanSpace ℂ (Config fun e ↦ s e)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (boxConfig s) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) {f : κ → ℕ} {M : E → ℕ}
    (hM : ∀ e ∈ B, ∀ l ∈ s e, f l ≤ M e)
    (htail : ∀ j : ℕ, ‖cut {k : E → κ | ∃ e ∈ B, M e + j < f (k e)} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {D : ℝ} (hD : 0 ≤ D) {a : ℕ} {s' : E → Finset κ}
    (hs' : ∀ e, s e ⊆ s' e) (hdim : ∀ j : ℕ,
      ∑ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ M e + j).card ≤ D * (1 + j) ^ a) :
    |F s' (boxState Ω s') - F s Φ| ≤ transferConst a * c * √δ * (1 + D) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  -- the weight outside the first box is at most `δ`
  have hcut : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ δ := (norm_cut_compl_le_norm_sub Ω Φ).trans hd
  -- the boxes: outside `B` that of `s'`, in `B` heights of at most `M + j`
  let N : ℕ → E → Finset κ := fun j e ↦
    if e ∈ B then (s' e).filter fun l ↦ f l ≤ M e + j else s' e
  have hNin {j e} (he : e ∈ B) : N j e = (s' e).filter fun l ↦ f l ≤ M e + j := by
    simp only [N, he, ite_true]
  have hNout {j e} (he : e ∉ B) : N j e = s' e := by simp only [N, he, ite_false]
  have hsN : ∀ j e, s e ⊆ N j e := fun j e l hl ↦ by
    by_cases he : e ∈ B
    · rw [hNin he]
      exact Finset.mem_filter.2 ⟨hs' e hl, (hM e he l hl).trans (Nat.le_add_right _ _)⟩
    · rw [hNout he]; exact hs' e hl
  have hNN : ∀ j e, N j e ⊆ N (j + 1) e := fun j e l hl ↦ by
    by_cases he : e ∈ B
    · rw [hNin he] at hl ⊢
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
      exact Finset.mem_filter.2 ⟨h1, by omega⟩
    · rw [hNout he] at hl ⊢
      exact hl
  have hNhalf : ∀ j, ‖cut (Set.range (boxConfig (N j)))ᶜ Ω‖ ≤ 1 / 2 := fun j ↦
    (norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_boxConfig_mono (hsN j))) Ω).trans hhalf
  have hNδ : ∀ j, ‖cut (Set.range (boxConfig (N j)))ᶜ Ω‖ ≤ δ := fun j ↦
    (norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_boxConfig_mono (hsN j))) Ω).trans hcut
  have hunit : ∀ j, ‖boxState Ω (N j)‖ = 1 := fun j ↦ norm_boxState hΩ (hNhalf j)
  set r : ℝ := √δ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h2 : √2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
  have h3' : √3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  -- the logarithms of the dimensions of `B`
  have hlog : ∀ j : ℕ, ∑ e ∈ B, Real.log (N j e).card ≤ D * (1 + j) ^ a := fun j ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he ↦ ?_)) (hdim j)
    rw [hNin he]
  -- one step
  have hstep : ∀ i : ℕ, |F (N (i + 1)) (boxState Ω (N (i + 1))) - F (N i) (boxState Ω (N i))| ≤
      3 / 2 * (c * r * (1 + D)) * (((i : ℝ) + 2) ^ a * (8 / 9) ^ i) := fun i ↦ by
    have hsub : cut (Set.range (boxConfig (N i)))ᶜ (cut (Set.range (boxConfig (N (i + 1)))) Ω) =
        cut (Set.range (boxConfig (N i)))ᶜ (cut (Set.range (boxConfig (N (i + 1))))
          (cut {k : E → κ | ∃ e ∈ B, M e + i < f (k e)} Ω)) := by
      refine lp.ext <| funext fun l ↦ ?_
      by_cases h4 : l ∈ Set.range (boxConfig (N i))
      · rw [cut_apply_of_notMem (by simpa using h4), cut_apply_of_notMem (by simpa using h4)]
      have h4' : l ∈ (Set.range (boxConfig (N i)))ᶜ := h4
      rw [cut_apply_of_mem h4', cut_apply_of_mem h4']
      by_cases h5 : l ∈ Set.range (boxConfig (N (i + 1)))
      · rw [cut_apply_of_mem h5, cut_apply_of_mem h5, cut_apply_of_mem]
        rw [mem_range_boxConfig] at h4 h5
        push Not at h4
        obtain ⟨e, he⟩ := h4
        have h6 := h5 e
        have heB : e ∈ B := by
          by_contra hne
          rw [hNout hne] at he h6
          exact he h6
        rw [hNin heB, Finset.mem_filter] at he h6
        exact ⟨e, heB, not_le.1 fun h ↦ he ⟨h6.1, h⟩⟩
      · rw [cut_apply_of_notMem h5, cut_apply_of_notMem h5]
    have hdist : ‖boxIncl (boxConfig (N i)) (boxState Ω (N i)) -
        boxIncl (boxConfig (N (i + 1))) (boxState Ω (N (i + 1)))‖ ≤
          2 * δ * Real.exp (-(i / 4 : ℝ)) := by
      refine (norm_boxIncl_boxState_sub_le hΩ (hNN i) (hNhalf i)).trans ?_
      rw [hsub]
      set v := cut {k : E → κ | ∃ e ∈ B, M e + i < f (k e)} Ω
      have h3 := norm_cut_apply_le (Set.range (boxConfig (N i)))ᶜ
        (cut (Set.range (boxConfig (N (i + 1)))) v)
      have h4 := (norm_cut_apply_le (Set.range (boxConfig (N (i + 1)))) v).trans (htail i)
      linarith
    refine (hF (hNN i) (hunit i) (hunit (i + 1)) hdist (hlog (i + 1))).trans ?_
    have h5 : √(2 * δ * Real.exp (-(i / 4 : ℝ))) ≤ √2 * r * (8 / 9) ^ i := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_half, show -(i / 4 : ℝ) / 2 = -(i / 8 : ℝ) by ring]
      exact exp_neg_div_eight_le i
    have h6 : 1 + D * (1 + ((i + 1 : ℕ) : ℝ)) ^ a ≤ (1 + D) * ((i : ℝ) + 2) ^ a := by
      have h7 : (1 : ℝ) ≤ ((i : ℝ) + 2) ^ a :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      have h8 : 1 + ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 2 := by push_cast; ring
      rw [h8, add_mul, one_mul]
      linarith
    calc c * √(2 * δ * Real.exp (-(i / 4 : ℝ))) * (1 + D * (1 + ((i + 1 : ℕ) : ℝ)) ^ a)
        ≤ c * (√2 * r * (8 / 9) ^ i) * ((1 + D) * ((i : ℝ) + 2) ^ a) := by gcongr
      _ = √2 * (c * r * (1 + D) * (((i : ℝ) + 2) ^ a * (8 / 9) ^ i)) := by ring
      _ ≤ 3 / 2 * (c * r * (1 + D) * (((i : ℝ) + 2) ^ a * (8 / 9) ^ i)) := by gcongr
      _ = _ := by ring
  -- the first step
  have h0 : |F (N 0) (boxState Ω (N 0)) - F s Φ| ≤ 2 * (c * r * (1 + D)) := by
    have hdist : ‖boxIncl (boxConfig s) Φ - boxIncl (boxConfig (N 0)) (boxState Ω (N 0))‖ ≤
        3 * δ := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (boxIncl (boxConfig s) Φ) Ω
        (boxIncl (boxConfig (N 0)) (boxState Ω (N 0)))
      rw [norm_sub_rev _ Ω] at h3
      have h5 := norm_sub_boxIncl_boxState_le hΩ (hNhalf 0)
      linarith [hNδ 0]
    have h4 : ∑ e ∈ B, Real.log (N 0 e).card ≤ D := by simpa using hlog 0
    refine (hF (hsN 0) hΦ (hunit 0) hdist h4).trans ?_
    calc c * √(3 * δ) * (1 + D) = √3 * (c * r * (1 + D)) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ _ := by gcongr
  -- the sum of the steps
  have hsum : ∀ j : ℕ, |F (N j) (boxState Ω (N j)) - F s Φ| ≤ 2 * (c * r * (1 + D)) +
      3 / 2 * (c * r * (1 + D)) * ∑ i ∈ Finset.range j, ((i : ℝ) + 2) ^ a * (8 / 9) ^ i := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ i ih =>
      refine (abs_sub_le _ (F (N i) (boxState Ω (N i))) _).trans
        ((add_le_add (hstep i) ih).trans_eq ?_)
      rw [Finset.sum_range_succ]
      ring
  -- after finitely many steps the box is that of `s'`
  have hlast : N (∑ e, (s' e).sup f) = s' := by
    funext e
    by_cases he : e ∈ B
    · rw [hNin he, Finset.filter_true_of_mem]
      intro l hl
      have h1 := Finset.single_le_sum (f := fun e ↦ (s' e).sup f) (fun e _ ↦ Nat.zero_le _)
        (Finset.mem_univ e)
      have h2 := Finset.le_sup (f := f) hl
      omega
    · exact hNout he
  have h7 := hsum (∑ e, (s' e).sup f)
  rw [hlast] at h7
  refine h7.trans ?_
  have h8 := (summable_transferConst a).sum_le_tsum (Finset.range (∑ e, (s' e).sup f))
    fun _ _ ↦ by positivity
  calc _ ≤ 2 * (c * r * (1 + D)) + 3 / 2 * (c * r * (1 + D)) *
        ∑' i : ℕ, ((i : ℝ) + 2) ^ a * (8 / 9) ^ i := by gcongr
    _ = _ := by rw [transferConst]; ring

/-- **The transfer of the entropy.** Let `Ω` be a unit vector of `ℓ²(E → κ)`, `Φ` a unit vector on
the box `s` with `‖Ω - Φ‖ ≤ δ`, and `B` a set of sites. Let the weight of `Ω` outside the box be at
most `1/4`, let the heights `f` of the states in `s e`, `e ∈ B`, be at most `M_e`, and let the
weight of `Ω` on `f(k_e) > M_e + j` for some `e ∈ B` be at most `((δ/2) exp(-j/4))²`, for every `j`.
Let `s' ⊇ s`, and let the logarithm of the number of states of `B` in `s'` with heights of at most
`M_e + j` be at most `D (1 + j)^a`. The entropy on `B` of the normalized restriction of `Ω` to `s'`
differs from that of `Φ` by at most `4 C_a √δ (1 + D)`. -/
theorem abs_regionEntropy_boxState_sub_le {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s : E → Finset κ}
    {Φ : EuclideanSpace ℂ (Config fun e ↦ s e)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (boxConfig s) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) (B : Finset E) {f : κ → ℕ} {M : E → ℕ}
    (hM : ∀ e ∈ B, ∀ l ∈ s e, f l ≤ M e)
    (htail : ∀ j : ℕ, ‖cut {k : E → κ | ∃ e ∈ B, M e + j < f (k e)} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {D : ℝ} (hD : 0 ≤ D) {a : ℕ} {s' : E → Finset κ}
    (hs' : ∀ e, s e ⊆ s' e) (hdim : ∀ j : ℕ,
      ∑ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ M e + j).card ≤ D * (1 + j) ^ a) :
    |regionEntropy (boxState Ω s') B - regionEntropy Φ B| ≤ transferConst a * 4 * √δ * (1 + D) := by
  refine abs_boxState_sub_le (F := fun _ ψ ↦ regionEntropy ψ B) (c := 4) (by norm_num)
    (fun hs _ _ hu hw _ _ hd hD ↦ abs_sub_le_of_boxes (F := fun _ ψ ↦ regionEntropy ψ B)
      (by norm_num) (fun hs v ↦ regionEntropy_boxExtend hs B v) (fun hψ hφ ↦
        abs_regionEntropy_sub_le_sqrt_traceDistance _ _ _ hψ hφ B) hs hu hw hd hD)
    hΩ hΦ hd hhalf hM htail hD hs' hdim

/-- The continuity bound of the mutual information, on the box `s`. -/
private theorem abs_regionMutualInformation_box_sub_le {B J : Finset E} (hBJ : Disjoint B J)
    {s : E → Finset κ} {ψ φ : EuclideanSpace ℂ (Config fun e ↦ s e)} (hψ : ‖ψ‖ = 1)
    (hφ : ‖φ‖ = 1) : |regionMutualInformation ψ B J - regionMutualInformation φ B J| ≤
      8 * √(Matrix.traceDistance (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)))
        (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))) *
          Real.log (Real.exp 1 * Fintype.card (RegionConfig (fun e ↦ s e) B)) :=
  abs_regionMutualInformation_sub_le_of_traceDistance _ hψ hφ hBJ

/-- **The transfer of the mutual information.** In the situation of
`LGT.BoxEntropy.abs_regionEntropy_boxState_sub_le`, let `J` be a set of sites disjoint from `B`. The
mutual information `I(B : J)` of the normalized restriction of `Ω` to `s'` differs from that of `Φ`
by at most `8 C_a √δ (1 + D)`. The set `J` does not enter the bound. -/
theorem abs_regionMutualInformation_boxState_sub_le {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1)
    {s : E → Finset κ} {Φ : EuclideanSpace ℂ (Config fun e ↦ s e)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (boxConfig s) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) {B J : Finset E} (hBJ : Disjoint B J)
    {f : κ → ℕ} {M : E → ℕ} (hM : ∀ e ∈ B, ∀ l ∈ s e, f l ≤ M e)
    (htail : ∀ j : ℕ, ‖cut {k : E → κ | ∃ e ∈ B, M e + j < f (k e)} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {D : ℝ} (hD : 0 ≤ D) {a : ℕ} {s' : E → Finset κ}
    (hs' : ∀ e, s e ⊆ s' e) (hdim : ∀ j : ℕ,
      ∑ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ M e + j).card ≤ D * (1 + j) ^ a) :
    |regionMutualInformation (boxState Ω s') B J - regionMutualInformation Φ B J| ≤
      transferConst a * 8 * √δ * (1 + D) := by
  refine abs_boxState_sub_le (F := fun _ ψ ↦ regionMutualInformation ψ B J) (c := 8) (by norm_num)
    (fun hs _ _ hu hw _ _ hd hD ↦ abs_sub_le_of_boxes
      (F := fun _ ψ ↦ regionMutualInformation ψ B J) (by norm_num)
      (fun hs v ↦ by simp only [regionMutualInformation, regionEntropy_boxExtend hs])
      (fun hψ hφ ↦ abs_regionMutualInformation_box_sub_le hBJ hψ hφ) hs hu hw hd hD)
    hΩ hΦ hd hhalf hM htail hD hs' hdim

/-! ### The entropy without a cutoff -/

/-- The coefficients of a function of the configurations, with the states of the sites of `B` as
rows and those of the other sites as columns. -/
def splitMatrix (Ω : (E → κ) → ℂ) (B : Finset E) (a : {e // e ∈ B} → κ) (b : {e // e ∉ B} → κ) :
    ℂ := Ω fun e ↦ if h : e ∈ B then a ⟨e, h⟩ else b ⟨e, h⟩

/-- **The entropy of a set `B` of sites** with any number of states, without a cutoff, in `[0, ∞]`:
the supremum of the weighted entropies of the restrictions to finitely many configurations of `B`
and of its complement. -/
def configEntropy (Ω : (E → κ) → ℂ) (B : Finset E) : ℝ≥0∞ :=
  SiteEntropy.entanglementEntropy (splitMatrix Ω B)

/-- The weight in a box times the entropy of the normalized restriction is the weighted entropy of
the finite section. -/
theorem sq_mul_regionEntropy_boxState {Ω : ℓ²(E → κ, ℂ)} {s : E → Finset κ}
    (h : 0 < ‖cut (Set.range (boxConfig s)) Ω‖) (B : Finset E) :
    ‖cut (Set.range (boxConfig s)) Ω‖ ^ 2 * regionEntropy (boxState Ω s) B =
      SiteEntropy.weightedEntropy (Matrix.of fun (a : RegionConfig (fun e ↦ s e) B)
        (b : ComplConfig (fun e ↦ s e) B) ↦
          splitMatrix Ω B (fun e ↦ (a e : κ)) fun e ↦ (b e : κ)) := by
  set n := ‖cut (Set.range (boxConfig s)) Ω‖ with hn
  set A := Matrix.of fun (a : RegionConfig (fun e ↦ s e) B) (b : ComplConfig (fun e ↦ s e) B) ↦
    splitMatrix Ω B (fun e ↦ (a e : κ)) fun e ↦ (b e : κ)
  have hunit : ‖boxState Ω s‖ = 1 := by
    rw [← (boxIncl (boxConfig s)).norm_map, boxIncl_boxState]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 h)
  have h2 : A = (n : ℂ) •
      ProductVacuum.cutMatrix B (WithLp.toLp 1 (WithLp.ofLp (boxState Ω s))) := by
    ext a b
    change _ = (n : ℂ) * ((n : ℂ)⁻¹ * Ω (boxConfig s ((cutEquiv _ B).symm (a, b))))
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h.ne'), one_mul]
    exact congrArg (fun x ↦ Ω x) (funext fun e ↦ (val_cutEquiv_symm s B a b e).symm)
  have h3 := ProductVacuum.regionState_eq_cutMatrix (A := B) (boxState Ω s)
  rw [h2, SiteEntropy.weightedEntropy_smul (by rw [← h3, trace_regionState_eq_one hunit])]
  rw [regionEntropy, vonNeumannEntropy_congr h3 _ (isHermitian_mul_conjTranspose_self _)]

omit [DecidableEq E] [Fintype E] [DecidableEq κ] in
theorem eventually_mem_range_section {P : E → Prop} (x : {e // P e} → κ) :
    ∀ᶠ s : E → Finset κ in atTop,
      x ∈ Set.range fun (a : ∀ e : {e // P e}, s e) e ↦ (a e : κ) := by
  classical
  filter_upwards [eventually_ge_atTop fun e ↦ if h : P e then {x ⟨e, h⟩} else ∅] with s hs
  refine ⟨fun e ↦ ⟨x e, ?_⟩, rfl⟩
  exact hs e.val (by simp only [e.property, ↓reduceDIte, Finset.mem_singleton])

omit [Fintype E] [DecidableEq E] [DecidableEq κ] in
/-- The weight inside a box tends to the norm. -/
theorem tendsto_norm_cut_box (Ω : ℓ²(E → κ, ℂ)) :
    Tendsto (fun s : E → Finset κ ↦ ‖cut (Set.range (boxConfig s)) Ω‖) atTop (𝓝 ‖Ω‖) := by
  classical
  have hs := FluxTail.summable_norm_sq Ω
  have h1 : Tendsto (fun s : E → Finset κ ↦ ‖cut (Set.range (boxConfig s)) Ω‖ ^ 2) atTop
      (𝓝 (‖Ω‖ ^ 2)) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ Eventually.of_forall fun s ↦ ?_⟩
    · rw [← FluxTail.tsum_norm_sq] at hc
      obtain ⟨t, ht⟩ := (hs.hasSum.eventually (lt_mem_nhds hc)).exists
      filter_upwards [eventually_ge_atTop fun e ↦ t.image fun k ↦ k e] with s hs'
      refine ht.trans_le ?_
      rw [norm_cut_sq]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_))
        ((hs.indicator _).sum_le_tsum t fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      rw [Set.indicator_of_mem]
      exact mem_range_boxConfig.2 fun e ↦ hs' e (Finset.mem_image_of_mem _ hk)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_apply_le _ _) 2).trans_lt hc
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2

/-- **The entropy without a cutoff is the limit of the entropies on boxes**, for every unit vector
`Ω`, as the finite sets of states of all sites grow, in any way. -/
theorem tendsto_regionEntropy_boxState {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) (B : Finset E) :
    Tendsto (fun s : E → Finset κ ↦ ENNReal.ofReal (regionEntropy (boxState Ω s) B)) atTop
      (𝓝 (configEntropy Ω B)) := by
  have hn := tendsto_norm_cut_box Ω
  rw [hΩ] at hn
  have h0 := ENNReal.tendsto_ofReal (hn.pow 2)
  rw [one_pow, ENNReal.ofReal_one] at h0
  have h := SiteEntropy.tendsto_ofReal_weightedEntropy (splitMatrix Ω B)
    (F := atTop (α := E → Finset κ))
    (a := fun s ↦ RegionConfig (fun e ↦ s e) B) (b := fun s ↦ ComplConfig (fun e ↦ s e) B)
    (f := fun s a e ↦ (a e : κ)) (g := fun s b e ↦ (b e : κ))
    (fun s a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    (fun s b b' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    (fun x ↦ eventually_mem_range_section x) fun y ↦ eventually_mem_range_section y
  have h1 := ENNReal.Tendsto.div h (Or.inr one_ne_zero) h0 (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hn.eventually (lt_mem_nhds one_pos)] with s hs
  rw [← sq_mul_regionEntropy_boxState hs, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (pow_pos hs 2)).ne' ENNReal.ofReal_ne_top

/-- A bound for all large boxes is a bound for the entropy without a cutoff. -/
theorem configEntropy_le_of_eventually {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {B : Finset E} {b : ℝ}
    (h : ∀ᶠ s : E → Finset κ in atTop, regionEntropy (boxState Ω s) B ≤ b) :
    configEntropy Ω B ≤ ENNReal.ofReal b :=
  le_of_tendsto (tendsto_regionEntropy_boxState hΩ B)
    (h.mono fun _ hs ↦ ENNReal.ofReal_le_ofReal hs)

omit [Fintype E] [DecidableEq κ] in
/-- The entropy of the empty set is zero. -/
theorem configEntropy_empty [Finite E] {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) :
    configEntropy Ω ∅ = 0 := by
  classical
  have := Fintype.ofFinite E
  have h := configEntropy_le_of_eventually hΩ (B := ∅) (b := 0) (by
    have hn := tendsto_norm_cut_box Ω
    rw [hΩ] at hn
    filter_upwards [hn.eventually (lt_mem_nhds one_pos)] with s hs
    refine (regionEntropy_empty _ _ ?_).le
    rw [← (boxIncl (boxConfig s)).norm_map, boxIncl_boxState]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 hs))
  simpa using h

/-- **The entropy on a box is at most four times the entropy without a cutoff**, if the weight
outside the box is at most `1/4`. -/
theorem regionEntropy_boxState_le {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {s : E → Finset κ}
    (h : ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2) {B : Finset E} {b : ℝ} (hb0 : 0 ≤ b)
    (hb : configEntropy Ω B ≤ ENNReal.ofReal b) : regionEntropy (boxState Ω s) B ≤ 4 * b := by
  have hn := half_le_norm_cut hΩ h
  have h1 := (SiteEntropy.ofReal_weightedEntropy_le (splitMatrix Ω B)
    (f := fun (a : RegionConfig (fun e ↦ s e) B) e ↦ (a e : κ))
    (g := fun (b : ComplConfig (fun e ↦ s e) B) e ↦ (b e : κ))
    (fun a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    (fun b b' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))).trans hb
  rw [← sq_mul_regionEntropy_boxState (by linarith), ENNReal.ofReal_le_ofReal_iff hb0] at h1
  have h2 : 0 ≤ regionEntropy (boxState Ω s) B := regionEntropy_nonneg (norm_boxState hΩ h) _
  have h3 : 1 / 4 ≤ ‖cut (Set.range (boxConfig s)) Ω‖ ^ 2 := by nlinarith
  nlinarith

/-- The finite sections of the coefficients of a unit vector have norm at most one. -/
theorem sum_norm_sq_splitMatrix_le {𝔼 X : Type*} [DecidableEq 𝔼] {Ω : ConfigL2 𝔼 X}
    (hΩ : ‖Ω‖ = 1) (S : Finset 𝔼)
    (t : Finset ({e // e ∈ S} → X)) (t' : Finset ({e // e ∉ S} → X)) :
    ∑ x ∈ t, ∑ y ∈ t', ‖splitMatrix Ω S x y‖ ^ 2 ≤ 1 := by
  classical
  let g : ({e // e ∈ S} → X) × ({e // e ∉ S} → X) → 𝔼 → X :=
    fun q e ↦ if h : e ∈ S then q.1 ⟨e, h⟩ else q.2 ⟨e, h⟩
  have hg : Function.Injective g := fun q q' h ↦ by
    refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
    · simpa only [g, dite_eq_left e.property] using congrFun h e
    · simpa only [g, dite_eq_right e.property] using congrFun h e
  have h1 : Summable fun k ↦ ‖Ω k‖ ^ 2 := memℓp_two_iff.1 (lp.memℓp Ω)
  have h2 : ∑' k, ‖Ω k‖ ^ 2 = 1 := by
    rw [tsum_norm_sq, hΩ, one_pow]
  rw [← Finset.sum_product', ← h2]
  calc ∑ q ∈ t ×ˢ t', ‖splitMatrix Ω S q.1 q.2‖ ^ 2 =
        ∑ k ∈ (t ×ˢ t').map ⟨g, hg⟩, ‖Ω k‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := h1.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

/-- Multiplication with contractions that depend on one side only does not increase the entropy. -/
theorem configEntropy_le_of_sign {𝔼 X : Type*} [DecidableEq 𝔼]
    {Ω Ω' : (𝔼 → X) → ℂ} {S : Finset 𝔼}
    (hΩ : ∀ (s : Finset ({e // e ∈ S} → X)) (s' : Finset ({e // e ∉ S} → X)),
      ∑ x ∈ s, ∑ y ∈ s', ‖splitMatrix Ω S x y‖ ^ 2 ≤ 1)
    {u : ({e // e ∈ S} → X) → ℂ} {w : ({e // e ∉ S} → X) → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hw : ∀ y, ‖w y‖ ≤ 1) (h : ∀ x y, splitMatrix Ω' S x y = u x * w y * splitMatrix Ω S x y) :
    configEntropy Ω' S ≤ configEntropy Ω S := by
  have h1 := SiteEntropy.entanglementEntropy_controlled_le hΩ (fun _ ↦ ()) (fun _ ↦ ())
    (u := fun x _ ↦ u x) (v := fun y _ ↦ w y) (fun x _ ↦ hu x) fun y _ ↦ hw y
  have h2 : splitMatrix Ω' S = fun x y ↦ u x * (w y * splitMatrix Ω S x y) :=
    funext fun x ↦ funext fun y ↦ by rw [h, mul_assoc]
  rw [Fintype.card_unit, Nat.cast_one, Real.log_one, add_zero, ENNReal.ofReal_zero, add_zero] at h1
  rwa [configEntropy, h2]

end BoxEntropy

end LGT

end
