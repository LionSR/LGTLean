/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDLocalCutoff
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Entropy.Conditional.ControlledContinuity
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Entropy and mutual information of a state of integer fluxes from its approximation with a cutoff

Let `Ω` be a unit vector of `ℓ²` of the integer fluxes of finitely many links. Give every link a
height `M_e`, and let `Φ` be a unit vector supported on the fluxes `|l_e| ≤ M_e` with
`‖Ω - Φ‖ ≤ δ`. Closeness in norm alone does not bound the entropy of `Ω` by that of `Φ`, since the
space of a link has infinite dimension. For the entropy of a set `B` of links it is enough to know
the tails of the links of `B`: if the weight of `Ω` on `|l_e| > M_e + j` for some `e ∈ B` is at most
`((δ / 2) exp (-j / 4))²` for every `j`, then

`|S(Ω_{M'}) - S(Φ)| ≤ 500 √δ (1 + ∑_{e ∈ B} log (2 M_e + 3))` for all heights `M' ≥ M`,

`S` the entropy of `B` and `Ω_{M'}` the normalized restriction of `Ω` to `|l_e| ≤ M'_e`
(`LGT.CompactQED.abs_regionEntropy_heightState_sub_le`). Nothing on the right depends on `M'`, on
the number of the other links or on their heights. The entropy of a density operator on an
infinite-dimensional space is not defined in this library; the statement is about all restrictions.

The same holds, with `1000` in place of `500`, for the **mutual information** `I(B : J)` of `B` with
any set `J` of links disjoint from `B`
(`LGT.CompactQED.abs_regionMutualInformation_heightState_sub_le`): the continuity bound of the
mutual information (`ManyBody.abs_regionMutualInformation_sub_le_of_traceDistance`) also contains
the dimension of the space of `B` only.

*Proof.* The continuity bound of the entropy (`Entropy.abs_vonNeumannEntropy_sub_le_sqrt`) contains
the dimension of the space of `B` only. So the heights of the links outside `B` can first be raised
from `M_e` to `M'_e` at the cost of one step. Then the heights in `B` are raised one by one, from
`M_e + j` to `M_e + j + 1`. Two successive restrictions differ by the weight on `|l_e| > M_e + j`,
`e ∈ B`, and to normalize them costs a constant factor. The distance decreases exponentially in `j`,
and the logarithm of the dimension increases linearly, so that the errors have a finite sum.

**Compact QED with a gap**; the gap `Δ` is a hypothesis.

* One height for all links of a finite lattice, of order `log L / log log L`
  (`LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le`): the error is a power of `1 / L`.
* The heights `⌈log (n + d(e, c))⌉` on the `L × L` square lattice
  (`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`): for a set `B` of links at distance
  at most `n` from `c`, **the error is at most `n^{-s}`, with constants that do not depend on `L`**,
  for the entropy of `B` and for `I(B : J)` with every `J`; the exponent `s` is arbitrary.

In the second case the error is small because the heights near `c` grow with `n`. For heights that
do not grow with the region the argument gives nothing: arXiv:2203.16012 (`TEXT_main.tex`, line 103)
notes that the dependence of Fannes' inequality on the dimension spoils an area law obtained in this
way.

The statements are the library's own. The first part mentions no gauge theory.

## Main results

* `LGT.CompactQED.regionEntropy_extend` — more fluxes with amplitude zero do not change the entropy.
* `LGT.CompactQED.abs_regionEntropy_heightState_sub_le` — **the transfer of the entropy**.
* `LGT.CompactQED.abs_regionMutualInformation_heightState_sub_le` — the same for the mutual
  information of `B` with any other set of links; only the links of `B` enter the bound.
* `LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le`,
  `LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le_penalized` — one height for all links,
  on the states without static charges, or on all fluxes with a penalty for charges.
* `LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` — **heights that do not know the
  size of the lattice**.
-/

open LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks
open ManyBody Matrix Entropy
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The configurations with fluxes `|l_e| ≤ M_e`. -/
abbrev HeightConfig {ι : Type*} (M : ι → ℕ) : Type _ :=
  Config fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)

/-- A vector on the fluxes `|l_e| ≤ M_e` as one on the fluxes `|l_e| ≤ M'_e`. -/
def extend {M : E → ℕ} (M' : E → ℕ) (v : EuclideanSpace ℂ (HeightConfig M)) :
    EuclideanSpace ℂ (HeightConfig M') :=
  boxRestr (heightEmb M') (boxIncl (heightEmb M) v)

theorem boxIncl_extend {M M' : E → ℕ} (hM : ∀ e, M e ≤ M' e)
    (v : EuclideanSpace ℂ (HeightConfig M)) :
    boxIncl (heightEmb M') (extend M' v) = boxIncl (heightEmb M) v := by
  rw [extend, boxIncl_boxRestr]
  refine lp.ext <| funext fun l ↦ ?_
  by_cases hl : l ∈ Set.range (heightEmb M')
  · rw [cut_apply_of_mem hl]
  · rw [cut_apply_of_notMem hl, boxIncl_apply_of_notMem]
    exact fun h ↦ hl (mem_range_heightEmb.2 fun e ↦
      (mem_range_heightEmb.1 h e).trans (by exact_mod_cast hM e))

/-! ### The entropy with larger heights -/

section Include

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- The inclusion of the configurations with smaller heights. -/
def includeConfig {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i) (a : HeightConfig m) : HeightConfig m' :=
  fun i ↦ ⟨a i, Finset.Icc_subset_Icc (by simpa using hm i) (by simpa using hm i) (a i).property⟩

omit [Fintype ι] [DecidableEq ι] in
theorem includeConfig_injective {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i) :
    Function.Injective (includeConfig hm) := fun a a' h ↦ funext fun i ↦ by
  have h1 := congrArg Subtype.val (congrFun h i)
  exact Subtype.ext h1

/-- The matrix of the inclusion of configurations. -/
def includeMatrix {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i) :
    Matrix (HeightConfig m') (HeightConfig m) ℂ :=
  Matrix.of fun a b ↦ if a = includeConfig hm b then 1 else 0

theorem includeMatrix_conjTranspose_mul {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i) :
    (includeMatrix hm)ᴴ * includeMatrix hm = (1 : Matrix (HeightConfig m) (HeightConfig m) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, includeMatrix, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    (includeConfig_injective hm).eq_iff]

variable {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i) {k k' : κ → ℕ} (hk : ∀ i, k i ≤ k' i)
  (C : Matrix (HeightConfig m) (HeightConfig k) ℂ)

theorem include_mul_mul_apply_include (a : HeightConfig m) (b : HeightConfig k) :
    (includeMatrix hm * C * (includeMatrix hk)ᴴ) (includeConfig hm a) (includeConfig hk b) =
      C a b := by
  simp [Matrix.mul_apply, includeMatrix, (includeConfig_injective hm).eq_iff,
    (includeConfig_injective hk).eq_iff, apply_ite star]

theorem include_mul_mul_apply_of_left {a : HeightConfig m'} (ha : ∀ a', a ≠ includeConfig hm a')
    (b : HeightConfig k') : (includeMatrix hm * C * (includeMatrix hk)ᴴ) a b = 0 := by
  simp [Matrix.mul_apply, includeMatrix, ha]

theorem include_mul_mul_apply_of_right (a : HeightConfig m') {b : HeightConfig k'}
    (hb : ∀ b', b ≠ includeConfig hk b') :
    (includeMatrix hm * C * (includeMatrix hk)ᴴ) a b = 0 := by
  simp [Matrix.mul_apply, includeMatrix, hb]

end Include

theorem cutMatrix_extend {M M' : E → ℕ} (hM : ∀ e, M e ≤ M' e) (B : Finset E)
    (v : EuclideanSpace ℂ (HeightConfig M)) :
    ManyBody.cutMatrix B (WithLp.ofLp (extend M' v)) =
      includeMatrix (fun e : {e // e ∈ B} ↦ hM e) * ManyBody.cutMatrix B (WithLp.ofLp v) *
        (includeMatrix fun e : {e // e ∉ B} ↦ hM e)ᴴ := by
  ext a b
  -- the flux of the glued configuration
  have hval (e : E) : heightEmb M' ((cutEquiv _ B).symm (a, b)) e =
      if h : e ∈ B then (a ⟨e, h⟩ : ℤ) else b ⟨e, h⟩ := by
    change (((cutEquiv _ B).symm (a, b) e : (Finset.Icc (-(M' e : ℤ)) (M' e) : Finset ℤ)) : ℤ) = _
    by_cases he : e ∈ B <;> simp [he]
  have hout (h : ¬∀ e, |heightEmb M' ((cutEquiv _ B).symm (a, b)) e| ≤ (M e : ℤ)) :
      ManyBody.cutMatrix B (WithLp.ofLp (extend M' v)) a b = 0 :=
    boxIncl_apply_of_notMem _ v fun h' ↦ h (mem_range_heightEmb.1 h')
  by_cases ha : ∃ a', a = includeConfig (fun e : {e // e ∈ B} ↦ hM e) a'
  · by_cases hb : ∃ b', b = includeConfig (fun e : {e // e ∉ B} ↦ hM e) b'
    · obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      rw [include_mul_mul_apply_include]
      have h1 : heightEmb M' ((cutEquiv _ B).symm (includeConfig (fun e : {e // e ∈ B} ↦ hM e) a',
          includeConfig (fun e : {e // e ∉ B} ↦ hM e) b')) =
            heightEmb M ((cutEquiv _ B).symm (a', b')) := by
        funext e
        rw [hval]
        change _ = (((cutEquiv (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) B).symm
          (a', b') e : (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) : ℤ)
        by_cases he : e ∈ B <;> simp [he, includeConfig]
      exact (congrArg (fun x ↦ (boxIncl (heightEmb M) v : ℓ²(E → ℤ, ℂ)) x) h1).trans
        (boxIncl_apply_self _ v _)
    · rw [include_mul_mul_apply_of_right _ _ _ a fun b' h ↦ hb ⟨b', h⟩]
      refine hout fun h ↦ hb ⟨fun e ↦ ⟨b e, Finset.mem_Icc.2 (abs_le.1 ?_)⟩, rfl⟩
      have h2 := h e.val
      rwa [hval, dite_eq_right e.property] at h2
  · rw [include_mul_mul_apply_of_left _ _ _ (fun a' h ↦ ha ⟨a', h⟩) b]
    refine hout fun h ↦ ha ⟨fun e ↦ ⟨a e, Finset.mem_Icc.2 (abs_le.1 ?_)⟩, rfl⟩
    have h2 := h e.val
    rwa [hval, dite_eq_left e.property] at h2

/-- **More fluxes with amplitude zero do not change the entropy.** -/
theorem regionEntropy_extend {M M' : E → ℕ} (hM : ∀ e, M e ≤ M' e) (B : Finset E)
    (v : EuclideanSpace ℂ (HeightConfig M)) :
    regionEntropy (extend M' v) B = regionEntropy v B := by
  have h1 : regionState (extend M' v) B =
      singleKrausMap (includeMatrix fun e : {e // e ∈ B} ↦ hM e) (regionState v B) := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose, regionState_eq_cutMatrix_mul_conjTranspose,
      cutMatrix_extend hM, singleKrausMap_apply]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (includeMatrix fun e : {e // e ∉ B} ↦ hM e)ᴴ,
      includeMatrix_conjTranspose_mul, Matrix.one_mul]
  rw [regionEntropy, regionEntropy, ← vonNeumannEntropy_singleKraus_isometry
    (includeMatrix fun e : {e // e ∈ B} ↦ hM e) (includeMatrix_conjTranspose_mul _) _
    (regionState_isHermitian B v)]
  exact vonNeumannEntropy_congr h1 _ _

omit [Fintype E] in
/-- The logarithm of the dimension of the space of `B`. -/
theorem log_exp_mul_card_eq (M : E → ℕ) (B : Finset E) :
    Real.log (Real.exp 1 * Fintype.card (RegionConfig
      (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) B)) =
        1 + ∑ e ∈ B, Real.log (2 * M e + 1) := by
  have hcard : (Fintype.card (RegionConfig
      (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) B) : ℝ) =
        ∏ e ∈ B, (2 * (M e : ℝ) + 1) := by
    rw [Fintype.card_pi, ← Finset.prod_coe_sort B fun e ↦ (2 * (M e : ℝ) + 1)]
    push_cast
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have h3 : Fintype.card (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ) = 2 * M e + 1 := by
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    rw [h3]
    push_cast
    rfl
  have hpos : ∀ e, (0 : ℝ) < 2 * M e + 1 := fun e ↦ by positivity
  rw [hcard, Real.log_mul (Real.exp_ne_zero 1) (Finset.prod_pos fun e _ ↦ hpos e).ne',
    Real.log_exp, Real.log_prod fun e _ ↦ (hpos e).ne']

/-- A quantity that does not change with fluxes of amplitude zero, and with a continuity bound
`κ √d log (e dim B)` in the trace distance `d`, has such a bound between two choices of heights. -/
private theorem abs_sub_le_of_heights {F : ∀ M : E → ℕ, EuclideanSpace ℂ (HeightConfig M) → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) {B : Finset E}
    (hext : ∀ {M M' : E → ℕ}, (∀ e, M e ≤ M' e) → ∀ v, F M' (extend M' v) = F M v)
    (hF : ∀ {M : E → ℕ} {ψ φ : EuclideanSpace ℂ (HeightConfig M)}, ‖ψ‖ = 1 → ‖φ‖ = 1 →
      |F M ψ - F M φ| ≤ κ * √(Matrix.traceDistance
        (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)))
        (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))) *
          Real.log (Real.exp 1 * Fintype.card (RegionConfig
            (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) B)))
    {M M' : E → ℕ} (hM : ∀ e, M e ≤ M' e) {u : EuclideanSpace ℂ (HeightConfig M)}
    {w : EuclideanSpace ℂ (HeightConfig M')} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {d D : ℝ}
    (hd : ‖boxIncl (heightEmb M) u - boxIncl (heightEmb M') w‖ ≤ d)
    (hD : ∑ e ∈ B, Real.log (2 * M' e + 1) ≤ D) :
    |F M' w - F M u| ≤ κ * √d * (1 + D) := by
  have hu' : ‖extend M' u‖ = 1 := by
    rw [← (boxIncl (heightEmb M')).norm_map, boxIncl_extend hM, LinearIsometry.norm_map, hu]
  have h1 := hF hw hu'
  rw [hext hM, log_exp_mul_card_eq] at h1
  have h2 : ‖w - extend M' u‖ ≤ d := by
    rw [← (boxIncl (heightEmb M')).norm_map, map_sub, boxIncl_extend hM, norm_sub_rev]
    exact hd
  refine h1.trans ?_
  have h4 : 0 ≤ ∑ e ∈ B, Real.log (2 * (M' e : ℝ) + 1) := Finset.sum_nonneg fun e _ ↦
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (M' e) : (0 : ℝ) ≤ _)])
  gcongr
  exact (Matrix.traceDistance_vecMulVec_le_norm_sub hw hu').trans h2

/-! ### The transfer of the entropy -/

/-- **The normalized restriction of a vector to the fluxes `|l_e| ≤ M_e`.** -/
def heightState (Ω : ℓ²(E → ℤ, ℂ)) (M : E → ℕ) : EuclideanSpace ℂ (HeightConfig M) :=
  (‖cut (Set.range (heightEmb M)) Ω‖ : ℂ)⁻¹ • boxRestr (heightEmb M) Ω

theorem boxIncl_heightState (Ω : ℓ²(E → ℤ, ℂ)) (M : E → ℕ) :
    boxIncl (heightEmb M) (heightState Ω M) =
      (‖cut (Set.range (heightEmb M)) Ω‖ : ℂ)⁻¹ • cut (Set.range (heightEmb M)) Ω := by
  rw [heightState, map_smul, boxIncl_boxRestr]

theorem range_heightEmb_mono {ι : Type*} {M M' : ι → ℕ} (hM : ∀ e, M e ≤ M' e) :
    Set.range (heightEmb M) ⊆ Set.range (heightEmb M') := fun l hl ↦
  mem_range_heightEmb.2 fun e ↦ (mem_range_heightEmb.1 hl e).trans (by exact_mod_cast hM e)

omit [Fintype E] [DecidableEq E] in
private theorem half_le_norm_cut {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    (h : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖cut (Set.range (heightEmb M)) Ω‖ := by
  have h1 := norm_sub_norm_le Ω (cut (Set.range (heightEmb M)) Ω)
  rw [sub_cut_apply, hΩ] at h1
  linarith

theorem norm_heightState {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    (h : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) : ‖heightState Ω M‖ = 1 := by
  have h0 := half_le_norm_cut hΩ h
  rw [← (boxIncl (heightEmb M)).norm_map, boxIncl_heightState]
  exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 (by linarith))

theorem norm_sub_boxIncl_heightState_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    (h : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) :
    ‖Ω - boxIncl (heightEmb M) (heightState Ω M)‖ ≤
      2 * ‖cut (Set.range (heightEmb M))ᶜ Ω‖ := by
  have h0 := half_le_norm_cut hΩ h
  have h3 := norm_inv_norm_smul_sub_le_two_mul hΩ (Φ := cut (Set.range (heightEmb M)) Ω)
    (norm_pos_iff.1 (by linarith))
  rwa [← boxIncl_heightState, norm_sub_rev, norm_sub_rev (cut _ _), sub_cut_apply] at h3

/-- Two restrictions, one of them contained in the other, differ after normalization by at most four
times the weight between them. -/
theorem norm_boxIncl_heightState_sub_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M M' : E → ℕ}
    (hM : ∀ e, M e ≤ M' e) (h : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) :
    ‖boxIncl (heightEmb M) (heightState Ω M) - boxIncl (heightEmb M') (heightState Ω M')‖ ≤
      4 * ‖cut (Set.range (heightEmb M) : Set (E → ℤ))ᶜ (cut (Set.range (heightEmb M')) Ω)‖ := by
  have hsub := Set.compl_subset_compl.2 (range_heightEmb_mono hM)
  have h' : ‖cut (Set.range (heightEmb M'))ᶜ Ω‖ ≤ 1 / 2 := (norm_cut_le_of_subset hsub Ω).trans h
  have ha := half_le_norm_cut hΩ h
  have hb := half_le_norm_cut hΩ h'
  set b := cut (Set.range (heightEmb M')) Ω with hbdef
  have hab : cut (Set.range (heightEmb M)) b = cut (Set.range (heightEmb M)) Ω := by
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (heightEmb M)
    · rw [cut_apply_of_mem hl, cut_apply_of_mem hl, hbdef,
        cut_apply_of_mem (range_heightEmb_mono hM hl)]
    · rw [cut_apply_of_notMem hl, cut_apply_of_notMem hl]
  have hb0 : 0 < ‖b‖ := by linarith
  -- the unit vector of the larger window
  set ψ : ℓ²(E → ℤ, ℂ) := (‖b‖ : ℂ)⁻¹ • b with hψ
  have hψ1 : ‖ψ‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 hb0)
  set a : ℓ²(E → ℤ, ℂ) := (‖b‖ : ℂ)⁻¹ • cut (Set.range (heightEmb M)) Ω with haDef
  have hna : ‖a‖ = ‖b‖⁻¹ * ‖cut (Set.range (heightEmb M)) Ω‖ := by
    rw [haDef, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  have hna0 : 0 < ‖a‖ := by rw [hna]; exact mul_pos (inv_pos.2 hb0) (by linarith)
  have h3 := norm_inv_norm_smul_sub_le_two_mul hψ1 (Φ := a) (norm_pos_iff.1 hna0)
  have h4 : (‖a‖ : ℂ)⁻¹ • a = (‖cut (Set.range (heightEmb M)) Ω‖ : ℂ)⁻¹ •
      cut (Set.range (heightEmb M)) Ω := by
    have hbc : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    rw [hna, haDef, smul_smul]
    congr 1
    push_cast
    rw [mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ hbc, one_mul]
  have h5 : a - ψ = -((‖b‖ : ℂ)⁻¹ • cut (Set.range (heightEmb M))ᶜ b) := by
    rw [haDef, hψ, ← smul_sub, ← hab, ← sub_cut_apply, ← smul_neg, neg_sub]
  rw [boxIncl_heightState, boxIncl_heightState, ← h4]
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

/-- The weight of `Ω` outside a box is at most its distance from any vector on the box. -/
theorem norm_cut_compl_le_norm_sub (Ω : ℓ²(E → ℤ, ℂ)) {M : E → ℕ}
    (Φ : EuclideanSpace ℂ (HeightConfig M)) :
    ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ ‖Ω - boxIncl (heightEmb M) Φ‖ := by
  have h1 : cut (Set.range (heightEmb M))ᶜ Ω =
      cut (Set.range (heightEmb M))ᶜ (Ω - boxIncl (heightEmb M) Φ) := by
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (heightEmb M)
    · rw [cut_apply_of_notMem (by simpa using hl), cut_apply_of_notMem (by simpa using hl)]
    · rw [cut_apply_of_mem hl, cut_apply_of_mem hl]
      change _ = Ω l - boxIncl (heightEmb M) Φ l
      rw [boxIncl_apply_of_notMem _ _ hl, sub_zero]
  rw [h1]
  exact norm_cut_apply_le _ _

/-- **The transfer for a quantity with a continuity bound**: the summation over the heights. -/
private theorem abs_heightState_sub_le
    {F : ∀ M : E → ℕ, EuclideanSpace ℂ (HeightConfig M) → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {B : Finset E}
    (hF : ∀ {M M' : E → ℕ}, (∀ e, M e ≤ M' e) → ∀ {u : EuclideanSpace ℂ (HeightConfig M)}
      {w : EuclideanSpace ℂ (HeightConfig M')}, ‖u‖ = 1 → ‖w‖ = 1 → ∀ {d D : ℝ},
        ‖boxIncl (heightEmb M) u - boxIncl (heightEmb M') w‖ ≤ d →
          ∑ e ∈ B, Real.log (2 * M' e + 1) ≤ D → |F M' w - F M u| ≤ κ * √d * (1 + D))
    {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    {Φ : EuclideanSpace ℂ (HeightConfig M)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (heightEmb M) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2)
    (htail : ∀ j : ℕ, ‖cut {l : E → ℤ | ∃ e ∈ B, ((M e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {M' : E → ℕ} (hM' : ∀ e, M e ≤ M' e) :
    |F M' (heightState Ω M') - F M Φ| ≤
      125 * κ * √δ * (1 + ∑ e ∈ B, Real.log (2 * M e + 3)) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  -- the weight outside the first box is at most `δ`
  have hcut : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ δ :=
    (norm_cut_compl_le_norm_sub Ω Φ).trans hd
  -- the heights: outside `B` those of `M'`, in `B` at most `M + j`
  set N : ℕ → E → ℕ := fun j e ↦ if e ∈ B then min (M e + j) (M' e) else M' e with hN
  have hMN : ∀ j e, M e ≤ N j e := fun j e ↦ by
    simp only [hN]
    split_ifs
    · exact le_min (Nat.le_add_right _ _) (hM' e)
    · exact hM' e
  have hNN : ∀ j e, N j e ≤ N (j + 1) e := fun j e ↦ by
    simp only [hN]
    split_ifs
    · exact min_le_min_right _ (by omega)
    · exact le_rfl
  have hNB : ∀ j, ∀ e ∈ B, N j e ≤ M e + j := fun j e he ↦ by
    simp only [hN, he, ite_true]
    exact min_le_left _ _
  have hNhalf : ∀ j, ‖cut (Set.range (heightEmb (N j)))ᶜ Ω‖ ≤ 1 / 2 := fun j ↦
    (norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_heightEmb_mono (hMN j))) Ω).trans hhalf
  have hNδ : ∀ j, ‖cut (Set.range (heightEmb (N j)))ᶜ Ω‖ ≤ δ := fun j ↦
    (norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_heightEmb_mono (hMN j))) Ω).trans hcut
  have hunit : ∀ j, ‖heightState Ω (N j)‖ = 1 := fun j ↦ norm_heightState hΩ (hNhalf j)
  set D : ℝ := ∑ e ∈ B, Real.log (2 * M e + 3) with hDdef
  set b : ℝ := (B.card : ℝ) with hb
  have hb0 : 0 ≤ b := by positivity
  have hbD : b ≤ D := by
    rw [hb, hDdef, ← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9, (Nat.cast_nonneg (M e) : (0 : ℝ) ≤ _)]
  set A : ℝ := 1 + D with hA
  have hD0 : 0 ≤ D := hb0.trans hbD
  have hA0 : 0 < A := by positivity
  have hbA : b ≤ A := by linarith
  set s : ℝ := √δ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h2 : √2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
  have h3' : √3 ≤ 7 / 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  -- the logarithms of the dimensions of `B`
  have hlog : ∀ i : ℕ, ∑ e ∈ B, Real.log (2 * N (i + 1) e + 1) ≤ D + b * i := fun i ↦ by
    have h4 : D + b * i = ∑ e ∈ B, (Real.log (2 * M e + 3) + i) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h4]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity)]
    have h5 : (N (i + 1) e : ℝ) ≤ M e + (i + 1) := by exact_mod_cast hNB (i + 1) e he
    have h6 := Real.add_one_le_exp (i : ℝ)
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i), (Nat.cast_nonneg (M e) : (0 : ℝ) ≤ _)]
  have hlog0 : ∑ e ∈ B, Real.log (2 * N 0 e + 1) ≤ D := by
    refine Finset.sum_le_sum fun e he ↦ Real.log_le_log (by positivity) ?_
    have h5 : (N 0 e : ℝ) ≤ M e := by exact_mod_cast hNB 0 e he
    linarith
  -- one step
  have hstep : ∀ i : ℕ, |F (N (i + 1)) (heightState Ω (N (i + 1))) -
      F (N i) (heightState Ω (N i))| ≤ 3 / 2 * κ * s * ((8 / 9) ^ i * (A + b * i)) := fun i ↦ by
    have hsub : cut (Set.range (heightEmb (N i)))ᶜ (cut (Set.range (heightEmb (N (i + 1)))) Ω) =
        cut (Set.range (heightEmb (N i)))ᶜ (cut (Set.range (heightEmb (N (i + 1))))
          (cut {l : E → ℤ | ∃ e ∈ B, ((M e + i : ℕ) : ℤ) < |l e|} Ω)) := by
      refine lp.ext <| funext fun l ↦ ?_
      by_cases h4 : l ∈ Set.range (heightEmb (N i))
      · rw [cut_apply_of_notMem (by simpa using h4), cut_apply_of_notMem (by simpa using h4)]
      have h4' : l ∈ (Set.range (heightEmb (N i)))ᶜ := h4
      rw [cut_apply_of_mem h4', cut_apply_of_mem h4']
      by_cases h5 : l ∈ Set.range (heightEmb (N (i + 1)))
      · rw [cut_apply_of_mem h5, cut_apply_of_mem h5, cut_apply_of_mem]
        rw [mem_range_heightEmb] at h4 h5
        push Not at h4
        obtain ⟨e, he⟩ := h4
        have h6 := h5 e
        have heB : e ∈ B := by
          by_contra hne
          simp only [hN, hne, ite_false] at he h6
          exact absurd h6 (not_le.2 he)
        refine ⟨e, heB, ?_⟩
        simp only [hN, heB, ite_true] at he h6
        omega
      · rw [cut_apply_of_notMem h5, cut_apply_of_notMem h5]
    have hdist : ‖boxIncl (heightEmb (N i)) (heightState Ω (N i)) -
        boxIncl (heightEmb (N (i + 1))) (heightState Ω (N (i + 1)))‖ ≤
          2 * δ * Real.exp (-(i / 4 : ℝ)) := by
      refine (norm_boxIncl_heightState_sub_le hΩ (hNN i) (hNhalf i)).trans ?_
      rw [hsub]
      set v := cut {l : E → ℤ | ∃ e ∈ B, ((M e + i : ℕ) : ℤ) < |l e|} Ω
      have h3 := norm_cut_apply_le (Set.range (heightEmb (N i)))ᶜ
        (cut (Set.range (heightEmb (N (i + 1)))) v)
      have h4 := (norm_cut_apply_le (Set.range (heightEmb (N (i + 1)))) v).trans (htail i)
      linarith
    refine (hF (hNN i) (hunit i) (hunit (i + 1)) hdist (hlog i)).trans ?_
    have h5 : √(2 * δ * Real.exp (-(i / 4 : ℝ))) ≤ √2 * s * (8 / 9) ^ i := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_half, show -(i / 4 : ℝ) / 2 = -(i / 8 : ℝ) by ring]
      exact exp_neg_div_eight_le i
    calc κ * √(2 * δ * Real.exp (-(i / 4 : ℝ))) * (1 + (D + b * i))
        ≤ κ * (√2 * s * (8 / 9) ^ i) * (1 + (D + b * i)) := by gcongr
      _ = √2 * (κ * s * ((8 / 9) ^ i * (A + b * i))) := by rw [hA]; ring
      _ ≤ 3 / 2 * (κ * s * ((8 / 9) ^ i * (A + b * i))) := by gcongr
      _ = _ := by ring
  -- the first step
  have h0 : |F (N 0) (heightState Ω (N 0)) - F M Φ| ≤ 7 / 4 * κ * s * A := by
    have hdist : ‖boxIncl (heightEmb M) Φ -
        boxIncl (heightEmb (N 0)) (heightState Ω (N 0))‖ ≤ 3 * δ := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (boxIncl (heightEmb M) Φ) Ω
        (boxIncl (heightEmb (N 0)) (heightState Ω (N 0)))
      rw [norm_sub_rev _ Ω] at h3
      have h5 := norm_sub_boxIncl_heightState_le hΩ (hNhalf 0)
      linarith [hNδ 0]
    refine (hF (hMN 0) hΦ (hunit 0) hdist hlog0).trans ?_
    calc κ * √(3 * δ) * (1 + D) = √3 * (κ * s * A) := by
          rw [Real.sqrt_mul (by norm_num), hA]; ring
      _ ≤ 7 / 4 * (κ * s * A) := by gcongr
      _ = _ := by ring
  -- the sum of the steps
  have hsum : ∀ j : ℕ, |F (N j) (heightState Ω (N j)) - F M Φ| ≤
      κ * s * (7 / 4 * A +
        3 / 2 * (9 * A + 72 * b - (8 / 9) ^ j * (9 * (A + b * j) + 72 * b))) := fun j ↦ by
    induction j with
    | zero =>
      refine h0.trans_eq ?_
      push_cast
      ring
    | succ i ih =>
      refine (abs_sub_le _ (F (N i) (heightState Ω (N i))) _).trans
        ((add_le_add (hstep i) ih).trans_eq ?_)
      push_cast
      ring
  -- after finitely many steps the heights are those of `M'`
  have hlast : N (∑ e, M' e) = M' := by
    funext e
    simp only [hN]
    split_ifs
    · refine min_eq_right ?_
      have := Finset.single_le_sum (f := M') (fun e _ ↦ Nat.zero_le _) (Finset.mem_univ e)
      omega
    · rfl
  have h7 := hsum (∑ e, M' e)
  rw [hlast] at h7
  refine h7.trans ?_
  have h8 : 0 ≤ (8 / 9 : ℝ) ^ (∑ e, M' e) * (9 * (A + b * (∑ e, M' e : ℕ)) + 72 * b) := by
    positivity
  calc _ ≤ κ * s * (125 * A) := by gcongr; linarith
    _ = _ := by ring

/-- **The transfer of the entropy.** Let `Ω` be a unit vector of `ℓ²` of the integer fluxes, `Φ` a
unit vector on the fluxes `|l_e| ≤ M_e` with `‖Ω - Φ‖ ≤ δ`, and `B` a set of links. Let the weight
of `Ω` outside `|l_e| ≤ M_e` be at most `1/4`, and its weight on the configurations with
`|l_e| > M_e + j` for some `e ∈ B` at most `((δ / 2) exp (-j / 4))²`, for every `j`. For all heights
`M' ≥ M` the entropy on `B` of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from that
of `Φ` by at most `500 √δ (1 + ∑_{e ∈ B} log (2 M_e + 3))`. Neither the heights `M'` nor the links
outside `B` enter the bound. -/
theorem abs_regionEntropy_heightState_sub_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    {Φ : EuclideanSpace ℂ (HeightConfig M)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (heightEmb M) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) (B : Finset E)
    (htail : ∀ j : ℕ, ‖cut {l : E → ℤ | ∃ e ∈ B, ((M e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {M' : E → ℕ} (hM' : ∀ e, M e ≤ M' e) :
    |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤
      500 * √δ * (1 + ∑ e ∈ B, Real.log (2 * M e + 3)) := by
  refine (abs_heightState_sub_le (F := fun _ ψ ↦ regionEntropy ψ B) (κ := 4) (by norm_num)
    (abs_sub_le_of_heights (F := fun _ ψ ↦ regionEntropy ψ B) (by norm_num)
      (fun hM v ↦ regionEntropy_extend hM B v) fun hψ hφ ↦
        abs_regionEntropy_sub_le_sqrt_traceDistance _ _ _ hψ hφ B)
    hΩ hΦ hd hhalf htail hM').trans_eq ?_
  norm_num

/-- **The transfer of the mutual information.** In the situation of
`LGT.CompactQED.abs_regionEntropy_heightState_sub_le`, let `J` be a set of links disjoint from `B`.
The mutual information `I(B : J)` of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs
from that of `Φ` by at most `1000 √δ (1 + ∑_{e ∈ B} log (2 M_e + 3))`, for all heights `M' ≥ M`. The
number of links in `J`, their heights and the tails of `Ω` on them do not enter the bound. -/
theorem abs_regionMutualInformation_heightState_sub_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1)
    {M : E → ℕ} {Φ : EuclideanSpace ℂ (HeightConfig M)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (heightEmb M) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) {B J : Finset E} (hBJ : Disjoint B J)
    (htail : ∀ j : ℕ, ‖cut {l : E → ℤ | ∃ e ∈ B, ((M e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {M' : E → ℕ} (hM' : ∀ e, M e ≤ M' e) :
    |regionMutualInformation (heightState Ω M') B J - regionMutualInformation Φ B J| ≤
      1000 * √δ * (1 + ∑ e ∈ B, Real.log (2 * M e + 3)) := by
  refine (abs_heightState_sub_le (F := fun _ ψ ↦ regionMutualInformation ψ B J) (κ := 8)
    (by norm_num) (abs_sub_le_of_heights (F := fun _ ψ ↦ regionMutualInformation ψ B J)
      (by norm_num) (fun hM v ↦ by
        simp only [regionMutualInformation, regionEntropy_extend hM]) fun hψ hφ ↦
        abs_regionMutualInformation_sub_le_of_traceDistance _ hψ hφ hBJ)
    hΩ hΦ hd hhalf htail hM').trans_eq ?_
  norm_num

/-! ### Compact QED -/

section CompactQED

variable {V : Type*} [Fintype V] [DecidableEq V] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- **The entropy of an eigenvector of compact QED from an approximation with a cutoff.** Let `Ω` be
a normalized eigenvector whose energy is the least one on all fluxes. Let `Y` and
`M ≥ 4 Y / log Y` be as in `LGT.CompactQED.norm_cut_compl_le_of_le`, with
`√(8|E|) exp (-Y) ≤ δ / 2`, `δ ≤ 1`. If `Φ` is a unit vector on the fluxes `|l_e| ≤ M` with
`‖Ω - Φ‖ ≤ δ`, the entropy of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from that
of `Φ` by at most `500 √δ (1 + |B| log (2 M + 3))`, for all heights `M'_e ≥ M` and every set `B` of
links. -/
theorem abs_regionEntropy_heightState_sub_le_of_eigen (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ : ℝ}
    (hnorm : ‖Ω‖ = 1) (heigen : ∀ l, (hopData Λ plaq g).act Ω l = E₀ * Ω l)
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn0 : 0 < n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hδY : √(8 * Fintype.card E) * Real.exp (-Y) ≤ δ / 2) {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M)
    {Φ : EuclideanSpace ℂ (HeightConfig fun _ : E ↦ M)} (hΦ : ‖Φ‖ = 1)
    (hd : ‖Ω - boxIncl (heightEmb fun _ : E ↦ M) Φ‖ ≤ δ) (B : Finset E) {M' : E → ℕ}
    (hMM' : ∀ e, M ≤ M' e) :
    |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤
      500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hl1 : 1 ≤ Real.log Y := by rwa [Real.le_log_iff_exp_le hY0]
  -- the tails: a larger cutoff belongs to a larger `Y`
  have htail : ∀ j : ℕ, ‖cut (Set.range (heightEmb fun _ : E ↦ M + j))ᶜ Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ)) := fun j ↦ by
    have hYj : Y ≤ Y + j / 4 := le_add_of_nonneg_right (by positivity)
    have hMj : 4 * (Y + j / 4) / Real.log (Y + j / 4) ≤ (M + j : ℕ) := by
      have h1 : Real.log Y ≤ Real.log (Y + j / 4) := Real.log_le_log hY0 hYj
      have h2 : 4 * Y / Real.log (Y + j / 4) ≤ 4 * Y / Real.log Y := by gcongr
      have h3 : (j : ℝ) / Real.log (Y + j / 4) ≤ j :=
        div_le_self (by positivity) (hl1.trans h1)
      rw [show 4 * (Y + j / 4) = 4 * Y + j by ring, add_div]
      push_cast
      linarith
    refine (norm_cut_compl_le_of_le hg hnorm heigen hE hflow hn0 hn (hY.trans hYj)
      (hYg.trans hYj) hMj fun l _ hl ↦ mem_range_heightEmb.2 hl).trans ?_
    rw [neg_add, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδY (Real.exp_pos _).le
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have h0 := htail 0
  rw [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h0
  have hsub (j : ℕ) : {l : E → ℤ | ∃ e ∈ B, ((M + j : ℕ) : ℤ) < |l e|} ⊆
      (Set.range (heightEmb fun _ : E ↦ M + j))ᶜ := by
    rintro l ⟨e, -, he⟩ hl
    exact absurd (mem_range_heightEmb.1 hl e) (not_le.2 he)
  refine (abs_regionEntropy_heightState_sub_le hnorm hΦ hd (h0.trans (by linarith)) B
    (fun j ↦ (norm_cut_le_of_subset (hsub j) Ω).trans (htail j)) hMM').trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem sqrt_mul_exp_neg_le {Δ δ Y : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) *
      (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y) :
    √(8 * Fintype.card E) * Real.exp (-Y) ≤ δ / 2 := by
  have h1 := (Real.le_exp_log _).trans (Real.exp_le_exp.2 hYδ)
  rw [div_le_iff₀ hδ] at h1
  have h2 : 2 * √(8 * Fintype.card E) ≤
      2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) (Real.exp_pos (-Y)).le
  have h4 : Real.exp Y * δ * Real.exp (-Y) = δ := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- **The entropy of a gapped ground state of compact QED from the truncated theory.** Let `Ω` be a
normalized ground state of the untruncated Hamiltonian among the states without static charges, with
a gap `Δ > 0` among these states, at any coupling `g ≠ 0`, on a finite lattice with at most `n`
plaquettes at a link, each passing it at most once. Let `0 < δ ≤ 1`, let `Y` be at least `e`,
`64 n² / g⁸` and `log (2 √(8|E|) (1 + 2|P| / (g² Δ)) / δ)`, and `M ≥ 4 Y / log Y`. The ground state
`Φ` of the Hamiltonian cut to `|l_e| ≤ M`, on the states without static charges, is unique and has a
gap of at least `Δ / 2`. For every set `B` of links and all heights `M'_e ≥ M` the entropy of the
normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from the entropy of `Φ` by at most
`500 √δ (1 + |B| log (2 M + 3))`. -/
theorem exists_abs_regionEntropy_heightState_sub_le (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ}
    (hΔ : 0 < Δ) (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ _), ‖Φ‖ = 1 ∧
      IsGapped (neutralMatrix Λ plaq g M) E₁ (Δ / 2) ∧
      groundSpace (neutralMatrix Λ plaq g M) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (neutralEmb Λ M) Φ‖ ≤ δ ∧
      ∀ (B : Finset E) (M' : E → ℕ), (∀ e, M ≤ M' e) →
        |regionEntropy (heightState Ω M') B -
            regionEntropy (boxRestr (heightEmb fun _ : E ↦ M) (boxIncl (neutralEmb Λ M) Φ)) B| ≤
          500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hd⟩ :=
    exists_isGapped_neutralMatrix hg hΔ h hflow hn0 hn hδ hδ1 hY hYg hYδ hM
  refine ⟨E₁, Φ, hΦ, hgap, hspan, hd, fun B M' hMM' ↦ ?_⟩
  -- the truncated ground state on the window
  have hincl : boxIncl (heightEmb fun _ : E ↦ M)
      (boxRestr (heightEmb fun _ : E ↦ M) (boxIncl (neutralEmb Λ M) Φ)) =
        boxIncl (neutralEmb Λ M) Φ := by
    rw [boxIncl_boxRestr]
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (heightEmb fun _ : E ↦ M)
    · rw [cut_apply_of_mem hl]
    · rw [cut_apply_of_notMem hl, boxIncl_apply_of_notMem]
      exact fun h' ↦ hl (mem_range_heightEmb.2 (mem_range_neutralEmb.1 h').2)
  refine abs_regionEntropy_heightState_sub_le_of_eigen hg h.norm_eq_one h.eigen
    (isLowerBound_of_isGappedGroundStateOn hg hΔ h) hflow hn0 hn hδ1 hY hYg
    (sqrt_mul_exp_neg_le hΔ hδ hYδ) hM ?_ (by rwa [hincl]) B hMM'
  rw [← (boxIncl (heightEmb fun _ : E ↦ M)).norm_map, hincl, LinearIsometry.norm_map, hΦ]

/-- **The same with a penalty for static charges, on all fluxes `|l_e| ≤ M`**, that is on the tensor
product of the spaces of the links. The assumptions on `Ω`, `δ`, `Y` and `M` are those of
`LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le`, and the penalty
`λ ∑_v (1 - cos (2π ρ_v / K))` is as in `LGT.CompactQED.isGappedGroundState_penalized`. So a bound
`S(Φ) ≤ c` of the entropy of the truncated ground state on a set `B` of links gives
`S ≤ c + 500 √δ (1 + |B| log (2 M + 3))` for the restriction of `Ω` to any larger
heights. -/
theorem exists_abs_regionEntropy_heightState_sub_le_penalized (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)}
    {E₀ Δ lam : ℝ} (hΔ : 0 < Δ)
    (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ) (hlam : 0 ≤ lam)
    {D K : ℕ} (hD0 : 0 < D) (hK0 : 0 < K)
    (hD : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v).card +
      (Finset.univ.filter fun e ↦ Λ.dst e = v).card ≤ D)
    (hK : D * Δ ≤ g ^ 2 / 2 * (2 * K - D)) (hlamK : Δ ≤ lam * (1 - Real.cos (2 * Real.pi / K)))
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (HeightConfig fun _ : E ↦ M)), ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix (heightEmb fun _ : E ↦ M) (penalized Λ plaq g lam K).diag
        (hoppingPart (penalized Λ plaq g lam K))) E₁ (Δ / 2) ∧
      groundSpace (boxMatrix (heightEmb fun _ : E ↦ M) (penalized Λ plaq g lam K).diag
        (hoppingPart (penalized Λ plaq g lam K))) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (heightEmb fun _ : E ↦ M) Φ‖ ≤ δ ∧
      ∀ (B : Finset E) (M' : E → ℕ), (∀ e, M ≤ M' e) →
        |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤
          500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ h
  have hpen := isGappedGroundState_penalized hg hΔ h hlam hD0 hK0 hD hK hlamK
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hd⟩ := exists_isGapped_boxMatrix_of_le hg hΔ
    (𝓗 := penalized Λ plaq g lam K) rfl hpen h.eigen hE hflow hn0 hn hδ hδ1 hY hYg hYδ hM
    (heightEmb fun _ : E ↦ M) fun l _ hl ↦ mem_range_heightEmb.2 hl
  exact ⟨E₁, Φ, hΦ, hgap, hspan, hd, fun B M' hMM' ↦
    abs_regionEntropy_heightState_sub_le_of_eigen hg h.norm_eq_one h.eigen hE hflow hn0 hn hδ1 hY
      hYg (sqrt_mul_exp_neg_le hΔ hδ hYδ) hM hΦ hd B hMM'⟩

end CompactQED

/-! ### Heights that do not know the size of the lattice -/

/-- At most `18 n²` links lie at distance at most `n` from a point. -/
theorem card_le_of_dist_le {L n : ℕ} (hn : 1 ≤ n) (c : ℤ × ℤ) {B : Finset (Link L)}
    (hB : ∀ e ∈ B, |((e.1.1 : ℕ) : ℤ) - c.1| ≤ n ∧ |((e.1.2 : ℕ) : ℤ) - c.2| ≤ n) :
    B.card ≤ 18 * n ^ 2 := by
  have h1 : B.card ≤ ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) ×ˢ
      (Finset.univ : Finset (Fin 2))).card := by
    refine Finset.card_le_card_of_injOn
      (fun e ↦ ((((e.1.1 : ℕ) : ℤ) - c.1, ((e.1.2 : ℕ) : ℤ) - c.2), e.2)) (fun e he ↦ ?_)
      fun e _ e' _ h ↦ ?_
    · have h2 := hB e he
      simp only [abs_le] at h2
      simp
      omega
    · simp only [Prod.mk.injEq, sub_left_inj, Nat.cast_inj, Fin.val_inj] at h
      exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2
  refine h1.trans ?_
  rw [Finset.card_product, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  have h2 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h2]
  nlinarith

/-- **The entropy near a point, with constants that do not depend on the size of the lattice.** For
every coupling `g ≠ 0` and every `Δ > 0` there is a penalty `λ ≥ 0`, `k` for static charges, and for
every power `s` a number `n₀`, with the following property. Let `Ω` be a normalized ground state
of the untruncated Hamiltonian of compact QED on the `L × L` square lattice, for any `L`, among the
states without static charges, with a gap `Δ` among these states. Let `c` be a point, `n ≥ n₀` and
`M_e = ⌈log (n + d(e, c))⌉`. The Hamiltonian with the penalty and with the fluxes cut off at `M_e`
has a unique ground state `Φ`, with a gap of at least `Δ / 2`, and `‖Ω - Φ‖ ≤ n^{-s}`. For every
set `B` of links at distance at most `n` from `c`, and for all heights `M' ≥ M`, the entropy on `B`
of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from the entropy on `B` of `Φ` by at
most `n^{-s}`.

The same holds for the mutual information `I(B : J)`, `J` any set of links disjoint from `B`, of any
size and at any distance. The heights `M'` are arbitrary, for example all equal to a large
number. -/
theorem exists_abs_regionEntropy_logHeight_sub_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (k : ℕ), 0 ≤ lam ∧ ∀ s : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c : ℤ × ℤ, ∃ (E : ℝ) (Φ : EuclideanSpace ℂ (HeightConfig (logHeight (L := L) n c))),
          ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix (heightEmb (logHeight n c))
            (penalized (squareLinks L) (plaquettes L) g lam k).diag
            (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E (Δ / 2) ∧
          groundSpace (boxMatrix (heightEmb (logHeight n c))
            (penalized (squareLinks L) (plaquettes L) g lam k).diag
            (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E =
              Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl (heightEmb (logHeight n c)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
          ∀ B : Finset (Link L),
            (∀ e ∈ B, |((e.1.1 : ℕ) : ℤ) - c.1| ≤ n ∧ |((e.1.2 : ℕ) : ℤ) - c.2| ≤ n) →
            ∀ M' : Link L → ℕ, (∀ e, logHeight n c e ≤ M' e) →
              |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ ∧
              ∀ J : Finset (Link L), Disjoint B J →
                |regionMutualInformation (heightState Ω M') B J - regionMutualInformation Φ B J| ≤
                  ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨lam, k, hlam, H⟩ := exists_isGapped_boxMatrix_logHeight hg hΔ
  refine ⟨lam, k, hlam, fun s ↦ ?_⟩
  -- the distance `n^{-2 (s + 4)}`
  set σ : ℕ := 2 * (s + 4) with hσ
  obtain ⟨n₁, H⟩ := H σ
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_flux_le hg ((σ + 3 : ℕ) : ℝ) two_pos
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (Real.exp M₀)
  refine ⟨max (max n₁ n₂) 127000, fun n hn L Ω E₀ hsec c ↦ ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 127000 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨E, Φ, hΦ, hgap, hspan, hd⟩ := H n hn1 L Ω E₀ hsec c
  have hN : (127000 : ℝ) ≤ n := by exact_mod_cast hn3
  have hN1 : (1 : ℝ) ≤ n := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  have hexp : Real.exp M₀ ≤ n := hn₂.trans (by exact_mod_cast hn2)
  refine ⟨E, Φ, hΦ, hgap, hspan, hd.trans ?_, fun B hB M' hM' ↦ ?_⟩
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by omega))
  set δ : ℝ := ((n : ℝ) ^ σ)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [hδ, one_div]
    refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) ≤ n ^ 1 := by rw [pow_one]; linarith
      _ ≤ n ^ σ := pow_le_pow_right₀ hN1 (by omega)
  -- the heights
  have hlogn (e : Link L) : Real.log n ≤ logHeight n c e := by
    refine le_trans (Real.log_le_log hN0 (le_add_of_nonneg_right ?_)) (Nat.le_ceil _)
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hMge (e : Link L) : M₀ ≤ logHeight n c e := by
    have h1 : (M₀ : ℝ) ≤ Real.log n := by rwa [Real.le_log_iff_exp_le hN0]
    exact (Nat.cast_le (α := ℝ)).1 (h1.trans (hlogn e))
  have hcard : (B.card : ℝ) ≤ 18 * n ^ 2 := by exact_mod_cast card_le_of_dist_le (by omega) c hB
  -- the tails of the links of `B`
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ hsec
  have hlink (e : Link L) (j : ℕ) :
      ‖cut {l : Link L → ℤ | ((logHeight n c e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
        3 * (((n : ℝ) ^ (σ + 3))⁻¹ * Real.exp (-(j / 4 : ℝ))) := by
    have h1 := hM₀ hE hsec.eigen e (fun p ↦ abs_flow_plaquette_le p e)
      ((Finset.card_le_card (Finset.monotone_filter_right _ fun p _ hp ↦
        by_contra fun hne ↦ hp ((plaquette p).flow_eq_zero_of_notMem_links hne))).trans
          (card_filter_mem_links_plaquette_le e)) (logHeight n c e + j)
      ((hMge e).trans (Nat.le_add_right _ _))
    rw [hsec.norm_eq_one, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h2 : Real.exp (-(((σ + 3 : ℕ) : ℝ) * Real.log n)) = ((n : ℝ) ^ (σ + 3))⁻¹ := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hN0]
    rw [← h2, ← Real.exp_add, Real.exp_le_exp]
    have h3 : (1 : ℝ) ≤ ((σ + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ σ + 3)
    have h4 := mul_le_mul_of_nonneg_left (hlogn e) (zero_le_one.trans h3)
    have h5 : (j : ℝ) / 4 ≤ ((σ + 3 : ℕ) : ℝ) * j := by
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast at h4 h5 ⊢
    linarith
  have htail (j : ℕ) : ‖cut {l : Link L → ℤ | ∃ e ∈ B, ((logHeight n c e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ)) := by
    refine (norm_cut_le_sum B (S := fun e ↦
      {l : Link L → ℤ | ((logHeight n c e + j : ℕ) : ℤ) < |l e|}) (fun l hl ↦ hl) Ω).trans ?_
    refine (Finset.sum_le_card_nsmul B _ _ fun e _ ↦ hlink e j).trans ?_
    rw [nsmul_eq_mul]
    have h1 : (B.card : ℝ) * (3 * ((n : ℝ) ^ (σ + 3))⁻¹) ≤ δ / 2 := by
      calc _ ≤ 18 * (n : ℝ) ^ 2 * (3 * ((n : ℝ) ^ (σ + 3))⁻¹) := by gcongr
        _ = 54 / n * δ := by
          rw [hδ, pow_add]
          field_simp
          ring
        _ ≤ 1 / 2 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ0.le
          rw [div_le_iff₀ hN0]
          linarith
        _ = _ := by ring
    calc _ = B.card * (3 * ((n : ℝ) ^ (σ + 3))⁻¹) * Real.exp (-(j / 4 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  -- the logarithm of the dimension of `B`
  have hdim : 1 + ∑ e ∈ B, Real.log (2 * logHeight n c e + 3) ≤ 127 * (n : ℝ) ^ 3 := by
    have h1 : ∀ e ∈ B, Real.log (2 * logHeight n c e + 3) ≤ 7 * n := fun e he ↦ by
      have h2 := hB e he
      have h3 : max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2| ≤ n :=
        max_le (by exact_mod_cast h2.1) (by exact_mod_cast h2.2)
      have h4 : (0 : ℝ) < n + max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2| := by
        have := (abs_nonneg (((e.1.1 : ℕ) : ℝ) - c.1)).trans
          (le_max_left _ |((e.1.2 : ℕ) : ℝ) - c.2|)
        linarith
      have h5 : (logHeight n c e : ℝ) ≤ 2 * n := by
        have h6 := Nat.ceil_lt_add_one ((Real.log_nonneg hN1).trans
          (Real.log_le_log hN0 (le_add_of_nonneg_right ((abs_nonneg _).trans (le_max_left
            |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2|)))))
        have h7 := Real.log_le_sub_one_of_pos h4
        have h8 : (logHeight n c e : ℝ) <
          Real.log (n + max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2|) + 1 := h6
        linarith
      have h9 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 2 * logHeight n c e + 3 by positivity)
      linarith
    have h2 := Finset.sum_le_card_nsmul B _ _ h1
    rw [nsmul_eq_mul] at h2
    have h3 : (B.card : ℝ) * (7 * n) ≤ 18 * n ^ 2 * (7 * n) := by gcongr
    have h4 : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ hN1
    calc _ ≤ (n : ℝ) ^ 3 + 18 * n ^ 2 * (7 * n) := by linarith
      _ = _ := by ring
  have hsqrt : √δ = ((n : ℝ) ^ (s + 4))⁻¹ := by
    rw [hδ, Real.sqrt_inv, hσ, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  have hhalf := ((norm_cut_compl_le_norm_sub Ω Φ).trans hd).trans hδhalf
  have hfin {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 1000) :
      C * √δ * (1 + ∑ e ∈ B, Real.log (2 * logHeight n c e + 3)) ≤ ((n : ℝ) ^ s)⁻¹ := by
    rw [hsqrt]
    have h0 : 0 ≤ 1 + ∑ e ∈ B, Real.log (2 * (logHeight n c e : ℝ) + 3) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun e _ ↦
        Real.log_nonneg (by linarith [(Nat.cast_nonneg (logHeight n c e) : (0 : ℝ) ≤ _)]))
    calc _ ≤ 1000 * ((n : ℝ) ^ (s + 4))⁻¹ * (127 * (n : ℝ) ^ 3) := by gcongr
      _ = 127000 / n * ((n : ℝ) ^ s)⁻¹ := by
        rw [pow_add]
        field_simp
        ring
      _ ≤ 1 * ((n : ℝ) ^ s)⁻¹ := by
        gcongr
        rw [div_le_one hN0]
        exact hN
      _ = _ := one_mul _
  exact ⟨(abs_regionEntropy_heightState_sub_le hsec.norm_eq_one hΦ hd hhalf B htail hM').trans
      (hfin (by norm_num) (by norm_num)),
    fun J hBJ ↦ (abs_regionMutualInformation_heightState_sub_le hsec.norm_eq_one hΦ hd hhalf hBJ
      htail hM').trans (hfin (by norm_num) le_rfl)⟩

end CompactQED

end LGT

end
