/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDCutoff
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Entropy.Conditional.ControlledContinuity
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.ManyBody.Sites.CutMatrix

/-!
# The entropy of a state of integer fluxes from its approximation with a cutoff

Let `Ω` be a unit vector of `ℓ²` of the integer fluxes of finitely many links, and let `Φ` be a unit
vector supported on the fluxes `|l_e| ≤ M` with `‖Ω - Φ‖ ≤ δ ≤ 1`. Closeness in norm alone does not
bound the entropy of `Ω` by that of `Φ`, since the space of a link has infinite dimension. With
tails it does: if the weight of `Ω` outside `|l_e| ≤ M + j` is at most `((δ / 2) exp (-j / 4))²` for
every `j`, then the entropies on a set `B` of links satisfy

`|S(Ω_{M + j}) - S(Φ)| ≤ 500 √δ (1 + |B| log (2 M + 3))` for all `j`,

`Ω_{M'}` the normalized restriction of `Ω` to `|l_e| ≤ M'`
(`LGT.CompactQED.abs_regionEntropy_windowState_sub_le`). The entropy of a density operator on an
infinite-dimensional space is not defined in this library; the bound holds for every window, with a
right-hand side that does not depend on the window.

*Proof.* The continuity bound of the entropy (`Entropy.abs_vonNeumannEntropy_sub_le_sqrt`) is
applied to `Ω_{M + j}` and `Ω_{M + j + 1}`, in dimension `(2 (M + j) + 3)^|B|`. The distance
decreases exponentially in `j` and the logarithm of the dimension increases linearly, so that the
errors have a finite sum.

For compact QED the tails are those of `LGT.CompactQED.norm_cut_compl_le_of_le`, and `Φ` is the
ground state of the Hamiltonian cut to `|l_e| ≤ M` on the states without static charges
(`LGT.CompactQED.exists_abs_regionEntropy_windowState_sub_le`): **a bound of the entropy of the
truncated ground state is one of the ground state on all fluxes**, up to an error that is a power of
`1 / L` for a cutoff of order `log L / log log L`. The gap is a hypothesis.

The error contains the number of links of `B` and `log M`. It is small because `δ` is a power of
`1/L`. At a cutoff that does not grow with `L` this argument gives nothing: arXiv:2203.16012
(`TEXT_main.tex`, line 103) notes that the dependence of Fannes' inequality on the dimension spoils
an area law obtained in this way, and truncates near the cut only.

The statements are the library's own. The first part mentions no gauge theory.

## Main results

* `LGT.CompactQED.regionEntropy_extend` — more fluxes with amplitude zero do not change the entropy.
* `LGT.CompactQED.abs_regionEntropy_windowState_sub_le` — **the transfer of the entropy**.
* `LGT.CompactQED.exists_abs_regionEntropy_windowState_sub_le`,
  `LGT.CompactQED.exists_abs_regionEntropy_windowState_sub_le_penalized` — compact QED with a gap,
  truncated on the states without static charges, or on all fluxes with a penalty for charges.
-/

open LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling
open ManyBody Matrix Entropy
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The fluxes `|a| ≤ M`. -/
abbrev window (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) M

variable (E) in
/-- The configurations with fluxes `|l_e| ≤ M`, among all configurations. -/
abbrev fluxWindow (M : ℕ) : Config (fun _ : E ↦ window M) ↪ (E → ℤ) := windowEmb E (window M)

omit [Fintype E] [DecidableEq E] in
theorem mem_range_fluxWindow {M : ℕ} {l : E → ℤ} :
    l ∈ Set.range (fluxWindow E M) ↔ ∀ e, |l e| ≤ M := by
  constructor
  · rintro ⟨y, rfl⟩ e
    exact abs_le.2 (Finset.mem_Icc.1 (y e).property)
  · intro h
    exact ⟨fun e ↦ ⟨l e, Finset.mem_Icc.2 (abs_le.1 (h e))⟩, rfl⟩

/-- A vector on the fluxes `|l_e| ≤ M` as one on the fluxes `|l_e| ≤ M'`. -/
def extend {M : ℕ} (M' : ℕ) (v : EuclideanSpace ℂ (Config fun _ : E ↦ window M)) :
    EuclideanSpace ℂ (Config fun _ : E ↦ window M') :=
  boxRestr (fluxWindow E M') (boxIncl (fluxWindow E M) v)

theorem boxIncl_extend {M M' : ℕ} (hM : M ≤ M')
    (v : EuclideanSpace ℂ (Config fun _ : E ↦ window M)) :
    boxIncl (fluxWindow E M') (extend M' v) = boxIncl (fluxWindow E M) v := by
  rw [extend, boxIncl_boxRestr]
  refine lp.ext <| funext fun l ↦ ?_
  by_cases hl : l ∈ Set.range (fluxWindow E M')
  · rw [cut_apply_of_mem hl]
  · rw [cut_apply_of_notMem hl, boxIncl_apply_of_notMem]
    exact fun h ↦ hl (mem_range_fluxWindow.2 fun e ↦
      (mem_range_fluxWindow.1 h e).trans (by exact_mod_cast hM))

/-! ### The entropy in a larger window -/

/-- The inclusion of the fluxes `|a| ≤ M` in `|a| ≤ M'`, on the links of a set. -/
def includeConfig {ι : Type*} {M M' : ℕ} (hM : M ≤ M') (a : ι → window M) : ι → window M' :=
  fun e ↦ ⟨a e, Finset.Icc_subset_Icc (by simpa using hM) (by simpa using hM) (a e).property⟩

theorem includeConfig_injective {ι : Type*} {M M' : ℕ} (hM : M ≤ M') :
    Function.Injective (includeConfig (ι := ι) hM) := fun a a' h ↦ funext fun e ↦ by
  have h1 := congrArg Subtype.val (congrFun h e)
  exact Subtype.ext h1

/-- The matrix of the inclusion of configurations. -/
def includeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M M' : ℕ} (hM : M ≤ M') :
    Matrix (ι → window M') (ι → window M) ℂ :=
  Matrix.of fun a b ↦ if a = includeConfig hM b then 1 else 0

theorem includeMatrix_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {M M' : ℕ}
    (hM : M ≤ M') : (includeMatrix (ι := ι) hM)ᴴ * includeMatrix (ι := ι) hM =
      (1 : Matrix (ι → window M) (ι → window M) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, includeMatrix, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    (includeConfig_injective hM).eq_iff]

section Include

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {M M' : ℕ}
  (hM : M ≤ M') (C : Matrix (ι → window M) (κ → window M) ℂ)

theorem include_mul_mul_apply_include (a : ι → window M) (b : κ → window M) :
    (includeMatrix (ι := ι) hM * C * (includeMatrix (ι := κ) hM)ᴴ) (includeConfig hM a)
      (includeConfig hM b) = C a b := by
  simp [Matrix.mul_apply, includeMatrix, (includeConfig_injective hM).eq_iff, apply_ite star]

theorem include_mul_mul_apply_of_left {a : ι → window M'} (ha : ∀ a', a ≠ includeConfig hM a')
    (b : κ → window M') :
    (includeMatrix (ι := ι) hM * C * (includeMatrix (ι := κ) hM)ᴴ) a b = 0 := by
  simp [Matrix.mul_apply, includeMatrix, ha]

theorem include_mul_mul_apply_of_right (a : ι → window M') {b : κ → window M'}
    (hb : ∀ b', b ≠ includeConfig hM b') :
    (includeMatrix (ι := ι) hM * C * (includeMatrix (ι := κ) hM)ᴴ) a b = 0 := by
  simp [Matrix.mul_apply, includeMatrix, hb]

end Include

theorem cutMatrix_extend {M M' : ℕ} (hM : M ≤ M') (B : Finset E)
    (v : EuclideanSpace ℂ (Config fun _ : E ↦ window M)) :
    ManyBody.cutMatrix B (WithLp.ofLp (extend M' v)) =
      includeMatrix (ι := {e // e ∈ B}) hM * ManyBody.cutMatrix B (WithLp.ofLp v) *
        (includeMatrix (ι := {e // e ∉ B}) hM)ᴴ := by
  ext a b
  -- the flux of the glued configuration
  have hval (e : E) : fluxWindow E M' ((cutEquiv (fun _ : E ↦ window M') B).symm (a, b)) e =
      if h : e ∈ B then (a ⟨e, h⟩ : ℤ) else b ⟨e, h⟩ := by
    change (((cutEquiv (fun _ : E ↦ window M') B).symm (a, b) e : window M') : ℤ) = _
    by_cases he : e ∈ B <;> simp [he]
  have hout (h : ¬∀ e, |fluxWindow E M' ((cutEquiv (fun _ : E ↦ window M') B).symm (a, b)) e| ≤
      (M : ℤ)) : ManyBody.cutMatrix B (WithLp.ofLp (extend M' v)) a b = 0 :=
    boxIncl_apply_of_notMem _ v fun h' ↦ h (mem_range_fluxWindow.1 h')
  by_cases ha : ∃ a', a = includeConfig hM a'
  · by_cases hb : ∃ b', b = includeConfig hM b'
    · obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      rw [include_mul_mul_apply_include]
      have h1 : fluxWindow E M' ((cutEquiv (fun _ : E ↦ window M') B).symm
          (includeConfig hM a', includeConfig hM b')) =
            fluxWindow E M ((cutEquiv (fun _ : E ↦ window M) B).symm (a', b')) := by
        funext e
        rw [hval]
        change _ = (((cutEquiv (fun _ : E ↦ window M) B).symm (a', b') e : window M) : ℤ)
        by_cases he : e ∈ B <;> simp [he, includeConfig]
      exact (congrArg (fun x ↦ (boxIncl (fluxWindow E M) v : ℓ²(E → ℤ, ℂ)) x) h1).trans
        (boxIncl_apply_self _ v _)
    · rw [include_mul_mul_apply_of_right hM _ a fun b' h ↦ hb ⟨b', h⟩]
      refine hout fun h ↦ hb ⟨fun e ↦ ⟨b e, Finset.mem_Icc.2 (abs_le.1 ?_)⟩, rfl⟩
      have h2 := h e.val
      rwa [hval, dite_eq_right e.property] at h2
  · rw [include_mul_mul_apply_of_left hM _ (fun a' h ↦ ha ⟨a', h⟩) b]
    refine hout fun h ↦ ha ⟨fun e ↦ ⟨a e, Finset.mem_Icc.2 (abs_le.1 ?_)⟩, rfl⟩
    have h2 := h e.val
    rwa [hval, dite_eq_left e.property] at h2

/-- **More fluxes with amplitude zero do not change the entropy.** -/
theorem regionEntropy_extend {M M' : ℕ} (hM : M ≤ M') (B : Finset E)
    (v : EuclideanSpace ℂ (Config fun _ : E ↦ window M)) :
    regionEntropy (extend M' v) B = regionEntropy v B := by
  have h1 : regionState (extend M' v) B =
      singleKrausMap (includeMatrix hM) (regionState v B) := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose, regionState_eq_cutMatrix_mul_conjTranspose,
      cutMatrix_extend hM, singleKrausMap_apply]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (includeMatrix hM)ᴴ (includeMatrix hM),
      includeMatrix_conjTranspose_mul, Matrix.one_mul]
  rw [regionEntropy, regionEntropy, ← vonNeumannEntropy_singleKraus_isometry (includeMatrix hM)
    (includeMatrix_conjTranspose_mul hM) _ (regionState_isHermitian B v)]
  exact vonNeumannEntropy_congr h1 _ _

/-- **Continuity of the entropy between two windows.** -/
theorem abs_regionEntropy_sub_le_of_window {M M' : ℕ} (hM : M ≤ M') (B : Finset E)
    {u : EuclideanSpace ℂ (Config fun _ : E ↦ window M)}
    {w : EuclideanSpace ℂ (Config fun _ : E ↦ window M')} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {d : ℝ}
    (hd : ‖boxIncl (fluxWindow E M) u - boxIncl (fluxWindow E M') w‖ ≤ d) :
    |regionEntropy w B - regionEntropy u B| ≤
      4 * √d * (1 + B.card * Real.log (2 * M' + 1)) := by
  have hu' : ‖extend M' u‖ = 1 := by
    rw [← (boxIncl (fluxWindow E M')).norm_map, boxIncl_extend hM, LinearIsometry.norm_map, hu]
  have h1 := abs_regionEntropy_sub_le_sqrt_traceDistance _ w (extend M' u) hw hu' B
  rw [regionEntropy_extend hM] at h1
  have h2 : ‖w - extend M' u‖ ≤ d := by
    rw [← (boxIncl (fluxWindow E M')).norm_map, map_sub, boxIncl_extend hM, norm_sub_rev]
    exact hd
  have hcard : (Fintype.card (RegionConfig (fun _ : E ↦ window M') B) : ℝ) =
      (2 * M' + 1) ^ B.card := by
    have h3 : Fintype.card (window M') = 2 * M' + 1 := by
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    rw [Fintype.card_fun, h3, Fintype.card_coe]
    push_cast
    rfl
  have hlog : Real.log (Real.exp 1 * Fintype.card (RegionConfig (fun _ : E ↦ window M') B)) =
      1 + B.card * Real.log (2 * M' + 1) := by
    rw [hcard, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp, Real.log_pow]
  rw [hlog] at h1
  refine h1.trans ?_
  have h4 : 0 ≤ Real.log (2 * (M' : ℝ) + 1) := Real.log_nonneg
    (by linarith [M'.cast_nonneg (α := ℝ)])
  gcongr
  exact (Matrix.traceDistance_vecMulVec_le_norm_sub hw hu').trans h2

/-! ### The transfer of the entropy -/

/-- **The normalized restriction of a vector to the fluxes `|l_e| ≤ M`.** -/
def windowState (Ω : ℓ²(E → ℤ, ℂ)) (M : ℕ) : EuclideanSpace ℂ (Config fun _ : E ↦ window M) :=
  (‖boxRestr (fluxWindow E M) Ω‖ : ℂ)⁻¹ • boxRestr (fluxWindow E M) Ω

theorem norm_windowState_and_dist {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : ℕ} {η : ℝ}
    (hη : ‖cut (Set.range (fluxWindow E M))ᶜ Ω‖ ≤ η) (hη1 : η ≤ 1 / 2) :
    ‖windowState Ω M‖ = 1 ∧ ‖Ω - boxIncl (fluxWindow E M) (windowState Ω M)‖ ≤ 2 * η := by
  have h1 : Ω - boxIncl (fluxWindow E M) (boxRestr (fluxWindow E M) Ω) =
      cut (Set.range (fluxWindow E M))ᶜ Ω := by rw [boxIncl_boxRestr, sub_cut_apply]
  have h2 : boxRestr (fluxWindow E M) Ω ≠ 0 := by
    intro h0
    rw [h0, map_zero, sub_zero] at h1
    rw [← h1, hΩ] at hη
    linarith
  refine ⟨norm_smul_inv_norm (𝕜 := ℂ) h2, ?_⟩
  have h3 := norm_inv_norm_smul_sub_le_two_mul hΩ
    (Φ := boxIncl (fluxWindow E M) (boxRestr (fluxWindow E M) Ω)) fun h ↦
      h2 ((boxIncl (fluxWindow E M)).injective (by rw [h, map_zero]))
  rw [LinearIsometry.norm_map, ← map_smul, norm_sub_rev, norm_sub_rev (boxIncl _ _), h1] at h3
  exact h3.trans (by linarith)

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

/-- **The transfer of the entropy.** Let `Ω` be a unit vector of `ℓ²` of the integer fluxes, `Φ` a
unit vector on the fluxes `|l_e| ≤ M`, `M ≥ 1`, with `‖Ω - Φ‖ ≤ δ ≤ 1`, and let the weight of `Ω`
outside `|l_e| ≤ M + j` be at most `((δ / 2) exp (-j / 4))²` for every `j`. The entropy of the
normalized restriction of `Ω` to `|l_e| ≤ M + j` differs from that of `Φ`, on any set `B` of links,
by at most `500 √δ (1 + |B| log (2 M + 3))`, for every `j`. -/
theorem abs_regionEntropy_windowState_sub_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : ℕ}
    (hM : 0 < M) {Φ : EuclideanSpace ℂ (Config fun _ : E ↦ window M)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hd : ‖Ω - boxIncl (fluxWindow E M) Φ‖ ≤ δ)
    (htail : ∀ j : ℕ, ‖cut (Set.range (fluxWindow E (M + j)))ᶜ Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) (B : Finset E) (j : ℕ) :
    |regionEntropy (windowState Ω (M + j)) B - regionEntropy Φ B| ≤
      500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have hexp : ∀ j : ℕ, Real.exp (-(j / 4 : ℝ)) ≤ 1 := fun j ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hws : ∀ j : ℕ, ‖windowState Ω (M + j)‖ = 1 ∧
      ‖Ω - boxIncl (fluxWindow E (M + j)) (windowState Ω (M + j))‖ ≤
        δ * Real.exp (-(j / 4 : ℝ)) := fun j ↦ by
    have h1 := norm_windowState_and_dist hΩ (htail j) (by
      nlinarith [hexp j, Real.exp_pos (-(j / 4 : ℝ))])
    exact ⟨h1.1, h1.2.trans_eq (by ring)⟩
  set L : ℝ := Real.log (2 * M + 3) with hL
  set b : ℝ := (B.card : ℝ) with hb
  have hb0 : 0 ≤ b := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  set A : ℝ := 1 + b * L with hA
  have hA0 : 0 < A := by positivity
  have hbA : b ≤ A := by nlinarith
  set s : ℝ := √δ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h2 : 4 * √2 ≤ 6 := by nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
  -- the logarithms of the dimensions
  have hlog : ∀ i : ℕ, Real.log (2 * ((M + (i + 1) : ℕ) : ℝ) + 1) ≤ L + i := fun i ↦ by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, hL, Real.exp_log (by positivity)]
    have h3 := Real.add_one_le_exp (i : ℝ)
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  -- one step
  have hstep : ∀ i : ℕ, |regionEntropy (windowState Ω (M + (i + 1))) B -
      regionEntropy (windowState Ω (M + i)) B| ≤ 6 * s * ((8 / 9) ^ i * (A + b * i)) := fun i ↦ by
    have hdist : ‖boxIncl (fluxWindow E (M + i)) (windowState Ω (M + i)) -
        boxIncl (fluxWindow E (M + (i + 1))) (windowState Ω (M + (i + 1)))‖ ≤
          2 * δ * Real.exp (-(i / 4 : ℝ)) := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub
        (boxIncl (fluxWindow E (M + i)) (windowState Ω (M + i))) Ω
        (boxIncl (fluxWindow E (M + (i + 1))) (windowState Ω (M + (i + 1))))
      rw [norm_sub_rev _ Ω] at h3
      have h4 : Real.exp (-(((i + 1 : ℕ) : ℝ) / 4)) ≤ Real.exp (-(i / 4 : ℝ)) :=
        Real.exp_le_exp.2 (by push_cast; linarith)
      have h5 := (hws i).2
      have h6 := (hws (i + 1)).2.trans (mul_le_mul_of_nonneg_left h4 hδ0)
      linarith
    refine (abs_regionEntropy_sub_le_of_window (by omega) B (hws i).1 (hws (i + 1)).1
      hdist).trans ?_
    have h5 : √(2 * δ * Real.exp (-(i / 4 : ℝ))) ≤ √2 * s * (8 / 9) ^ i := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_half, show -(i / 4 : ℝ) / 2 = -(i / 8 : ℝ) by ring]
      exact exp_neg_div_eight_le i
    have h6 : 1 + b * Real.log (2 * ((M + (i + 1) : ℕ) : ℝ) + 1) ≤ A + b * i := by
      have := mul_le_mul_of_nonneg_left (hlog i) hb0
      rw [hA]
      linarith
    have h7 : 0 ≤ 1 + b * Real.log (2 * ((M + (i + 1) : ℕ) : ℝ) + 1) := by
      have : 0 ≤ Real.log (2 * ((M + (i + 1) : ℕ) : ℝ) + 1) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg (M + (i + 1)) : (0 : ℝ) ≤ _)])
      positivity
    calc 4 * √(2 * δ * Real.exp (-(i / 4 : ℝ))) *
          (1 + b * Real.log (2 * ((M + (i + 1) : ℕ) : ℝ) + 1))
        ≤ 4 * (√2 * s * (8 / 9) ^ i) * (A + b * i) := by gcongr
      _ = 4 * √2 * (s * ((8 / 9) ^ i * (A + b * i))) := by ring
      _ ≤ 6 * (s * ((8 / 9) ^ i * (A + b * i))) := by gcongr
      _ = _ := by ring
  -- the first step
  have h0 : |regionEntropy (windowState Ω (M + 0)) B - regionEntropy Φ B| ≤ 6 * s * A := by
    have hdist : ‖boxIncl (fluxWindow E M) Φ -
        boxIncl (fluxWindow E (M + 0)) (windowState Ω (M + 0))‖ ≤ 2 * δ := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (boxIncl (fluxWindow E M) Φ) Ω
        (boxIncl (fluxWindow E (M + 0)) (windowState Ω (M + 0)))
      rw [norm_sub_rev _ Ω] at h3
      have h5 := (hws 0).2.trans (mul_le_mul_of_nonneg_left (hexp 0) hδ0)
      linarith
    refine (abs_regionEntropy_sub_le_of_window (by omega) B hΦ (hws 0).1 hdist).trans ?_
    have h6 : Real.log (2 * ((M + 0 : ℕ) : ℝ) + 1) ≤ L :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h7 : 0 ≤ Real.log (2 * ((M + 0 : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg (M + 0) : (0 : ℝ) ≤ _)])
    calc 4 * √(2 * δ) * (1 + b * Real.log (2 * ((M + 0 : ℕ) : ℝ) + 1))
        ≤ 4 * √(2 * δ) * A := by rw [hA]; gcongr
      _ = 4 * √2 * (s * A) := by rw [Real.sqrt_mul zero_le_two]; ring
      _ ≤ 6 * (s * A) := by gcongr
      _ = _ := by ring
  -- the sum of the steps
  have hsum : ∀ j : ℕ, |regionEntropy (windowState Ω (M + j)) B - regionEntropy Φ B| ≤
      6 * s * (10 * A + 72 * b - (8 / 9) ^ j * (9 * (A + b * j) + 72 * b)) := fun j ↦ by
    induction j with
    | zero =>
      refine h0.trans_eq ?_
      push_cast
      ring
    | succ i ih =>
      refine (abs_sub_le _ (regionEntropy (windowState Ω (M + i)) B) _).trans
        ((add_le_add (hstep i) ih).trans_eq ?_)
      push_cast
      ring
  refine (hsum j).trans ?_
  have h8 : 0 ≤ (8 / 9 : ℝ) ^ j * (9 * (A + b * j) + 72 * b) := by positivity
  calc 6 * s * (10 * A + 72 * b - (8 / 9) ^ j * (9 * (A + b * j) + 72 * b))
      ≤ 6 * s * (83 * A) := by gcongr; linarith
    _ ≤ 500 * s * A := by nlinarith [mul_nonneg hs0 hA0.le]

/-! ### Compact QED -/

section CompactQED

variable {V : Type*} [Fintype V] [DecidableEq V] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- **The entropy of an eigenvector of compact QED from an approximation with a cutoff.** Let `Ω` be
a normalized eigenvector whose energy is the least one on all fluxes. Let `Y` and
`M ≥ 4 Y / log Y` be as in `LGT.CompactQED.norm_cut_compl_le_of_le`, with
`√(8|E|) exp (-Y) ≤ δ / 2`, `δ ≤ 1`. If `Φ` is a unit vector on the fluxes `|l_e| ≤ M` with
`‖Ω - Φ‖ ≤ δ`, the entropy of the normalized restriction of `Ω` to `|l_e| ≤ M'` differs from that of
`Φ` by at most `500 √δ (1 + |B| log (2 M + 3))`, for every `M' ≥ M` and every set `B` of links. -/
theorem abs_regionEntropy_windowState_sub_le_of_eigen (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ : ℝ}
    (hnorm : ‖Ω‖ = 1) (heigen : ∀ l, (hopData Λ plaq g).act Ω l = E₀ * Ω l)
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn0 : 0 < n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hδY : √(8 * Fintype.card E) * Real.exp (-Y) ≤ δ / 2) {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M)
    {Φ : EuclideanSpace ℂ (Config fun _ : E ↦ window M)} (hΦ : ‖Φ‖ = 1)
    (hd : ‖Ω - boxIncl (fluxWindow E M) Φ‖ ≤ δ) (B : Finset E) {M' : ℕ} (hMM' : M ≤ M') :
    |regionEntropy (windowState Ω M') B - regionEntropy Φ B| ≤
      500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hl1 : 1 ≤ Real.log Y := by rwa [Real.le_log_iff_exp_le hY0]
  have hM0 : 0 < M := by
    have h1 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
    exact_mod_cast h1
  -- the tails: a larger cutoff belongs to a larger `Y`
  have htail : ∀ j : ℕ, ‖cut (Set.range (fluxWindow E (M + j)))ᶜ Ω‖ ≤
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
      (hYg.trans hYj) hMj fun l _ hl ↦ mem_range_fluxWindow.2 hl).trans ?_
    rw [neg_add, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδY (Real.exp_pos _).le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hMM'
  exact abs_regionEntropy_windowState_sub_le hnorm hM0 hΦ hδ1 hd htail B j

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
gap of at least `Δ / 2`. For every set `B` of links and every `M' ≥ M` the entropy of the normalized
restriction of `Ω` to `|l_e| ≤ M'` differs from the entropy of `Φ` by at most
`500 √δ (1 + |B| log (2 M + 3))`. -/
theorem exists_abs_regionEntropy_windowState_sub_le (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ}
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
      ∀ (B : Finset E) (M' : ℕ), M ≤ M' →
        |regionEntropy (windowState Ω M') B -
            regionEntropy (boxRestr (fluxWindow E M) (boxIncl (neutralEmb Λ M) Φ)) B| ≤
          500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hd⟩ :=
    exists_isGapped_neutralMatrix hg hΔ h hflow hn0 hn hδ hδ1 hY hYg hYδ hM
  refine ⟨E₁, Φ, hΦ, hgap, hspan, hd, fun B M' hMM' ↦ ?_⟩
  -- the truncated ground state on the window
  have hincl : boxIncl (fluxWindow E M) (boxRestr (fluxWindow E M) (boxIncl (neutralEmb Λ M) Φ)) =
      boxIncl (neutralEmb Λ M) Φ := by
    rw [boxIncl_boxRestr]
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (fluxWindow E M)
    · rw [cut_apply_of_mem hl]
    · rw [cut_apply_of_notMem hl, boxIncl_apply_of_notMem]
      exact fun h' ↦ hl (mem_range_fluxWindow.2 (mem_range_neutralEmb.1 h').2)
  refine abs_regionEntropy_windowState_sub_le_of_eigen hg h.norm_eq_one h.eigen
    (isLowerBound_of_isGappedGroundStateOn hg hΔ h) hflow hn0 hn hδ1 hY hYg
    (sqrt_mul_exp_neg_le hΔ hδ hYδ) hM ?_ (by rwa [hincl]) B hMM'
  rw [← (boxIncl (fluxWindow E M)).norm_map, hincl, LinearIsometry.norm_map, hΦ]

/-- **The same with a penalty for static charges, on all fluxes `|l_e| ≤ M`**, that is on the tensor
product of the spaces of the links. The assumptions on `Ω`, `δ`, `Y` and `M` are those of
`LGT.CompactQED.exists_abs_regionEntropy_windowState_sub_le`, and the penalty
`λ ∑_v (1 - cos (2π ρ_v / K))` is as in `LGT.CompactQED.isGappedGroundState_penalized`. So a bound
`S(Φ) ≤ c` of the entropy of the truncated ground state on a set `B` of links gives
`S ≤ c + 500 √δ (1 + |B| log (2 M + 3))` for `Ω` on every window of fluxes. -/
theorem exists_abs_regionEntropy_windowState_sub_le_penalized (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)}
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
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (Config fun _ : E ↦ window M)), ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix (fluxWindow E M) (penalized Λ plaq g lam K).diag
        (hoppingPart (penalized Λ plaq g lam K))) E₁ (Δ / 2) ∧
      groundSpace (boxMatrix (fluxWindow E M) (penalized Λ plaq g lam K).diag
        (hoppingPart (penalized Λ plaq g lam K))) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (fluxWindow E M) Φ‖ ≤ δ ∧
      ∀ (B : Finset E) (M' : ℕ), M ≤ M' →
        |regionEntropy (windowState Ω M') B - regionEntropy Φ B| ≤
          500 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ h
  have hpen := isGappedGroundState_penalized hg hΔ h hlam hD0 hK0 hD hK hlamK
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hd⟩ := exists_isGapped_boxMatrix_of_le hg hΔ
    (𝓗 := penalized Λ plaq g lam K) rfl hpen h.eigen hE hflow hn0 hn hδ hδ1 hY hYg hYδ hM
    (fluxWindow E M) fun l _ hl ↦ mem_range_fluxWindow.2 hl
  exact ⟨E₁, Φ, hΦ, hgap, hspan, hd, fun B M' hMM' ↦
    abs_regionEntropy_windowState_sub_le_of_eigen hg h.norm_eq_one h.eigen hE hflow hn0 hn hδ1 hY
      hYg (sqrt_mul_exp_neg_le hΔ hδ hYδ) hM hΦ hd B hMM'⟩

end CompactQED

end CompactQED

end LGT

end
