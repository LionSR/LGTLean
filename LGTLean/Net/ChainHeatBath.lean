/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductHeatBath
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Heat-bath gaps from a linear order

A chain may have arbitrary on-site fields and nonidentical bonds. Only the interaction across
a cut enters the estimate. At a single cut the contraction on centered observables has the
Birkhoff coefficient `(r-1)/(r+1)`, where the weight is between one and `r` times a product.
The proof compares two variances with opposite signs under that product. Several cuts in
series give a contraction independent of the length of the system.

The main estimate, `energy_le_of_order`, bounds the inverse gap by `32 d r³` if the interaction
has range `d`. Break the order into blocks of `d ⌊r⌋` sites. A martingale difference uses the
energy of a window of two blocks, plus at most a twelfth of the sum of three consecutive
differences. The latter terms can be absorbed. The finite scan is used only inside a window.

When each bond integrates to a constant over its right endpoint, scan with the free
left marginal at each cut. Only one bond is lost in this comparison, improving the global
inverse gap to `32 d r²` (`energy_le_of_balanced_intervals`). If in every run of `c`
spins there is a cut of ratio `q` after averaging intervening sites, the general
window length can be reduced from order `d r` to order `(2 c + d) q`
(`energy_le_of_order_of_marginal`). A scan bound is still needed on this window.

This file belongs with the other heat-bath estimates in QICLean when their interface moves there.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath

variable {E G : Type*} [TopologicalSpace G]

theorem Off.smul {A : Finset E} {f : C(E → G, ℝ)} (hf : Off A f) (r : ℝ) : Off A (r • f) := by
  intro x y h
  rw [smul_apply, smul_apply, hf h]

namespace Weight

variable [DecidableEq E] [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)]
  (W : Weight E G) {A B : Finset E} {f g : C(E → G, ℝ)} {r : ℝ}

theorem energy_smul (A : Finset E) (c : ℝ) (f : C(E → G, ℝ)) :
    W.energy μ A (c • f) = c ^ 2 * W.energy μ A f := by
  rw [energy, map_smul, ← smul_sub, energy, sq, sq]
  change _ = c ^ 2 • mean μ _
  rw [← map_smul]
  congr 1
  ext x
  simp only [mul_apply, pow_apply, smul_apply, smul_eq_mul]
  ring

theorem energy_add_off (f : C(E → G, ℝ)) (hg : Off A g) :
    W.energy μ A (f + g) = W.energy μ A f := by
  rw [energy, energy, map_add, W.proj_fixed μ hg, add_sub_add_right_eq_sub]

private theorem energy_add_smul_proj (h : A ⊆ B) (s t : ℝ) (f : C(E → G, ℝ)) :
    W.energy μ B (s • f + t • W.proj μ A f) =
      s ^ 2 * W.energy μ A f + (s + t) ^ 2 * W.energy μ B (W.proj μ A f) := by
  rw [← W.energy_add_energy_proj μ h, W.energy_add_off μ _
    ((W.proj_off μ A f).smul t), map_add, map_smul, map_smul,
    W.proj_fixed μ (W.proj_off μ A f), ← add_smul, energy_smul, energy_smul]

variable {W}

private theorem Cut.energy_add (h : W.Cut A B 1) (hf : Off B f) (hg : Off A g) :
    W.energy μ (A ∪ B) (f + g) = W.energy μ A f + W.energy μ (A ∪ B) g := by
  have hfg := (W.proj_off μ A f).union (h.proj_off μ hf)
  rw [← W.energy_add_energy_proj μ (subset_union_left (s₁ := A) (s₂ := B)),
    W.energy_add_off μ _ hg, map_add, W.proj_fixed μ hg, add_comm (W.proj μ A f),
    W.energy_add_off μ _ hfg]

/-- Squared maximal correlation across a cut. Compare the variances of
`(r-1) f ± (r+1) P_A f`. Under the product the signs make no difference. The estimate
is sharp already for a two-spin Ising bond with weights `1` and `r`. -/
theorem Cut.energy_proj_le_sq (h : W.Cut A B r) (hr : 1 ≤ r) (hf : Off B f) :
    W.energy μ (A ∪ B) (W.proj μ A f) ≤
      ((r - 1) / (r + 1)) ^ 2 * W.energy μ (A ∪ B) f := by
  rcases hr.eq_or_lt with he | hr
  · subst r
    have h0 := (W.proj_off μ A f).union (h.proj_off μ hf)
    simp [energy, W.proj_fixed μ h0]
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let U : Weight E G := ⟨L.val * D.val, fun x ↦ mul_pos (L.pos x) (D.pos x)⟩
  have hc : U.Cut A B 1 :=
    ⟨L, D, hL, hD, fun x ↦ ⟨le_rfl, (one_mul _).symm.le⟩⟩
  let g (t : ℝ) := (r - 1) • f + t • W.proj μ A f
  have he : U.energy μ (A ∪ B) (g (r + 1)) = U.energy μ (A ∪ B) (g (-(r + 1))) := by
    have hq := W.proj_off μ A f
    unfold g
    rw [hc.energy_add μ (hf.smul _) (hq.smul _), hc.energy_add μ (hf.smul _) (hq.smul _),
      energy_smul μ U _ (r + 1), energy_smul μ U _ (-(r + 1)), neg_sq]
  have h₁ := W.energy_le_mul μ (U := U) (fun x ↦ (hw x).2) (A ∪ B) (g (r + 1))
  have h₂ := U.energy_le_mul μ (U := W) (r := 1)
    (fun x ↦ (hw x).1.trans (one_mul _).symm.le) (A ∪ B) (g (-(r + 1)))
  rw [he] at h₁
  rw [one_mul] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by linarith))
  unfold g at h₃
  have hs : A ⊆ A ∪ B := subset_union_left
  rw [energy_add_smul_proj μ W hs, energy_add_smul_proj μ W hs] at h₃
  rw [← W.energy_add_energy_proj μ hs f, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  linarith only [h₃]

/-- Projecting one side of an exact cut can only decrease the error on the other. -/
theorem Cut.energy_proj_le (h : W.Cut A B 1) (f : C(E → G, ℝ)) :
    W.energy μ B (W.proj μ A f) ≤ W.energy μ B f := by
  refine (W.energy_le μ _ (h.proj_off μ (W.proj_off μ B f))).trans ?_
  rw [← map_sub]
  exact W.sq_proj_le μ A _

/-! ### Moving along a chain

The consecutive blocks of sites are `T i \ T (i+1)`, for a decreasing family of tails `T`.
A cut has ratio at most `r`. A gap of `d` blocks makes the two sides conditionally independent.
-/

/-- Integrating out unused coordinates in the updated region does not change
the conditional projection. -/
theorem proj_marginal (W : Weight E G) (h : B ⊆ A) (hf : Off B f) :
    (W.marginal μ B).proj μ A f = W.proj μ A f := by
  ext x
  rw [proj_apply, proj_apply]
  have he : (W.marginal μ B).val * f = resample μ B (W.val * f) := by
    rw [mul_comm W.val, resample_mul μ hf, mul_comm]
    rfl
  rw [he, resample_resample, union_eq_left.mpr h]
  change _ / resample μ A (resample μ B W.val) x = _
  rw [resample_resample, union_eq_left.mpr h]

theorem energy_marginal (W : Weight E G) (h : B ⊆ A) (hf : Off B f) :
    (W.marginal μ B).energy μ A f = W.energy μ A f := by
  rw [energy, energy, W.proj_marginal μ h hf, sq, sq]
  have hd := hf.sub ((W.proj_off μ A f).subset h)
  rw [← mean_resample μ B (W.val * _), mul_comm W.val, pow_two, resample_mul μ (hd.mul hd),
    mul_comm]
  rfl

/-- There is a cut between the nested tails `B` and `D` with the given
ratio after integrating a subset of the intervening spins. The ratio can be
much smaller than for a cut at a prescribed site with all spins fixed. -/
def MarginalCut (W : Weight E G) (A B D : Finset E) (r : ℝ) : Prop :=
  ∃ S J : Finset E, D ⊆ S ∧ S ⊆ B ∧ J ⊆ S \ D ∧ (W.marginal μ J).Cut S (A \ S) r

theorem Cut.marginalCut (h : W.Cut B (A \ B) r) : W.MarginalCut μ A B B r := by
  refine ⟨B, ∅, subset_rfl, subset_rfl, empty_subset _, ?_⟩
  have he : W.marginal μ ∅ = W := by
    have ho : Off ∅ W.val := fun x y h ↦ congrArg W.val (funext fun e ↦ h e (by simp))
    unfold marginal
    simp only [resample_fixed μ ho]
  rwa [he]

theorem MarginalCut.energy_proj_le_sq {D I : Finset E}
    (h : W.MarginalCut μ A B D r) (hr : 1 ≤ r) (ha : I ⊆ A) (hb : B ⊆ I)
    (hf : Off (I \ D) f) :
    W.energy μ I (W.proj μ B f) ≤ ((r - 1) / (r + 1)) ^ 2 * W.energy μ I f := by
  obtain ⟨S, J, hd, hs, hj, hc⟩ := h
  have hsi := hs.trans hb
  have hjs := hj.trans sdiff_subset
  have hfj := hf.subset (hj.trans (sdiff_subset_sdiff hsi subset_rfl))
  have h' := (hc.subset subset_rfl (sdiff_subset_sdiff ha subset_rfl)).energy_proj_le_sq
    μ hr (hf.subset (sdiff_subset_sdiff subset_rfl hd))
  rw [union_sdiff_of_subset hsi, W.proj_marginal μ hjs hfj,
    W.energy_marginal μ (hjs.trans hsi) ((W.proj_off μ _ _).subset hjs),
    W.energy_marginal μ (hjs.trans hsi) hfj] at h'
  refine le_trans ?_ h'
  linarith only [W.energy_add_energy_proj μ hsi f, W.energy_add_energy_proj μ hb f,
    W.energy_mono μ hs f]

variable {T : ℕ → Finset E} {d c : ℕ}

/-- Correlation through several intervening stretches of `c` sites. The extra
`d` sites between stretches suffice for exact conditional independence. -/
theorem tail_contraction_of_marginal (hr : 1 ≤ r) (ht : Antitone T)
    (hc : ∀ k, W.MarginalCut μ (T 0) (T k) (T (k + c)) r)
    (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    {i j : ℕ} (hij : i ≤ j) (m : ℕ) (hf : Off (T i \ T (j + m * (c + d) + c)) f) :
    W.energy μ (T i) (W.proj μ (T j) f) ≤
      (((r - 1) / (r + 1)) ^ 2) ^ (m + 1) * W.energy μ (T i) f := by
  induction m generalizing f with
  | zero =>
    simp only [zero_mul, add_zero] at hf
    simpa using (hc j).energy_proj_le_sq μ hr (ht (Nat.zero_le i)) (ht hij) hf
  | succ m ih =>
    let k := j + m * (c + d) + c
    rw [show j + (m + 1) * (c + d) + c = k + d + c by unfold k; rw [Nat.succ_mul]; omega] at hf
    have hs' := (hs k).subset subset_rfl (sdiff_subset_sdiff (ht (Nat.zero_le i)) subset_rfl)
    have hf' := hf.subset (sdiff_subset_sdiff subset_rfl (ht (by omega : k ≤ k + d + c)))
    have h1 := ih (hs'.proj_off μ hf')
    have hj : j ≤ k + d := by unfold k; omega
    rw [W.proj_proj μ (ht hj)] at h1
    refine h1.trans ?_
    rw [pow_succ _ (m + 1), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hc (k + d)).energy_proj_le_sq μ hr (ht (Nat.zero_le i)) (ht (hij.trans hj)) hf)
      (by positivity)

theorem tail_contraction (hr : 1 ≤ r) (ht : Antitone T)
    (hc : ∀ k, W.Cut (T k) (T 0 \ T k) r)
    (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    {i j : ℕ} (hij : i ≤ j) (m : ℕ) (hf : Off (T i \ T (j + m * d)) f) :
    W.energy μ (T i) (W.proj μ (T j) f) ≤
      (((r - 1) / (r + 1)) ^ 2) ^ (m + 1) * W.energy μ (T i) f := by
  exact tail_contraction_of_marginal μ hr ht (c := 0) (fun k ↦ (hc k).marginalCut μ) hs
    hij m (by simpa using hf)

/-- A gap of order `r (1 + log t)` absorbs a factor `t²` at the cut. -/
theorem pow_contraction_mul_le (hr : 1 ≤ r) {t : ℝ} (ht : 1 ≤ t) {m : ℕ}
    (hm' : r * (1 + Real.log t) < (m : ℝ) + 1) :
    (((r - 1) / (r + 1)) ^ 2) ^ (m + 1) * t ^ 2 ≤ 1 / 48 := by
  rcases hr.eq_or_lt with h | h
  · subst r; norm_num
  have hr0 : 0 < r := by linarith
  have hm : (0 : ℝ) < (r - 1) / (r + 1) := by positivity
  have hl : Real.log ((r - 1) / (r + 1)) ≤ -(2 / r) := by
    have hlog := Real.sum_range_le_log_div (x := 1 / r) (by positivity)
      (by rw [div_lt_iff₀ hr0]; linarith) 1
    have ht : (1 + 1 / r) / (1 - 1 / r) = ((r - 1) / (r + 1))⁻¹ := by
      field_simp
    rw [ht, Real.log_inv, sum_range_one] at hlog
    norm_num at hlog
    rw [div_eq_mul_inv 2 r]
    linarith
  have h48 : 48 ≤ Real.exp 4 := by
    have ht := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [← Real.exp_natCast_mul] at ht
    norm_num at ht
    linarith
  have hh : Real.exp (-4) ≤ 1 / 48 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h48
  refine le_trans ?_ hh
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)) _).trans ?_
  field_simp
  linarith [mul_nonneg hr0.le (Real.log_nonneg ht)]

private theorem pow_contraction_le (hr : 1 ≤ r) :
    (((r - 1) / (r + 1)) ^ 2) ^ (⌊r⌋₊ + 1) ≤ 1 / 48 := by
  simpa using pow_contraction_mul_le hr (le_refl (1 : ℝ))
    (m := ⌊r⌋₊) (by simpa using Nat.lt_floor_add_one r)

omit [DecidableEq E] [T2Space G] in
private theorem sq_sub_le_thirds (W : Weight E G) (f g : C(E → G, ℝ)) :
    W.sq μ (f - g) ≤ 4 / 3 * W.sq μ f + 4 * W.sq μ g := by
  simp only [sq]
  change _ ≤ (4 / 3 : ℝ) • mean μ _ + (4 : ℝ) • mean μ _
  rw [← map_smul, ← map_smul, ← map_add]
  refine mean_mono μ (ContinuousMap.le_def.mpr fun x ↦ ?_)
  simp only [add_apply, mul_apply, pow_apply, sub_apply, smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (W.pos x).le (_root_.sq_nonneg (f x + 3 * g x))]

/-- A martingale difference is controlled by a two-block energy and an error involving
three differences. The third block lets us project away the far tail before estimating. -/
private theorem difference_le (hr : 1 ≤ r) (ht : Antitone T)
    (hc : ∀ k, W.MarginalCut μ (T 0) (T k) (T (k + c)) r)
    (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    {l : ℕ} (hl : l = ⌊r⌋₊ * (c + d) + c) (i : ℕ) (f : C(E → G, ℝ)) :
    W.energy μ (T i) f - W.energy μ (T (i + l)) f ≤
      4 / 3 * W.energy μ (T i \ T (i + l + l)) f +
        1 / 12 * (W.energy μ (T i) f - W.energy μ (T (i + l + l + l)) f) := by
  let A := T i \ T (i + l + l)
  let B := T (i + l)
  let D := T (i + l + l + l)
  have hd : d ≤ l := by
    rw [hl]
    have := Nat.le_mul_of_pos_left (c + d) (Nat.le_floor (by simpa using hr))
    omega
  have hs' : W.Cut D A 1 := (hs (i + l + l)).subset (ht (by omega))
    (sdiff_subset_sdiff (ht (Nat.zero_le _)) subset_rfl)
  have hb : B ⊆ T i := ht (by omega)
  have hdb : D ⊆ B := ht (by omega)
  have ha : A ⊆ T i := sdiff_subset
  let g := W.proj μ D f
  let v := W.proj μ A g
  have hvg : W.energy μ (T i) v ≤ W.energy μ (T i) g :=
    (le_add_of_nonneg_left (W.energy_nonneg μ A g)).trans (W.energy_add_energy_proj μ ha g).le
  have hc' : W.energy μ (T i) (W.proj μ B v) ≤ 1 / 48 * W.energy μ (T i) g := by
    have hoff : Off (T i \ T (i + l + ⌊r⌋₊ * (c + d) + c)) v := by
      rw [Nat.add_assoc (i + l), ← hl]
      exact W.proj_off μ A g
    exact (tail_contraction_of_marginal μ hr ht hc hs (Nat.le_add_right i l) ⌊r⌋₊ hoff).trans
      (mul_le_mul (pow_contraction_le hr) hvg (W.energy_nonneg μ _ _) (by norm_num))
  have he : W.proj μ B g = W.proj μ B f := W.proj_proj μ hdb _
  have h₁ : W.sq μ (W.proj μ B g - W.proj μ B v) ≤ W.energy μ A f := by
    rw [← map_sub]
    exact (W.sq_proj_le μ _ _).trans (hs'.energy_proj_le μ f)
  have h₂ : W.energy μ (T i) (W.proj μ B g) ≤
      4 / 3 * W.energy μ A f + 4 * (1 / 48 * W.energy μ (T i) g) := by
    have h₀ : W.proj μ (T i) (W.proj μ B g) = W.proj μ (T i) (W.proj μ B v) := by
      rw [W.proj_proj μ hb, W.proj_proj μ hb]
      exact (W.proj_proj μ ha g).symm
    have hh := W.sq_sub_le_thirds μ (W.proj μ B g - W.proj μ B v)
      (W.proj μ (T i) (W.proj μ B v) - W.proj μ B v)
    rw [sub_sub_sub_cancel_right, ← h₀] at hh
    have hsqr : W.sq μ (W.proj μ (T i) (W.proj μ B g) - W.proj μ B v) =
        W.energy μ (T i) (W.proj μ B v) := by
      rw [h₀, energy, sq, sq, sub_sq_comm]
    rw [hsqr] at hh
    exact hh.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_left hc' (by norm_num)))
  rw [he] at h₂
  have h₃ := W.energy_add_energy_proj μ hb f
  have h₄ : W.energy μ D f + W.energy μ (T i) g = W.energy μ (T i) f :=
    W.energy_add_energy_proj μ (hdb.trans hb) f
  change _ - W.energy μ B f ≤ 4 / 3 * W.energy μ A f + 1 / 12 * (_ - W.energy μ D f)
  linarith only [h₂, h₃, h₄]

/-- A finite scan pays at most `4 n b` inside each window of length `n`. Blocks are
successive differences of the nested tails `T`. -/
def ScanBound (W : Weight E G) (T : ℕ → Finset E) (b : ℝ) : Prop :=
  ∀ (i n : ℕ) (f : C(E → G, ℝ)),
    W.energy μ (T i \ T (i + n)) f ≤ 4 * n * b *
      ∑ k ∈ range n, W.energy μ (T (i + k) \ T (i + k + 1)) f

theorem scanBound_of_cuts (hr : 1 ≤ r) (ht : Antitone T)
    (hc : ∀ k, W.Cut (T k) (T 0 \ T k) r) : W.ScanBound μ T (r ^ 2) := by
  intro i n f
  let L := fun k ↦ T i \ T (i + k)
  let D := fun k ↦ T (i + k) \ T (i + n)
  let S := fun k ↦ T (i + k) \ T (i + k + 1)
  have hl : ∀ k < n, L (k + 1) = L k ∪ S k := by
    intro k _
    exact (sdiff_union_sdiff_cancel (ht (by omega)) (ht (by omega))).symm
  have hd : ∀ k < n, D k = S k ∪ D (k + 1) := by
    intro k hk
    exact (sdiff_union_sdiff_cancel (ht (by omega)) (ht (by omega))).symm
  have hb (k : ℕ) (_ : k ≤ n) : W.Cut (L k) (D k) r :=
    (hc (i + k)).symm.subset (sdiff_subset_sdiff (ht (Nat.zero_le i)) subset_rfl)
      sdiff_subset
  exact W.energy_le_scan μ (by linarith : 0 ≤ r) L D S (by simp [L]) (by simp [D]) hl hd hb f

variable {b : ℝ}

theorem ScanBound.energy_interval_le (hb : 0 ≤ b) (hscan : W.ScanBound μ T b)
    (f : C(E → G, ℝ)) {y : ℕ → ℝ}
    (hy : ∀ i, W.energy μ (T i \ T (i + 1)) f ≤ y i - y (i + 1)) (i n : ℕ) :
    W.energy μ (T i \ T (i + n)) f ≤ 4 * n * b * (y i - y (i + n)) := by
  refine (hscan i n f).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := sum_le_sum (s := range n) fun k _ ↦ hy (i + k)
  simp only [Nat.add_assoc] at h
  rw [sum_range_sub' (fun k ↦ y (i + k)), add_zero] at h
  exact h

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)] in
/-- A three-window error can be absorbed using a two-window budget. The factor three
includes the double counting of the budget. -/
theorem le_of_window {x y : ℕ → ℝ} {l : ℕ} {c : ℝ} (hl : 0 < l) (hc : 0 ≤ c)
    (he : ∃ n, x n = 0) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hx : Antitone x) (hy : Antitone y)
    (hw : ∀ i, x i - x (i + l) ≤ c * (y i - y (i + l + l)) +
      1 / 12 * (x i - x (i + l + l + l))) :
    x 0 ≤ 3 * c * y 0 := by
  let z (i : ℕ) := 11 * x i - x (i + l) - x (i + l + l) - 12 * c * (y i + y (i + l))
  have hstep (i : ℕ) : z i ≤ z (i + l) := by
    unfold z
    linarith only [hw i]
  have hz (n : ℕ) : z 0 ≤ z (n * l) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul]; exact ih.trans (hstep _)
  obtain ⟨n, hn⟩ := he
  have hxn : x (n * l) ≤ 0 := (hx (Nat.le_mul_of_pos_right n hl)).trans_eq hn
  have hz0 : z 0 ≤ 0 := by
    refine (hz n).trans ?_
    unfold z
    linarith only [hxn, hx0 (n * l + l), hx0 (n * l + l + l),
      mul_nonneg hc (add_nonneg (hy0 (n * l)) (hy0 (n * l + l)))]
  unfold z at hz0
  linarith only [hz0, hx (Nat.zero_le (0 + l)), hx (Nat.zero_le (0 + l + l)), hx0 0,
    mul_le_mul_of_nonneg_left (hy (Nat.zero_le (0 + l))) hc, mul_nonneg hc (hy0 0)]

/-- Use the marginal rather than the pointwise ratio in the length of the window.
The blocks of the ordered partition are the differences of successive tails. The function
`y` is any nonnegative budget that pays the respective block energies by its decrements. -/
theorem energy_le_of_tails_of_marginal (hr : 1 ≤ r) (ht : Antitone T)
    (he : ∃ n, T n = ∅)
    (hc : ∀ k, W.MarginalCut μ (T 0) (T k) (T (k + c)) r)
    (hd : 0 < d) (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    (hb : 0 ≤ b) (hscan : W.ScanBound μ T b) (f : C(E → G, ℝ)) {y : ℕ → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, W.energy μ (T i \ T (i + 1)) f ≤ y i - y (i + 1)) :
    W.energy μ (T 0) f ≤ 32 * (2 * (c : ℝ) + d) * r * b * y 0 := by
  let l := ⌊r⌋₊ * (c + d) + c
  have hl : 0 < l := Nat.add_pos_left
    (Nat.mul_pos (Nat.le_floor (by simpa using hr)) (by omega)) _
  have hyt : Antitone y := antitone_nat_of_succ_le fun i ↦
    sub_nonneg.mp ((W.energy_nonneg μ _ _).trans (hy i))
  have hx : Antitone fun k ↦ W.energy μ (T k) f := fun _ _ h ↦ W.energy_mono μ (ht h) f
  have hen : ∃ n, W.energy μ (T n) f = 0 := he.imp fun _ h ↦ by simp [h]
  refine (le_of_window (c := 32 / 3 * l * b) hl (by positivity) hen
    (fun _ ↦ W.energy_nonneg μ _ _) hy0 hx hyt ?_).trans ?_
  · intro i
    have h₁ := difference_le μ hr ht hc hs (l := l) rfl i f
    have h₂ := hscan.energy_interval_le μ hb f hy i (l + l)
    rw [← Nat.add_assoc i l l, Nat.cast_add] at h₂
    linarith only [h₁, h₂]
  · have hlr : (l : ℝ) ≤ r * (2 * (c : ℝ) + d) := by
      unfold l
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hr))
        (by positivity : (0 : ℝ) ≤ c + d)]
    refine mul_le_mul_of_nonneg_right ?_ (hy0 _)
    calc 3 * (32 / 3 * l * b) ≤ 3 * (32 / 3 * (r * (2 * (c : ℝ) + d)) * b) := by gcongr
      _ = _ := by ring

/-- Under the two cut hypotheses the estimate is independent of the number of sites.
The blocks of the ordered partition are the differences of successive tails. The function
`y` is any nonnegative budget that pays the respective block energies by its decrements. -/
theorem energy_le_of_tails_of_scan (hr : 1 ≤ r) (ht : Antitone T) (he : ∃ n, T n = ∅)
    (hc : ∀ k, W.Cut (T k) (T 0 \ T k) r)
    (hd : 0 < d) (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    (hb : 0 ≤ b) (hscan : W.ScanBound μ T b) (f : C(E → G, ℝ)) {y : ℕ → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, W.energy μ (T i \ T (i + 1)) f ≤ y i - y (i + 1)) :
    W.energy μ (T 0) f ≤ 32 * d * r * b * y 0 := by
  simpa using energy_le_of_tails_of_marginal μ hr ht he (c := 0)
    (fun k ↦ (hc k).marginalCut μ) hd hs hb hscan f hy0 hy

theorem energy_le_of_tails (hr : 1 ≤ r) (ht : Antitone T) (he : ∃ n, T n = ∅)
    (hc : ∀ k, W.Cut (T k) (T 0 \ T k) r)
    (hd : 0 < d) (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    (f : C(E → G, ℝ)) {y : ℕ → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, W.energy μ (T i \ T (i + 1)) f ≤ y i - y (i + 1)) :
    W.energy μ (T 0) f ≤ 32 * d * r ^ 3 * y 0 :=
  energy_le_of_tails_of_scan μ hr ht he hc hd hs (_root_.sq_nonneg r)
    (scanBound_of_cuts μ hr ht hc) f hy0 hy |>.trans_eq (by ring)

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)] in
/-- An injective order makes the successive differences empty or singletons. -/
theorem order_budget (A : Finset E) (p : E → ℕ) (hp : Set.InjOn p A)
    (v : Finset E → ℝ) (he : v ∅ = 0) (k : ℕ) :
    let T := fun k ↦ A.filter fun e ↦ k ≤ p e
    let y := fun k ↦ ∑ e ∈ T k, v {e}
    v (T k \ T (k + 1)) ≤ y k - y (k + 1) := by
  intro T y
  have ht : Antitone T := by
    intro i j h e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, h.trans (mem_filter.mp he).2⟩
  unfold y
  rw [← sum_sdiff_eq_sub (ht (Nat.le_succ k))]
  rcases (T k \ T (k + 1)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · simp [h, he]
  have hke {a : E} (ha : a ∈ T k \ T (k + 1)) : a ∈ A ∧ p a = k := by
    simp only [T, mem_sdiff, mem_filter] at ha
    exact ⟨ha.1.1, le_antisymm (Nat.le_of_not_gt fun h ↦ ha.2 ⟨ha.1.1, h⟩) ha.1.2⟩
  have h : T k \ T (k + 1) = {e} := by
    exact eq_singleton_iff_unique_mem.mpr ⟨he, fun a ha ↦
      hp (hke ha).1 (hke he).1 ((hke ha).2.trans (hke he).2.symm)⟩
  simp [h]

/-- A scan alone suffices when the length of the entire order is bounded. -/
theorem ScanBound.energy_le_of_order {p : E → ℕ}
    (h : W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) b) (hb : 0 ≤ b)
    (hp : Set.InjOn p A) {n : ℕ} (hn : ∀ e ∈ A, p e < n) (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ 4 * n * b * ∑ e ∈ A, W.energy μ {e} f := by
  have he : (A.filter fun e ↦ n ≤ p e) = ∅ :=
    eq_empty_of_forall_notMem fun e h ↦
      (hn e (mem_filter.mp h).1).not_ge (mem_filter.mp h).2
  have h' := h.energy_interval_le μ hb f
    (y := fun k ↦ ∑ e ∈ A.filter (fun e ↦ k ≤ p e), W.energy μ {e} f)
    (order_budget A p hp (fun S ↦ W.energy μ S f) (by simp)) 0 n
  simpa [he] using h'

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)] in
theorem ordered_tails (A : Finset E) (p : E → ℕ) :
    let T := fun k ↦ A.filter fun e ↦ k ≤ p e
    Antitone T ∧ T 0 = A ∧ (∃ n, T n = ∅) ∧ ∀ k, T 0 \ T k = A.filter fun e ↦ p e < k := by
  let T := fun k ↦ A.filter fun e ↦ k ≤ p e
  have ht : Antitone T := by
    intro i j h e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, h.trans (mem_filter.mp he).2⟩
  have ht0 : T 0 = A := by simp [T]
  have he : T (A.sup p + 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he ↦ ?_
    obtain ⟨he, h⟩ := mem_filter.mp he
    exact Nat.not_succ_le_self _ (h.trans (le_sup he))
  have ht' (k : ℕ) : T 0 \ T k = A.filter fun e ↦ p e < k := by
    ext e
    simp [T]
    grind
  exact ⟨ht, ht0, ⟨_, he⟩, ht'⟩

theorem scanBound_of_ordered_cuts (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hr : 1 ≤ r)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r) :
    W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) (r ^ 2) := by
  obtain ⟨ht, _, _, he⟩ := ordered_tails A p
  exact scanBound_of_cuts μ hr ht fun k ↦ by rw [he]; exact hc k

/-- Uniform bound from a scan and a small interaction across a marginal cut
somewhere within every length-`c` stretch. -/
theorem energy_le_of_order_of_marginal (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r)
    (hc : ∀ k, W.MarginalCut μ A (A.filter fun e ↦ k ≤ p e)
      (A.filter fun e ↦ k + c ≤ p e) r)
    (hd : 0 < d)
    (hs : ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1)
    (hb : 0 ≤ b) (hscan : W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) b)
    (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ 32 * (2 * (c : ℝ) + d) * r * b * ∑ e ∈ A, W.energy μ {e} f := by
  let T := fun k ↦ A.filter fun e ↦ k ≤ p e
  obtain ⟨ht, _, he, ht'⟩ := ordered_tails A p
  let y := fun k ↦ ∑ e ∈ T k, W.energy μ {e} f
  have hy0 (k : ℕ) : 0 ≤ y k := sum_nonneg fun e _ ↦ W.energy_nonneg μ _ _
  have h := energy_le_of_tails_of_marginal μ hr ht he (c := c) (fun k ↦ by simpa using hc k)
    hd (fun k ↦ by rw [ht']; exact hs k) hb hscan f hy0
    (order_budget A p hp (fun S ↦ W.energy μ S f) (by simp))
  simpa [y, T] using h

theorem energy_le_of_order_of_scan (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r)
    (hd : 0 < d)
    (hs : ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1)
    (hb : 0 ≤ b) (hscan : W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) b)
    (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ 32 * d * r * b * ∑ e ∈ A, W.energy μ {e} f := by
  let T := fun k ↦ A.filter fun e ↦ k ≤ p e
  obtain ⟨ht, _, he, ht'⟩ := ordered_tails A p
  let y := fun k ↦ ∑ e ∈ T k, W.energy μ {e} f
  have hy0 (k : ℕ) : 0 ≤ y k := sum_nonneg fun e _ ↦ W.energy_nonneg μ _ _
  have h := energy_le_of_tails_of_scan μ hr ht he (fun k ↦ by rw [ht']; exact hc k)
    hd (fun k ↦ by rw [ht']; exact hs k) hb hscan f hy0
    (order_budget A p hp (fun S ↦ W.energy μ S f) (by simp))
  simpa [y, T] using h

/-- **Uniform heat-bath gap from a linear order.** List the sites of `A` in distinct positions
`p`, possibly with holes. Suppose the interactions across each cut have weight ratio at most
`r`, and no interaction spans more than `d` positions. The inverse gap is at most `32 d r³`,
uniformly in the volume, single-spin measures, external spins and fields. -/
theorem energy_le_of_order (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r)
    (hd : 0 < d)
    (hs : ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1)
    (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ 32 * d * r ^ 3 * ∑ e ∈ A, W.energy μ {e} f := by
  have hscan := W.scanBound_of_ordered_cuts μ A p hr hc
  exact (W.energy_le_of_order_of_scan μ A p hp hr hc hd hs (_root_.sq_nonneg r) hscan f).trans_eq
    (by ring)

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)] in
theorem interval_cuts (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hr : 1 ≤ r) {ι : Type*}
    (I : Finset ι) (j : ι → ℕ) (hj : Set.InjOn j I)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hu' : Off A u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (hs : ∀ i ∈ I, Off (A.filter fun e ↦ p e < d * j i ∨ d * j i + d < p e) (φ i))
    : (∀ k, ∃ L R : Weight E G,
        L.val = u * ∏ i ∈ I.filter (fun i ↦ d * j i + d < k), φ i ∧
        Off (A.filter fun e ↦ k ≤ p e) L.val ∧ Off (A.filter fun e ↦ p e < k) R.val ∧
        ∀ x, L.val x * R.val x ≤ W.val x ∧ W.val x ≤ r * (L.val x * R.val x)) ∧
      ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1 := by
  classical
  have hbase (k l : ℕ) : Off ((A.filter fun e ↦ k ≤ p e) ∪ (A.filter fun e ↦ p e < l)) u :=
    hu'.subset (union_subset (filter_subset _ _) (filter_subset _ _))
  have h₁ (k : ℕ) (b : ι) (h : b ∈ I) (hb : d * j b + d < k) :
      Off (A.filter fun e ↦ k ≤ p e) (φ b) := by
    refine (hs b h).subset fun e he ↦ ?_
    obtain ⟨he, hke⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, Or.inr (hb.trans_le hke)⟩
  have h₂ (k : ℕ) (b : ι) (h : b ∈ I) (hb : k ≤ d * j b) :
      Off (A.filter fun e ↦ p e < k) (φ b) := by
    refine (hs b h).subset fun e he ↦ ?_
    obtain ⟨he, hke⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, Or.inl (hke.trans_le hb)⟩
  constructor
  · intro k
    let D := I.filter fun i ↦ d * j i < k ∧ k ≤ d * j i + d
    have hstep {b c : ι} (hb : b ∈ D) (hc : c ∈ D) : j b ≤ j c := by
      obtain ⟨_, hb, _⟩ := mem_filter.mp hb
      obtain ⟨_, _, hc⟩ := mem_filter.mp hc
      by_contra! h
      have hh := Nat.mul_le_mul_left d h
      rw [Nat.mul_succ] at hh
      omega
    have hD : #D ≤ 1 := card_le_one.mpr fun b hb c hc ↦
      hj (mem_filter.mp hb).1 (mem_filter.mp hc).1 (le_antisymm (hstep hb hc) (hstep hc hb))
    have hh := cut_with_left_factor I D hD hu
      ((hu'.subset (filter_subset (fun e ↦ p e < k) A)).union
        (hu'.subset (filter_subset (fun e ↦ k ≤ p e) A))) hw hr ha hb
      (fun i ↦ d * j i + d < k) (fun i hi hl ↦
        ⟨fun h ↦ (not_lt.mpr (mem_filter.mp h).2.2) hl, h₁ k i hi hl⟩)
      (fun i hi he hn ↦ h₂ k i hi (le_of_not_gt fun h ↦
        he (mem_filter.mpr ⟨hi, h, le_of_not_gt hn⟩)))
    simpa only [pow_one] using hh
  · intro k
    rw [← pow_zero r]
    refine cut_of_product I ∅ (show #(∅ : Finset ι) ≤ 0 by simp) hu (hbase (k + d) k)
      hw hr ha hb fun i hi _ ↦ ?_
    rcases le_or_gt k (d * j i) with hk | hk
    · exact Or.inr (h₂ _ _ hi hk)
    · exact Or.inl (h₁ _ _ hi (by omega))

/-- A sufficient condition stated directly for factors. A factor numbered `j` may involve
the sites in the closed interval `[d j, d(j+1)]`. Adjacent intervals meet at a single site.
The condition allows holes, inhomogeneous couplings and arbitrary frozen spins. -/
theorem energy_le_of_intervals (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r) (hd : 0 < d) {ι : Type*}
    (I : Finset ι) (j : ι → ℕ) (hj : Set.InjOn j I)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hu' : Off A u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (hs : ∀ i ∈ I, Off (A.filter fun e ↦ p e < d * j i ∨ d * j i + d < p e) (φ i))
    (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ 32 * d * r ^ 3 * ∑ e ∈ A, W.energy μ {e} f := by
  obtain ⟨hc, hs'⟩ := W.interval_cuts A p hr I j hj hu hu' hw ha hb hs
  refine W.energy_le_of_order μ A p hp hr ?_ hd hs' f
  intro k
  obtain ⟨L, R, _, hl, hr, he⟩ := hc k
  exact Cut.symm ⟨L, R, hl, hr, he⟩


/-! ### A sharper scan when the left factors are consistent -/

/-- If the factors on the left of the cut give consistent prefix laws, the finite scan costs
only one power of the ratio. The last prefix law may differ from the Gibbs law. -/
theorem scanBound_of_prefix (hr : 0 ≤ r) (ht : Antitone T) {m : ℕ} (he : T (m + 1) = ∅)
    (L D : ℕ → Weight E G) (hd : ∀ k, Off (T 0 \ T k) (D k).val)
    (hc : ∀ k x, (L k).val x * (D k).val x ≤ W.val x ∧
      W.val x ≤ r * ((L k).val x * (D k).val x))
    (hm : ∀ k ≤ m, ∃ u : C(E → G, ℝ), Off (T 0 \ T k) u ∧
      resample μ (T k \ T (k + 1)) (L (k + 1)).val = u * (L k).val) :
    W.ScanBound μ T r := by
  intro i n f
  let A := fun k ↦ T i \ T (i + k)
  let S := fun k ↦ T (i + k) \ T (i + k + 1)
  let P (k : ℕ) := (L (min (i + k) (m + 1))).proj μ (A k)
  have hA (k : ℕ) : A k ⊆ T 0 \ T (min (i + k) (m + 1)) := by
    have hh : T (min (i + k) (m + 1)) ⊆ T (i + k) := by
      rcases le_total (i + k) (m + 1) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, he]
        exact empty_subset _
    exact sdiff_subset_sdiff (ht (Nat.zero_le i)) hh
  refine W.energy_le_interpolation μ S P ?_ ?_ f (by simp [P, A]) ((L _).proj_off μ _ _)
  · intro k _ g
    let t := min (i + k) (m + 1)
    let U : Weight E G :=
      ⟨(D t).val * (L t).val, fun x ↦ mul_pos ((D t).pos x) ((L t).pos x)⟩
    have hlow (x) : U.val x ≤ 1 * W.val x := by
      rw [one_mul]
      exact (mul_comm _ _).le.trans (hc t x).1
    have hhigh (x) : W.val x ≤ r * U.val x := by
      change _ ≤ r * ((D t).val x * (L t).val x)
      rw [mul_comm ((D t).val x)]
      exact (hc t x).2
    have hp : U.proj μ (A k) g = P k g :=
      proj_of_factor μ ((hd t).subset (hA k)) rfl _
    rw [← hp]
    refine (W.sq_le_mul μ hhigh _).trans (mul_le_mul_of_nonneg_left
      ((U.sq_proj_le μ _ _).trans ?_) hr)
    simpa only [one_mul] using U.sq_le_mul μ hlow g
  · intro k _ g hg
    have ha : A (k + 1) = A k ∪ S k :=
      (sdiff_union_sdiff_cancel (ht (by omega)) (ht (by omega))).symm
    unfold P
    rw [ha]
    by_cases hk : i + k ≤ m
    · obtain ⟨u, hu, hmul⟩ := hm (i + k) hk
      have hs : Off (A k) u := hu.subset (sdiff_subset_sdiff (ht (Nat.zero_le _)) subset_rfl)
      rw [min_eq_left (by omega : i + (k + 1) ≤ m + 1),
        min_eq_left (by omega : i + k ≤ m + 1), ← replace_end, replace_move μ _ _ _ hg,
        union_empty, replace]
      exact proj_of_factor μ hs hmul _
    · have hem : S k = ∅ := by
        have h0 := (ht (by omega : m + 1 ≤ i + k)).trans he.subset
        exact subset_empty.mp (sdiff_subset.trans h0)
      rw [min_eq_right (by omega : m + 1 ≤ i + (k + 1)),
        min_eq_right (by omega : m + 1 ≤ i + k), hem, union_empty]

/-- For factors on adjacent intervals, one power of `r` is saved if averaging a factor
over its right endpoint makes it independent of the active sites. The final factor,
which may tilt a boundary spin arbitrarily within the ratio, needs no such condition. -/
theorem scanBound_of_balanced_intervals (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r) (hd : 0 < d) {ι : Type*}
    (I : Finset ι) (j : ι → ℕ) (hj : Set.InjOn j I)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hu' : Off A u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (hs : ∀ i ∈ I, Off (A.filter fun e ↦ p e < d * j i ∨ d * j i + d < p e) (φ i))
    (hbal : ∀ i ∈ I, d * j i + d ≤ A.sup p →
      ∃ e ∈ A, p e = d * j i + d ∧ Off A (resample μ {e} (φ i))) :
    W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) r := by
  classical
  let T (k : ℕ) := A.filter fun e ↦ k ≤ p e
  have ht : Antitone T := by
    intro i j h e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, h.trans (mem_filter.mp he).2⟩
  have he : T (A.sup p + 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he ↦ ?_
    obtain ⟨he, h⟩ := mem_filter.mp he
    exact Nat.not_succ_le_self _ (h.trans (le_sup he))
  obtain ⟨hc, _⟩ := W.interval_cuts A p hr I j hj hu hu' hw ha hb hs
  choose L D hL hleft hright hcut using hc
  have hsub (k : ℕ) : T 0 \ T k ⊆ A.filter fun e ↦ p e < k := by
    intro e he
    simp only [T, mem_sdiff, mem_filter] at he
    exact mem_filter.mpr ⟨he.1.1, lt_of_not_ge fun h ↦ he.2 ⟨he.1.1, h⟩⟩
  refine scanBound_of_prefix μ (zero_le_one.trans hr) ht he L D
    (fun k ↦ (hright k).subset (hsub k)) hcut ?_
  intro k hk
  let J := I.filter (fun i ↦ d * j i + d = k)
  have hm : (L (k + 1)).val = (L k).val * ∏ i ∈ J, φ i := by
    have heq : I.filter (fun i ↦ d * j i + d < k + 1) =
        (I.filter fun i ↦ d * j i + d < k) ∪ J := by
      ext i
      simp only [J, mem_union, mem_filter]
      grind
    have hdis : Disjoint (I.filter fun i ↦ d * j i + d < k) J := by
      refine disjoint_left.mpr fun i hi hi' ↦ ?_
      exact (mem_filter.mp hi).2.ne (mem_filter.mp hi').2
    rw [hL, hL, heq, prod_union hdis, mul_assoc]
  let S := T k \ T (k + 1)
  have hS : Off S (L k).val := (hleft k).subset sdiff_subset
  refine ⟨resample μ S (∏ i ∈ J, φ i), Off.subset ?_ ((hsub k).trans (filter_subset _ _)), ?_⟩
  · rcases J.eq_empty_or_nonempty with hJ | ⟨i, hi⟩
    · rw [hJ, prod_empty, resample_fixed μ (Off.one S)]
      exact Off.one _
    obtain ⟨hi', hki⟩ := mem_filter.mp hi
    have hJ : J = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hi, fun b hb ↦ hj (mem_filter.mp hb).1 hi' (Nat.eq_of_mul_eq_mul_left hd ?_)⟩
      exact Nat.add_right_cancel ((mem_filter.mp hb).2.trans hki.symm)
    obtain ⟨e, he, hpe, ho⟩ := hbal i hi' (hki.trans_le hk)
    have hS' : S = {e} := by
      have hs' (a : E) : a ∈ S ↔ a ∈ A ∧ p a = k := by
        simp only [S, T, mem_sdiff, mem_filter]
        grind
      refine eq_singleton_iff_unique_mem.mpr ⟨(hs' e).mpr ⟨he, hpe.trans hki⟩, fun b hb ↦ ?_⟩
      exact hp ((hs' b).mp hb).1 he (((hs' b).mp hb).2.trans (hpe.trans hki).symm)
    rw [hJ, prod_singleton, hS']
    exact ho
  · rw [hm, resample_mul μ hS, mul_comm]

/-- **Quadratic inverse gap for chains with constant right-endpoint integrals.**
This condition is satisfied by plaquette weights along a dual path of Haar links. -/
theorem energy_le_of_balanced_intervals (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r) (hd : 0 < d) {ι : Type*}
    (I : Finset ι) (j : ι → ℕ) (hj : Set.InjOn j I)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hu' : Off A u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (hs : ∀ i ∈ I, Off (A.filter fun e ↦ p e < d * j i ∨ d * j i + d < p e) (φ i))
    (hbal : ∀ i ∈ I, d * j i + d ≤ A.sup p →
      ∃ e ∈ A, p e = d * j i + d ∧ Off A (resample μ {e} (φ i)))
    (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ 32 * d * r ^ 2 * ∑ e ∈ A, W.energy μ {e} f := by
  obtain ⟨hc, hs'⟩ := W.interval_cuts A p hr I j hj hu hu' hw ha hb hs
  have hscan := W.scanBound_of_balanced_intervals μ A p hp hr hd I j hj hu hu' hw ha hb hs hbal
  rw [pow_two, ← mul_assoc (32 * d : ℝ)]
  refine W.energy_le_of_order_of_scan μ A p hp hr ?_ hd hs' (zero_le_one.trans hr) hscan f
  intro k
  obtain ⟨L, R, _, hl, hr, he⟩ := hc k
  exact Cut.symm ⟨L, R, hl, hr, he⟩

end Weight
end LGT.HeatBath
