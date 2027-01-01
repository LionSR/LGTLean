/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RydbergChain.ClusterPositions

/-!
# The positions of the clusters of charges

At infinite temperature all configurations of the constrained Rydberg chain with `N` atoms have the
same weight. The source, arXiv:2505.18143v1, `main.tex`, line 140, finds numerically that the
clusters of charges are then localized: "SLIOM widths in the bulk, normalized to the system size,
scale approximately as `N^{-1/2}`", while "the normalized width of boundary charge clusters is
observed to scale almost exactly as `N^{-1}`".

Let `X_k` be the number of atoms before the cluster with the index `k = 0, 1, …`, counted from the
left end of the padded chain (`clusterStart`). This file proves, with constants independent of `N`
and `k`:

* `sum_sq_clusterStart_le`: the mean of `(X_k - k √5 φ²)²`, taken over all configurations with more
  than `k` clusters, is at most `C k`. So the width of the `k`-th cluster is at most of the order
  `√k`: bounded near the boundary, and at most of the order `√N` everywhere;
* `exists_le_sum_sq_clusterStart`: for large `N` and `1 ≤ k ≤ N / 7` the mean of `(X_k - a)²` is at
  least `c k` for every `a`. So the order `√k` is exact, and it is `√N` for `k` proportional to `N`.
  A chain has `N / (√5 φ²) = N / 5.85…` clusters on average, so that the range contains the middle
  of the chain;
* `exists_le_card_lt_clusters`: for these `k` a positive fraction of all configurations has more
  than `k` clusters.

The widths are those of the left end of a cluster, in the sense of the root mean square, while the
source uses the full width at half maximum of the distribution of the centre of a cluster.

## Method

A configuration with more than `k` clusters consists of `k` blocks, each a cluster with the vacuum
behind it, and a shorter configuration. With the weight `φ⁻¹` for each atom the blocks are
independent and identically distributed, and the number of configurations of length `T`, times
`φ^{-T}`, lies between two positive constants for `T ≥ 3`. This gives the first bound by induction
on `k`. For the lower bound the part of the distribution of `k` blocks beyond the end of the chain
is estimated with the larger weight `2 / 3` for each atom. -/

open Filter Topology Finset
open scoped goldenRatio

namespace LGT.RydbergChain

variable {N : ℕ}

/-! ### Induction over the blocks -/

theorem goldenRatio_gt : 1.617 < φ := by
  have : (2.234 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [Real.goldenRatio]
  norm_num at this ⊢
  linarith

/-- The factor between the weights `2 / 3` and `φ⁻¹` of an atom. -/
noncomputable def tilt : ℝ := 2 / 3 * φ

theorem lt_tilt : 1.078 < tilt := by
  have := goldenRatio_gt
  rw [tilt]
  linarith

theorem golden_inv_mul_tilt : φ⁻¹ * tilt = 2 / 3 := by
  have := Real.goldenRatio_ne_zero
  rw [tilt]
  field_simp

/-- A sum over a set outside of which the terms are not positive is at least the sum over all. -/
theorem le_sum_of_hasSum {ι : Type*} {g : ι → ℝ} {S : ℝ} (hg : HasSum g S) (s : Finset ι)
    (h : ∀ i ∉ s, g i ≤ 0) : S ≤ ∑ i ∈ s, g i := by
  classical
  have h1 : HasSum (fun i ↦ if i ∈ s then g i else 0) (∑ i ∈ s, if i ∈ s then g i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by simp [hi]
  rw [sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]] at h1
  refine hasSum_le (fun i ↦ ?_) hg h1
  split_ifs with hi
  · exact le_rfl
  · exact h i hi

/-- The bounds by induction over the blocks. The function `f a` of the position is moved by a block
of length `ℓ` to `f (a - ℓ)`; `U k a` is its mean over `k` independent blocks, and `V k a` the mean
with the additional factor `tilt` for each atom. -/
theorem bounds_of_recursion {f : ℝ → ℕ → ℝ} (hf : ∀ a n, 0 ≤ f a n)
    (hshift : ∀ a l n, f a (l + n) = f (a - l) n) {U V : ℕ → ℝ → ℝ}
    (hU0 : ∀ a, U 0 a = f a 0) (hV0 : ∀ a, V 0 a = f a 0)
    (hU : ∀ k a, HasSum (fun p ↦ φ⁻¹ ^ blockLength p * U k (a - blockLength p)) (U (k + 1) a))
    (hV : ∀ k a, HasSum (fun p ↦ (2 / 3 : ℝ) ^ blockLength p * V k (a - blockLength p))
      (V (k + 1) a)) (k T : ℕ) (a : ℝ) :
    φ⁻¹ ^ T * ∑ l ∈ longRunLists k T, f a (clusterStart l k) ≤ U k a ∧
      φ⁻¹ ^ 5 * (U k a - tilt ^ 2 / tilt ^ T * V k a) ≤
        φ⁻¹ ^ T * ∑ l ∈ longRunLists k T, f a (clusterStart l k) := by
  have hx := golden_inv_pos
  have ht : 1 < tilt := by linarith [lt_tilt]
  have ht0 : 0 < tilt := by linarith
  have hUV (k : ℕ) : ∀ a, 0 ≤ U k a ∧ U k a ≤ V k a := by
    induction k with
    | zero => exact fun a ↦ by rw [hU0, hV0]; exact ⟨hf a 0, le_rfl⟩
    | succ k ih =>
      refine fun a ↦ ⟨(hU k a).nonneg fun p ↦ mul_nonneg (by positivity) (ih _).1,
        hasSum_le (fun p ↦ ?_) (hU k a) (hV k a)⟩
      rw [← golden_inv_mul_tilt, mul_pow]
      have h1 : 1 ≤ tilt ^ blockLength p := one_le_pow₀ ht.le
      have h2 := ih (a - blockLength p)
      have h3 : φ⁻¹ ^ blockLength p ≤ φ⁻¹ ^ blockLength p * tilt ^ blockLength p :=
        le_mul_of_one_le_right (by positivity) h1
      exact mul_le_mul h3 h2.2 h2.1 (by positivity)
  induction k generalizing T a with
  | zero =>
    have e : ∑ l ∈ longRunLists 0 T, f a (clusterStart l 0) = (runLists T).card * f a 0 := by
      rw [longRunLists_zero, sum_congr rfl fun l hl ↦ by rw [clusterStart_zero hl], sum_const,
        nsmul_eq_mul]
    rw [e, hU0, hV0, ← mul_assoc]
    refine ⟨mul_le_of_le_one_left (hf a 0) (mul_card_runLists_le T), ?_⟩
    rw [← one_sub_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hf a 0)
    rcases lt_or_ge T 3 with h | h
    · have : 1 ≤ tilt ^ 2 / tilt ^ T := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ ht.le (by omega)
      have h0 : 0 ≤ φ⁻¹ ^ T * ((runLists T).card : ℝ) := by positivity
      refine le_trans ?_ h0
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    · refine le_trans ?_ (le_mul_card_runLists h)
      have : 0 ≤ tilt ^ 2 / tilt ^ T := by positivity
      exact mul_le_of_le_one_right (by positivity) (by linarith)
  | succ k ih =>
    rw [sum_longRunLists_succ, mul_sum]
    simp only [hshift]
    have hin (p : ℕ × ℕ) (hp : blockLength p ≤ T) (S : ℝ) :
        φ⁻¹ ^ T * S = φ⁻¹ ^ blockLength p * (φ⁻¹ ^ (T - blockLength p) * S) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hp]
    have hout (p : ℕ × ℕ) (hp : T < blockLength p) : longRunLists k (T - blockLength p) = ∅ := by
      rw [longRunLists, runLists_eq_empty (by omega), filter_empty]
    constructor
    · refine sum_le_hasSum _ (fun p _ ↦ ?_) (hU k a) |>.trans' (sum_le_sum fun p _ ↦ ?_)
      · exact mul_nonneg (by positivity) (hUV k _).1
      · rcases le_or_gt (blockLength p) T with hp | hp
        · rw [hin p hp]
          exact mul_le_mul_of_nonneg_left (ih _ _).1 (by positivity)
        · rw [hout p hp, sum_empty, mul_zero]
          exact mul_nonneg (by positivity) (hUV k _).1
    · have hs := ((hU k a).sub ((hV k a).mul_left (tilt ^ 2 / tilt ^ T))).mul_left (φ⁻¹ ^ 5)
      have hterm (p : ℕ × ℕ) : φ⁻¹ ^ 5 * (φ⁻¹ ^ blockLength p * U k (a - blockLength p) -
          tilt ^ 2 / tilt ^ T * ((2 / 3 : ℝ) ^ blockLength p * V k (a - blockLength p))) =
          φ⁻¹ ^ blockLength p * (φ⁻¹ ^ 5 * (U k (a - blockLength p) -
            tilt ^ 2 * tilt ^ blockLength p / tilt ^ T * V k (a - blockLength p))) := by
        rw [← golden_inv_mul_tilt, mul_pow]
        ring
      have hneg (p : ℕ × ℕ) (hp : T ≤ blockLength p) :
          φ⁻¹ ^ blockLength p * (φ⁻¹ ^ 5 * (U k (a - blockLength p) -
            tilt ^ 2 * tilt ^ blockLength p / tilt ^ T * V k (a - blockLength p))) ≤ 0 := by
        have h1 : 1 ≤ tilt ^ 2 * tilt ^ blockLength p / tilt ^ T := by
          rw [one_le_div (by positivity), ← pow_add]
          exact pow_le_pow_right₀ ht.le (by omega)
        have h2 := hUV k (a - blockLength p)
        have h3 : V k (a - blockLength p) ≤
            tilt ^ 2 * tilt ^ blockLength p / tilt ^ T * V k (a - blockLength p) :=
          le_mul_of_one_le_left (h2.1.trans h2.2) h1
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      refine (le_sum_of_hasSum hs (range T ×ˢ range T) fun p hp ↦ ?_).trans
        (sum_le_sum fun p _ ↦ ?_)
      · rw [hterm]
        refine hneg p ?_
        simp only [mem_product, mem_range] at hp
        unfold blockLength
        omega
      · rw [hterm]
        rcases le_or_gt (blockLength p) T with hp | hp
        · rw [hin p hp]
          refine mul_le_mul_of_nonneg_left ((ih (T - blockLength p) _).2.trans' (le_of_eq ?_))
            (by positivity)
          congr 3
          rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hp]
        · rw [hout p hp, sum_empty, mul_zero]
          exact hneg p hp.le

/-! ### The second moment and the number of configurations -/

/-- The second moment about `a` of the total length of `k` blocks, with the weight `r` for each
atom. -/
noncomputable def secondMoment (r : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  blockMass r ^ k * (k * blockVar r + (k * blockMean r - a) ^ 2)

theorem hasSum_secondMoment {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : ℕ) (a : ℝ) :
    HasSum (fun p ↦ r ^ blockLength p * secondMoment r k (a - blockLength p))
      (secondMoment r (k + 1) a) := by
  convert (hasSum_block h0 h1 (k * blockVar r) (a - k * blockMean r)).mul_left
    (blockMass r ^ k) using 1
  · ext p
    simp only [secondMoment, blockLength]
    ring
  · simp only [secondMoment]
    push_cast
    ring

/-- The upper and the lower bound for the second moment of the position of a cluster. -/
theorem sum_sq_bounds (k T : ℕ) (a : ℝ) :
    φ⁻¹ ^ T * ∑ l ∈ longRunLists k T, ((clusterStart l k : ℝ) - a) ^ 2 ≤ secondMoment φ⁻¹ k a ∧
      φ⁻¹ ^ 5 * (secondMoment φ⁻¹ k a - tilt ^ 2 / tilt ^ T * secondMoment (2 / 3) k a) ≤
        φ⁻¹ ^ T * ∑ l ∈ longRunLists k T, ((clusterStart l k : ℝ) - a) ^ 2 :=
  bounds_of_recursion (f := fun a n ↦ ((n : ℝ) - a) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (fun a l n ↦ by push_cast; ring) (fun a ↦ by simp [secondMoment])
    (fun a ↦ by simp [secondMoment])
    (hasSum_secondMoment golden_inv_pos golden_inv_lt_one)
    (hasSum_secondMoment (by norm_num) (by norm_num)) k T a

theorem card_bound (k T : ℕ) :
    φ⁻¹ ^ 5 * (1 - tilt ^ 2 / tilt ^ T * blockMass (2 / 3) ^ k) ≤
      φ⁻¹ ^ T * (longRunLists k T).card := by
  have hm {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : ℕ) (_ : ℝ) :
      HasSum (fun p ↦ r ^ blockLength p * blockMass r ^ k) (blockMass r ^ (k + 1)) := by
    rw [pow_succ']
    exact (hasSum_block_mass h0 h1).mul_right _
  have h := (bounds_of_recursion (f := fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
    (U := fun k _ ↦ blockMass φ⁻¹ ^ k) (V := fun k _ ↦ blockMass (2 / 3) ^ k) (fun _ ↦ pow_zero _)
    (fun _ ↦ pow_zero _) (hm golden_inv_pos golden_inv_lt_one)
    (hm (by norm_num) (by norm_num)) k T 0).2
  simp only [blockMass_golden, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-! ### The theorems for the configurations -/

instance : DecidablePred (IsBlockaded (N := N)) := fun s ↦
  inferInstanceAs (Decidable (∀ i j : Fin N, (j : ℕ) = i + 1 → ¬(s i = true ∧ s j = true)))

/-- The number of clusters of charges of a configuration. -/
noncomputable def Config.clusters (c : Config N) : ℕ := c.pattern.length

/-- The number of atoms before the cluster with the index `k` of a configuration, in the padded
chain. -/
noncomputable def Config.clusterStart (c : Config N) (k : ℕ) : ℕ :=
  RydbergChain.clusterStart (runs c) k

theorem sum_config (N k : ℕ) (f : ℕ → ℝ) :
    ∑ c : Config N with k < c.clusters, f (c.clusterStart k) =
      ∑ l ∈ longRunLists k (N + 5), f (clusterStart l k) := by
  have himg : longRunLists k (N + 5) =
      ({c : Config N | k < c.clusters} : Finset _).map ⟨runs, runs_injective⟩ := by
    ext l
    have h := Set.ext_iff.1 (image_runs_univ N) l
    simp only [longRunLists, Finset.mem_filter (s := runLists (N + 5)), Finset.mem_map,
      Function.Embedding.coeFn_mk,
      ← Finset.mem_coe (s := runLists (N + 5)), ← h, Set.image_univ, Set.mem_range,
      Config.clusters, Config.pattern]
    constructor
    · rintro ⟨⟨c, rfl⟩, hc⟩
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, (Finset.mem_filter.1 hc).2⟩
  rw [himg, sum_map]
  rfl

theorem golden_mul_card_bounds (N : ℕ) :
    φ⁻¹ ^ 5 ≤ φ⁻¹ ^ (N + 5) * Nat.card (Config N) ∧
      φ⁻¹ ^ (N + 5) * Nat.card (Config N) ≤ 1 := by
  rw [card_config, ← card_runLists]
  exact ⟨le_mul_card_runLists (by omega), mul_card_runLists_le _⟩

/-- **Localization of the clusters, upper bound.** Over all configurations of `N` atoms with more
than `k` clusters, the mean square distance of the cluster `k` from the site `k √5 φ²` is at most a
constant times `k`, with a constant that depends neither on `N` nor on `k`. -/
theorem sum_sq_clusterStart_le (N k : ℕ) :
    ∑ c : Config N with k < c.clusters, ((c.clusterStart k : ℝ) - k * (√5 * φ ^ 2)) ^ 2 ≤
      φ ^ 5 * (6 + √5) * k * Nat.card (Config N) := by
  rw [sum_config N k fun n ↦ ((n : ℝ) - k * (√5 * φ ^ 2)) ^ 2]
  have h := (sum_sq_bounds k (N + 5) (k * (√5 * φ ^ 2))).1
  rw [secondMoment, blockMass_golden, blockMean_golden, blockVar_golden, one_pow, one_mul,
    sub_self, zero_pow two_ne_zero, add_zero] at h
  have hc := (golden_mul_card_bounds N).1
  have hx := golden_inv_pos
  have h5 := golden_inv_mul 5
  have hφ := Real.goldenRatio_pos
  have hD : 1 ≤ φ ^ 5 * (φ⁻¹ ^ (N + 5) * Nat.card (Config N)) := by
    rw [← h5, mul_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine le_of_mul_le_mul_left ?_ (pow_pos hx (N + 5))
  calc _ ≤ (k : ℝ) * (6 + √5) := h
    _ ≤ (k : ℝ) * (6 + √5) * (φ ^ 5 * (φ⁻¹ ^ (N + 5) * Nat.card (Config N))) :=
      le_mul_of_one_le_right (by positivity) hD
    _ = _ := by ring

theorem blockMass_two_thirds : blockMass (2 / 3) = 8 / 5 := by norm_num [blockMass]

/-- The error from the end of the chain is exponentially small for `7 k ≤ N`. -/
theorem tail_le {N k : ℕ} (hk : 7 * k ≤ N) :
    tilt ^ 2 / tilt ^ (N + 5) * blockMass (2 / 3) ^ k ≤ (1.07 / 1.078) ^ N := by
  have ht := lt_tilt
  have ht0 : 0 < tilt := by linarith
  rw [blockMass_two_thirds]
  have h1 : ((8 : ℝ) / 5) ^ k ≤ 1.07 ^ N :=
    calc ((8 : ℝ) / 5) ^ k ≤ (1.07 ^ 7) ^ k := by gcongr; norm_num
      _ = 1.07 ^ (7 * k) := (pow_mul _ _ _).symm
      _ ≤ 1.07 ^ N := pow_le_pow_right₀ (by norm_num) hk
  have h2 : tilt ^ 2 / tilt ^ (N + 5) ≤ 1 / 1.078 ^ N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show N + 5 = 2 + (N + 3) by ring, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (1.078 : ℝ) ^ N ≤ tilt ^ N := by gcongr
      _ ≤ tilt ^ (N + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  calc _ ≤ 1 / 1.078 ^ N * (1.07 : ℝ) ^ N := by gcongr
    _ = _ := by rw [div_pow]; ring

/-- For large `N` and `k ≤ N / 7`, a positive fraction of all configurations has more than `k`
clusters. -/
theorem exists_le_card_lt_clusters :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 7 * k ≤ N →
      c * Nat.card (Config N) ≤ #{c : Config N | k < c.clusters} := by
  have hx := golden_inv_pos
  refine ⟨φ⁻¹ ^ 5 / 2, by positivity, ?_⟩
  have hlim : Tendsto (fun N : ℕ ↦ (1.07 / 1.078 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hlim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with N hN k hk
  have h := card_bound k (N + 5)
  have hs := sum_config N k fun _ ↦ 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at hs
  rw [hs]
  have ht := tail_le hk
  have hD := (golden_mul_card_bounds N).2
  refine le_of_mul_le_mul_left ?_ (pow_pos hx (N + 5))
  calc φ⁻¹ ^ (N + 5) * (φ⁻¹ ^ 5 / 2 * Nat.card (Config N))
      = φ⁻¹ ^ 5 / 2 * (φ⁻¹ ^ (N + 5) * Nat.card (Config N)) := by ring
    _ ≤ φ⁻¹ ^ 5 / 2 * 1 := by gcongr
    _ = φ⁻¹ ^ 5 * (1 - 1 / 2) := by ring
    _ ≤ φ⁻¹ ^ 5 * (1 - tilt ^ 2 / tilt ^ (N + 5) * blockMass (2 / 3) ^ k) := by
      gcongr; exact ht.trans hN
    _ ≤ _ := h

/-- **Localization of the clusters, lower bound.** For large `N` and `1 ≤ k ≤ N / 7`, the mean
square distance of the cluster `k` from any point `a`, over all configurations with more than `k`
clusters, is at least a constant times `k`. In particular the width of a cluster in the bulk, with
`k` proportional to `N`, is exactly of the order `√N`. -/
theorem exists_le_sum_sq_clusterStart :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 7 * k ≤ N → ∀ a : ℝ,
      c * k * Nat.card (Config N) ≤
        ∑ c : Config N with k < c.clusters, ((c.clusterStart k : ℝ) - a) ^ 2 := by
  have hx := golden_inv_pos
  refine ⟨φ⁻¹ ^ 5, by positivity, ?_⟩
  set ρ : ℝ := 1.07 / 1.078
  set v := blockVar (2 / 3)
  set m := blockMean (2 / 3)
  set μ := blockMean φ⁻¹
  have hv : 0 ≤ v := by norm_num [v, blockVar]
  have h1 : Tendsto (fun N : ℕ ↦ ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [ρ]) (by norm_num [ρ])
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ρ ^ N) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num [ρ]) (by norm_num [ρ])
  have h3 : Tendsto (fun N : ℕ ↦ ρ ^ N * v + 2 * (m - μ) ^ 2 * (N * ρ ^ N)) atTop (𝓝 0) := by
    simpa using (h1.mul_const v).add (h2.const_mul (2 * (m - μ) ^ 2))
  filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    h3.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with N hN hN' k hk a
  rw [sum_config N k fun n ↦ ((n : ℝ) - a) ^ 2]
  have h := (sum_sq_bounds k (N + 5) a).2
  have ht := tail_le hk
  have hD := (golden_mul_card_bounds N).2
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
  have hρ : 0 ≤ ρ ^ N := by positivity
  have hmain : (k : ℝ) ≤ secondMoment φ⁻¹ k a -
      tilt ^ 2 / tilt ^ (N + 5) * secondMoment (2 / 3) k a := by
    have e : secondMoment φ⁻¹ k a = k * (6 + √5) + (k * μ - a) ^ 2 := by
      rw [secondMoment, blockMass_golden, blockVar_golden, one_pow, one_mul]
    have h4 : tilt ^ 2 / tilt ^ (N + 5) * secondMoment (2 / 3) k a ≤
        ρ ^ N * (k * v + (k * m - a) ^ 2) := by
      rw [secondMoment, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    have h5 : (k * m - a) ^ 2 ≤ 2 * (k * μ - a) ^ 2 + 2 * (m - μ) ^ 2 * (k * N) := by
      have h6 : (k : ℝ) * k ≤ k * N := by gcongr
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * (m - μ) ^ 2 by positivity)
      nlinarith [sq_nonneg ((k * μ - a) - k * (m - μ))]
    have h8 := mul_le_mul_of_nonneg_left h5 hρ
    have h9 := mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg (α := ℝ) k)
    have h10 := mul_le_mul_of_nonneg_right hN (sq_nonneg (k * μ - a))
    have h11 : 0 ≤ (k : ℝ) * √5 := by positivity
    have h12 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [e]
    clear_value ρ v m μ
    linear_combination h4 + h8 + h9 + 2 * h10 + h11 + 4 * h12
  refine le_of_mul_le_mul_left ?_ (pow_pos hx (N + 5))
  calc φ⁻¹ ^ (N + 5) * (φ⁻¹ ^ 5 * k * Nat.card (Config N))
      = φ⁻¹ ^ 5 * k * (φ⁻¹ ^ (N + 5) * Nat.card (Config N)) := by ring
    _ ≤ φ⁻¹ ^ 5 * k * 1 := by gcongr
    _ = φ⁻¹ ^ 5 * k := mul_one _
    _ ≤ φ⁻¹ ^ 5 * (secondMoment φ⁻¹ k a -
        tilt ^ 2 / tilt ^ (N + 5) * secondMoment (2 / 3) k a) := by gcongr
    _ ≤ _ := h

end LGT.RydbergChain
