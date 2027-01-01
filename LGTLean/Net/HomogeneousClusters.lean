/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterDerivative

/-!
# Random clusters on a homogeneous finite graph with a distance

A finite set `V` of vertices with a distance `ρ`, bonds `e` with the ends `S e`, a finite abelian
group `G` and the random clusters `LGT.RandomCluster.weight` of the spins `V → G` that are equal at
the ends of the open bonds. For the group of order `q` these are the random clusters of the Potts
model with `q` colours. Let `far x n` be the set of the vertices with a distance of at least `n`
from `x`, and

`radiusProb a n x` the probability that `x` is joined to `far x n`, for spins that are equal to each
other on `far x (2n)` (a wired boundary).

* `LGT.HomogeneousClusters.radiusProb_antitone`: it decreases with `n`.
* `LGT.HomogeneousClusters.mean_touch_le`: with the wired boundary at the distance `2n` from `x₀`,
  the probability that a vertex `x` is joined to the shell of the vertices with a distance between
  `k` and `k + 1` from `x₀` is at most `radiusProb` for a radius of about `|k - ρ(x₀, x)|`.
* `LGT.HomogeneousClusters.exists_deriv_radiusProb_ge`: **if `radiusProb a n x = θ n` does not
  depend on `x`, the ends of a bond have at most the distance one, and the odds of all bonds
  increase with `a_e'/a_e ≥ c`, then `θ_n' ≥ (c/18) (n / Σ_{k<n} θ_k) θ_n (1 - θ_n)`.**

The distance has real values, and the constant does not contain the number of the vertices in a
ball. So the unit of the distance can be a block of many small steps in one direction, as for the
quantum Potts model with small time steps; what is needed is that the graph is homogeneous under
single steps. This is the proof of Theorem `thm:RCM` of H. Duminil-Copin, A. Raoufi, V. Tassion,
arXiv:1705.03104v2, in this setting.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HomogeneousClusters

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Type*) [CommGroup G] [Finite G] (S : E → Finset V) (ρ : V → V → ℝ)

/-- The spins that are equal to each other on `B`. -/
def constOn (B : Finset V) : Subgroup (V → G) where
  carrier := {g | ∀ u ∈ B, ∀ v ∈ B, g u = g v}
  one_mem' _ _ _ _ := rfl
  mul_mem' h h' u hu v hv := congrArg₂ (· * ·) (h u hu v hv) (h' u hu v hv)
  inv_mem' h u hu v hv := congrArg (·⁻¹) (h u hu v hv)

theorem constOn_anti {B B' : Finset V} (h : B ⊆ B') : constOn G B' ≤ constOn G B :=
  fun _ hg u hu v hv ↦ hg u (h hu) v (h hv)

/-- **The random clusters** with a wired set `B`. -/
def clusterWeight (a : E → ℝ) (B : Finset V) : Finset E → ℝ :=
  weight (fun e ↦ constOn G (S e)) a (constOn G B)

open scoped Classical in
/-- The vertices with a distance of at least `n` from `x`. -/
def far (x : V) (n : ℕ) : Finset V := univ.filter fun y ↦ (n : ℝ) ≤ ρ x y

open scoped Classical in
/-- The vertices with a distance between `k` and `k + 1` from `x`. -/
def shell (x : V) (k : ℕ) : Finset V := univ.filter fun y ↦ (k : ℝ) ≤ ρ x y ∧ ρ x y < k + 1

open scoped Classical in
/-- **The probability that `x` is joined to the distance `n`**, with a wired boundary at the
distance `2n`. -/
def radiusProb (a : E → ℝ) (n : ℕ) (x : V) : ℝ :=
  mean (clusterWeight G S a (far ρ x (2 * n))) fun O ↦ if Reach S O (far ρ x n) x then 1 else 0

variable {G S ρ} {a : E → ℝ}

theorem mem_far {x y : V} {n : ℕ} : y ∈ far ρ x n ↔ (n : ℝ) ≤ ρ x y := by simp [far]

theorem mem_shell {x y : V} {k : ℕ} : y ∈ shell ρ x k ↔ (k : ℝ) ≤ ρ x y ∧ ρ x y < k + 1 := by
  simp [shell]

theorem clusterWeight_pos (ha : ∀ e, 0 < a e) (B : Finset V) (O : Finset E) :
    0 < clusterWeight G S a B O := weight_pos ha O

/-- **A larger wired set** makes means of increasing functions larger. -/
theorem mean_le_mean (ha : ∀ e, 0 < a e) {B B' : Finset V} (h : B ⊆ B') {f : Finset E → ℝ}
    (h0 : ∀ O, 0 ≤ f O) (hf : Monotone f) :
    mean (clusterWeight G S a B) f ≤ mean (clusterWeight G S a B') f := by
  have h1 := sum_mul_weight_mul_le (K := fun e ↦ constOn G (S e)) (fun e ↦ (ha e).le)
    (constOn_anti G h) h0 hf
  rw [mean, mean, div_le_div_iff₀ (sum_pos (fun O _ ↦ clusterWeight_pos ha B O) univ_nonempty)
    (sum_pos (fun O _ ↦ clusterWeight_pos ha B' O) univ_nonempty)]
  simp only [clusterWeight]
  linarith

theorem Reach.mono_start {O : Finset E} {b b' : Finset V} (h : b ⊆ b') {v : V}
    (hv : Reach S O b v) : Reach S O b' v := by
  induction hv with
  | start hv => exact .start (h hv)
  | step _ he hu hv ih => exact .step ih he hu hv

open scoped Classical in
theorem monotone_reach (b : Finset V) (x : V) :
    Monotone fun O : Finset E ↦ if Reach S O b x then (1 : ℝ) else 0 := fun O O' h ↦ by
  beta_reduce
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h1.mono h)).elim, zero_le_one, le_rfl]

open scoped Classical in
theorem reach_nonneg (b : Finset V) (x : V) (O : Finset E) :
    (0 : ℝ) ≤ if Reach S O b x then 1 else 0 := by split_ifs <;> norm_num

theorem far_anti (x : V) {k n : ℕ} (h : k ≤ n) : far ρ x n ⊆ far ρ x k := fun _ hy ↦
  mem_far.2 ((Nat.cast_le.2 h).trans (mem_far.1 hy))

open scoped Classical in
/-- **The probability decreases with the distance.** -/
theorem radiusProb_antitone (ha : ∀ e, 0 < a e) (x : V) :
    Antitone fun n ↦ radiusProb G S ρ a n x := fun k n h ↦ by
  refine (mean_mono (clusterWeight_pos ha _) fun O ↦ ?_).trans
    (mean_le_mean ha (far_anti x (Nat.mul_le_mul_left 2 h)) (reach_nonneg _ _)
      (monotone_reach _ _))
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (Reach.mono_start (far_anti x h) h1)).elim, zero_le_one, le_rfl]

theorem radiusProb_mem_Icc (ha : ∀ e, 0 < a e) (n : ℕ) (x : V) :
    radiusProb G S ρ a n x ∈ Set.Icc 0 1 := by
  classical
  exact mean_mem_Icc (clusterWeight_pos ha _) (reach_nonneg _ _) fun O ↦ by
    split_ifs <;> norm_num

theorem radiusProb_zero (ha : ∀ e, 0 < a e) (hρ : ∀ x, 0 ≤ ρ x x) (x : V) :
    radiusProb G S ρ a 0 x = 1 := by
  classical
  have h1 : ∀ O : Finset E, Reach S O (far ρ x 0) x := fun O ↦
    .start (mem_far.2 (by simpa using hρ x))
  rw [radiusProb, ← cond_empty]
  simp only [h1, ite_true]
  exact cond_const (clusterWeight_pos ha _) (subset_refl ∅) 1

/-! ### One vertex and one shell -/

section

variable (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
include hsymm htri

open scoped Classical in
/-- **A vertex and a shell.** Let `x` have the distance `r` from `x₀`, and let `j` be a number with
`j ≤ k - r` or `j ≤ r - k - 1` or `j = 0`, and `2j + r ≤ 2n`. -/
theorem mean_touch_le (ha : ∀ e, 0 < a e) {x₀ x : V} {n k j : ℕ}
    (hj : (j : ℝ) ≤ k - ρ x₀ x ∨ (j : ℝ) ≤ ρ x₀ x - k - 1 ∨ j = 0)
    (hρ0 : ∀ y, 0 ≤ ρ x y) (hjn : 2 * j + ρ x₀ x ≤ 2 * n) :
    mean (clusterWeight G S a (far ρ x₀ (2 * n)))
      (fun O ↦ if Reach S O (shell ρ x₀ k) x then 1 else 0) ≤ radiusProb G S ρ a j x := by
  have h1 : shell ρ x₀ k ⊆ far ρ x j := fun y hy ↦ by
    obtain ⟨h2, h3⟩ := mem_shell.1 hy
    rw [mem_far]
    have h4 := htri x₀ x y
    have h5 := htri x₀ y x
    rw [hsymm y x] at h5
    rcases hj with h | h | rfl
    · linarith
    · linarith
    · simpa using hρ0 y
  have h2 : far ρ x₀ (2 * n) ⊆ far ρ x (2 * j) := fun y hy ↦ by
    have h3 := mem_far.1 hy
    rw [mem_far]
    push_cast at h3 ⊢
    linarith [htri x₀ x y]
  refine (mean_mono (clusterWeight_pos ha _) fun O ↦ ?_).trans
    (mean_le_mean ha h2 (reach_nonneg _ _) (monotone_reach _ _))
  split_ifs with h3 h4
  exacts [le_rfl, (h4 (Reach.mono_start h1 h3)).elim, zero_le_one, le_rfl]

end

/-! ### The sum over the shells -/

/-- **The sum over the shells**, for a decreasing sequence. -/
theorem sum_shells_le {θ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ θ n) (hθ : Antitone θ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℕ} (hs : s ≤ n) :
    ∑ k ∈ Icc 1 n, θ (min ((k - s - 1) + (s - k - 1)) ((n - 1) / 2)) ≤ 9 * ∑ k ∈ range n, θ k := by
  set h := (n - 1) / 2 with hh
  set g : ℕ → ℝ := fun j ↦ θ (min j h) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ h0 _
  have hganti : Antitone g := fun i j hij ↦ hθ (min_le_min_right h hij)
  -- three times each radius
  have h1 : ∑ k ∈ Icc 1 n, g ((k - s - 1) + (s - k - 1)) ≤ 3 * ∑ j ∈ range n, g j := by
    have h2 : ∀ k ∈ Icc 1 n, g ((k - s - 1) + (s - k - 1)) ≤
        (if s < k then g (k - s - 1) else 0) + (if k < s then g (s - k - 1) else 0) +
          if k = s then g 0 else 0 := fun k _ ↦ by
      rcases lt_trichotomy k s with h3 | h3 | h3
      · rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_right (by omega), zero_add, add_zero]
        exact hganti (by omega)
      · subst h3
        simp
      · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
        exact hganti (by omega)
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have h3 : ∑ k ∈ Icc 1 n, (if s < k then g (k - s - 1) else 0) ≤ ∑ j ∈ range n, g j := by
      rw [← sum_filter]
      refine (sum_nbij' (t := range (n - s)) (g := g) (fun k ↦ k - s - 1) (fun j ↦ j + s + 1)
        ?_ ?_ ?_ ?_ fun _ _ ↦ rfl).le.trans
          (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le n s)) fun j _ _ ↦ hg0 j)
      all_goals intro k hk; simp only [mem_filter, mem_Icc, mem_range] at hk ⊢; omega
    have h4 : ∑ k ∈ Icc 1 n, (if k < s then g (s - k - 1) else 0) ≤ ∑ j ∈ range n, g j := by
      rw [← sum_filter]
      refine (sum_nbij' (t := range (s - 1)) (g := g) (fun k ↦ s - k - 1) (fun j ↦ s - j - 1)
        ?_ ?_ ?_ ?_ fun _ _ ↦ rfl).le.trans
          (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ ↦ hg0 j)
      all_goals intro k hk; simp only [mem_filter, mem_Icc, mem_range] at hk ⊢; omega
    have h5 : ∑ k ∈ Icc 1 n, (if k = s then g 0 else 0) ≤ ∑ j ∈ range n, g j := by
      have h6 := single_le_sum (f := g) (fun j _ ↦ hg0 j) (mem_range.2 hn)
      rw [sum_ite_eq']
      split_ifs
      exacts [h6, sum_nonneg fun j _ ↦ hg0 j]
    linarith
  -- the radii above `h`
  have h2 : ∑ j ∈ range n, g j ≤ 3 * ∑ j ∈ range n, θ j := by
    have hsub : ∑ j ∈ range (h + 1), θ j ≤ ∑ j ∈ range n, θ j :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ ↦ h0 j
    have h3 : ((h : ℝ) + 1) * θ h ≤ ∑ j ∈ range (h + 1), θ j := by
      have h4 := card_nsmul_le_sum (range (h + 1)) θ (θ h) fun j hj ↦
        hθ (Nat.lt_succ_iff.1 (mem_range.1 hj))
      rw [card_range, nsmul_eq_mul] at h4
      push_cast at h4
      exact h4
    have h5 : ∀ j ∈ range n, g j ≤ θ j + θ h := fun j _ ↦ by
      rcases le_total j h with h6 | h6
      · simp only [hg, min_eq_left h6]
        linarith [h0 h]
      · simp only [hg, min_eq_right h6]
        linarith [h0 j]
    have h6 : (n : ℝ) ≤ 2 * (h + 1) := by
      have : n ≤ 2 * (h + 1) := by omega
      exact_mod_cast this
    refine (sum_le_sum h5).trans ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right h6 (h0 h)
    linarith
  exact h1.trans (by linarith)

/-! ### The differential inequality -/

open scoped Classical in
/-- **The differential inequality on a homogeneous graph.** See the module docstring. -/
theorem exists_deriv_radiusProb_ge {a : E → ℝ → ℝ} {a' : E → ℝ} {t c : ℝ} (ha : ∀ e, 0 < a e t)
    (hd : ∀ e, HasDerivAt (a e) (a' e) t) (hc : 0 ≤ c) (hac : ∀ e, c ≤ a' e / a e t)
    (hself : ∀ x, ρ x x = 0) (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hS : ∀ e, ∀ u ∈ S e, ∀ v ∈ S e, ρ u v ≤ 1)
    (hcard : ∀ e, (S e).card ≤ 2) {θ : ℕ → ℝ}
    (hθ : ∀ n x, radiusProb G S ρ (fun e ↦ a e t) n x = θ n) (x₀ : V) {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ' : ℝ, HasDerivAt (fun s ↦ radiusProb G S ρ (fun e ↦ a e s) n x₀) θ' t ∧
      c / 18 * (n / ∑ k ∈ range n, θ k) * (θ n * (1 - θ n)) ≤ θ' := by
  have hρ0 : ∀ x y, 0 ≤ ρ x y := fun x y ↦ by
    have := htri x y x
    rw [hself, hsymm y x] at this
    linarith
  have hθ0 : ∀ n, 0 ≤ θ n := fun n ↦ hθ n x₀ ▸ (radiusProb_mem_Icc ha n x₀).1
  have hθanti : Antitone θ := fun k n h ↦ by
    rw [← hθ n x₀, ← hθ k x₀]
    exact radiusProb_antitone ha x₀ h
  have hθ1 : θ 0 = 1 := by rw [← hθ 0 x₀, radiusProb_zero ha fun x ↦ (hself x).ge]
  have hsum0 : 0 < ∑ k ∈ range n, θ k :=
    sum_pos' (fun k _ ↦ hθ0 k) ⟨0, mem_range.2 hn, by rw [hθ1]; exact one_pos⟩
  -- the bonds that the exploration may ask for
  set D₀ : Finset E := univ.filter fun e ↦ ∃ v ∈ S e, ρ x₀ v < n with hD₀
  have hsum : ∀ e ∈ D₀, ∑ k ∈ Icc 1 n, mean (clusterWeight G S (fun e ↦ a e t) (far ρ x₀ (2 * n)))
      (fun O ↦ if ∃ v ∈ S e, Reach S O (shell ρ x₀ k) v then 1 else 0) ≤
        18 * ∑ k ∈ range n, θ k := fun e he ↦ by
    obtain ⟨w, hw, hwn⟩ := (mem_filter.1 he).2
    -- one end
    have hone : ∀ v ∈ S e, ∑ k ∈ Icc 1 n,
        mean (clusterWeight G S (fun e ↦ a e t) (far ρ x₀ (2 * n)))
          (fun O ↦ if Reach S O (shell ρ x₀ k) v then 1 else 0) ≤ 9 * ∑ k ∈ range n, θ k :=
      fun v hv ↦ by
        have hr : ρ x₀ v < n + 1 := by linarith [htri x₀ w v, hS e w hw v hv]
        have hs1 := Nat.floor_le (hρ0 x₀ v)
        have hs2 := Nat.lt_floor_add_one (ρ x₀ v)
        set s := ⌊ρ x₀ v⌋₊
        have hsn : s ≤ n := by
          have : (s : ℝ) < n + 1 := hs1.trans_lt hr
          exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
        refine (sum_le_sum fun k _ ↦ ?_).trans (sum_shells_le hθ0 hθanti hn hsn)
        set j := min ((k - s - 1) + (s - k - 1)) ((n - 1) / 2) with hj
        have hj1 : j ≤ (k - s - 1) + (s - k - 1) := min_le_left _ _
        have hj2 : 2 * j + 1 ≤ n := by
          have : j ≤ (n - 1) / 2 := min_le_right _ _
          omega
        rw [← hθ j v]
        refine mean_touch_le hsymm htri ha ?_ (hρ0 v) ?_
        · rcases lt_trichotomy k s with h | h | h
          · refine .inr (.inl ?_)
            have h2 : j + k + 1 ≤ s := by omega
            have h3 : (j : ℝ) + k + 1 ≤ s := by exact_mod_cast h2
            linarith
          · exact .inr (.inr (by omega))
          · refine .inl ?_
            have h2 : j + s + 1 ≤ k := by omega
            have h3 : (j : ℝ) + s + 1 ≤ k := by exact_mod_cast h2
            linarith
        · have h2 : (2 : ℝ) * j + 1 ≤ n := by exact_mod_cast hj2
          linarith
    have hμ := clusterWeight_pos (G := G) (S := S) ha (far ρ x₀ (2 * n))
    have hor : ∀ k ∈ Icc 1 n, mean (clusterWeight G S (fun e ↦ a e t) (far ρ x₀ (2 * n)))
        (fun O ↦ if ∃ v ∈ S e, Reach S O (shell ρ x₀ k) v then 1 else 0) ≤
          ∑ v ∈ S e, mean (clusterWeight G S (fun e ↦ a e t) (far ρ x₀ (2 * n)))
            (fun O ↦ if Reach S O (shell ρ x₀ k) v then 1 else 0) := fun k _ ↦ by
      have h2 : ∑ v ∈ S e, mean (clusterWeight G S (fun e ↦ a e t) (far ρ x₀ (2 * n)))
          (fun O ↦ if Reach S O (shell ρ x₀ k) v then 1 else 0) =
            mean (clusterWeight G S (fun e ↦ a e t) (far ρ x₀ (2 * n)))
              fun O ↦ ∑ v ∈ S e, if Reach S O (shell ρ x₀ k) v then 1 else 0 := by
        simp only [mean, sum_mul, ← sum_div]
        rw [sum_comm]
      rw [h2]
      refine mean_mono hμ fun O ↦ ?_
      split_ifs with h3
      · obtain ⟨v, hv, h4⟩ := h3
        have h5 := single_le_sum (f := fun v ↦ if Reach S O (shell ρ x₀ k) v then (1 : ℝ) else 0)
          (fun v _ ↦ reach_nonneg _ v O) hv
        simpa only [h4, ite_true] using h5
      · exact sum_nonneg fun v _ ↦ reach_nonneg _ v O
    refine (sum_le_sum hor).trans ?_
    rw [sum_comm]
    refine (sum_le_sum hone).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h2 : ((S e).card : ℝ) ≤ 2 := by exact_mod_cast hcard e
    nlinarith
  -- the event is a function of the clusters of every shell
  have hpass : ∀ k ∈ Icc 1 n, ∀ O : Finset E, Reach S O (far ρ x₀ n) x₀ ↔
      Reach S (cluster S (O ∩ D₀) (shell ρ x₀ k)) (far ρ x₀ n) x₀ := fun k hk O ↦ by
    obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    refine ⟨fun h ↦ ?_, fun h ↦ h.mono ((cluster_subset _ _).trans inter_subset_left)⟩
    have h1 : ∀ v, Reach S O (far ρ x₀ n) v → Reach S (O ∩ D₀) (far ρ x₀ n) v := fun v hv ↦ by
      induction hv with
      | start hv => exact .start hv
      | @step u v e _ he hu hv ih =>
        by_cases h2 : v ∈ far ρ x₀ n
        · exact .start h2
        · have h3 : ρ x₀ v < n := not_le.1 fun h3 ↦ h2 (mem_far.2 h3)
          exact .step ih (mem_inter.2 ⟨he, mem_filter.2 ⟨mem_univ e, v, hv, h3⟩⟩) hu hv
    have h2 : ∀ v, Reach S (O ∩ D₀) (far ρ x₀ n) v →
        (k : ℝ) ≤ ρ x₀ v ∨ Reach S (O ∩ D₀) (shell ρ x₀ k) v := fun v hv ↦ by
      induction hv with
      | start hv => exact .inl (hkn'.trans (mem_far.1 hv))
      | @step u v e _ he hu hv ih =>
        rcases le_or_gt (k : ℝ) (ρ x₀ v) with h3 | h3
        · exact .inl h3
        · refine .inr (.step ?_ he hu hv)
          rcases ih with h4 | h4
          · refine .start (mem_shell.2 ⟨h4, ?_⟩)
            linarith [htri x₀ v u, hS e v hv u hu]
          · exact h4
    have h3 : ∀ v, Reach S (O ∩ D₀) (far ρ x₀ n) v → Reach S (O ∩ D₀) (shell ρ x₀ k) v →
        Reach S (cluster S (O ∩ D₀) (shell ρ x₀ k)) (far ρ x₀ n) v := fun v hv ↦ by
      induction hv with
      | start hv => exact fun _ ↦ .start hv
      | @step u v e _ he hu hv ih =>
        exact fun h4 ↦ .step (ih (.step h4 he hv hu)) (mem_cluster.2 ⟨he, v, hv, h4⟩) hu hv
    refine h3 x₀ (h1 x₀ h) ((h2 x₀ (h1 x₀ h)).resolve_left fun h4 ↦ ?_)
    rw [hself] at h4
    linarith
  obtain ⟨θ', h1, h2⟩ := exists_deriv_mean_ge (fun e ↦ constOn G (S e))
    (constOn G (far ρ x₀ (2 * n))) (S := S) ha hd hc hac
    (A := fun O ↦ Reach S O (far ρ x₀ n) x₀) (fun O O' h h' ↦ h'.mono h) (Icc 1 n)
    (fun k ↦ shell ρ x₀ k) D₀ (mul_pos (by norm_num : (0 : ℝ) < 18) hsum0)
    (fun k hk O O' h ↦ by rw [hpass k hk O, hpass k hk O', h]) hsum
  refine ⟨θ', h1, le_trans (le_of_eq ?_) h2⟩
  have h3 : mean (weight (fun e ↦ constOn G (S e)) (fun e ↦ a e t) (constOn G (far ρ x₀ (2 * n))))
      (fun O ↦ if Reach S O (far ρ x₀ n) x₀ then 1 else 0) = θ n := hθ n x₀
  rw [h3, Nat.card_Icc, Nat.add_sub_cancel]
  field_simp

end LGT.HomogeneousClusters

end
