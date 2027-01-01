/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SimplicialOrder

/-!
# The transition of the simplicial chiral models is of first order at `N → ∞` for large `d`

hep-th/9508015 and hep-lat/9609003 find numerically, for `d > 4`, that `r = a_c²` does not vanish at
the critical coupling when it is approached from strong coupling. Here this is proved for the
minimizers of the effective action, for `d ≥ 4000`, uniformly in the number `N` of eigenvalues:
`min_i x_i + r ≥ 1/100` (`LGT.OneLink.IsMinimizer.critical_ge_of_le`). For every `0 < s < 1` the
bound is `s² - 320 (1 + s) / (d (1 - s))` (`LGT.OneLink.IsMinimizer.critical_ge`), so that `r` tends
to `1` as `d → ∞`.

Consequently no limit of `scMin N d β / N²` for `N → ∞` is differentiable in `β` at `1/d`
(`LGT.OneLink.not_differentiableAt_limit`).

The statement for all `d > 4`, without an explicit bound, is in
`LGTLean.Examples.OneLink.SimplicialGap`.

## The proof

At `β = 1/d` let `w = x + r`, `z = √w`, so that the mean of `1/z` is `1`. Each eigenvalue satisfies
`(4/N) ∑_{j ≠ k} 1/(w_j - w_k) = d (N⁻¹ ∑_j 1/(z_j (z_k + z_j)) - 1/2)`, and by convexity the right
side is at least `d (1 - z_k) / (2 (1 + z_k))`: a force of order `d` drives a small eigenvalue
upwards. It is balanced by the repulsion of the eigenvalues, which cancels inside a cluster. So
the fraction of eigenvalues below `L - a + a 2 ^ {-m}` is at most `4 ^ {-m}`, by induction on `m`
(`LGT.OneLink.fraction_le`), and no eigenvalue lies below `L - a`.
-/

open Finset Filter

open scoped Topology

namespace LGT.OneLink

variable {N : ℕ} {β d : ℝ} {x w : Fin N → ℝ}

/-! ### A cluster of points under a force -/

/-- The cut-off function of the threshold `s` with width `h`. -/
noncomputable def cut (s h v : ℝ) : ℝ := max 0 (min 1 ((s - v) / h))

theorem cut_nonneg (s h v : ℝ) : 0 ≤ cut s h v := le_max_left _ _

theorem cut_le_one (s h v : ℝ) : cut s h v ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_eq_zero {s h v : ℝ} (hh : 0 < h) (hv : s ≤ v) : cut s h v = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le))

theorem cut_eq_one {s h v : ℝ} (hh : 0 < h) (hv : v ≤ s - h) : cut s h v = 1 := by
  have : 1 ≤ (s - v) / h := by rw [le_div_iff₀ hh]; linarith
  rw [cut, min_eq_left this]; norm_num

theorem cut_sub_le {s h u v : ℝ} (hh : 0 < h) (huv : u ≤ v) :
    cut s h u - cut s h v ≤ (v - u) / h := by
  have h1 := abs_max_sub_max_le_abs (min 1 ((s - u) / h)) (min 1 ((s - v) / h)) 0
  have h2 := abs_min_sub_min_le_max 1 ((s - u) / h) 1 ((s - v) / h)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
    show (s - u) / h - (s - v) / h = (v - u) / h by ring,
    abs_of_nonneg (div_nonneg (by linarith) hh.le)] at h2
  rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h1
  exact (le_abs_self _).trans (h1.trans h2)

/-- The difference quotient of the cut-off function. -/
theorem quot_le {s h u v : ℝ} (hh : 0 < h) (huv : u < v) :
    (cut s h u - cut s h v) / (v - u) ≤ (if u < s then 1 else 0) * (max h (v - s))⁻¹ := by
  have h0 : 0 < v - u := sub_pos.2 huv
  have hm : 0 < max h (v - s) := lt_of_lt_of_le hh (le_max_left _ _)
  split_ifs with hu
  · rw [one_mul, div_le_iff₀ h0, inv_mul_eq_div, le_div_iff₀ hm]
    have h1 := cut_sub_le (s := s) hh huv.le
    rw [le_div_iff₀ hh] at h1
    rcases max_cases h (v - s) with ⟨e, -⟩ | ⟨e, hv⟩ <;> rw [e]
    · exact h1
    · rw [cut_eq_zero (v := v) hh (by linarith), sub_zero]
      have := cut_le_one s h u
      nlinarith
  · rw [cut_eq_zero hh (not_lt.1 hu), cut_eq_zero hh ((not_lt.1 hu).trans huv.le)]
    simp

/-- The fraction of the points below `s`. -/
noncomputable def fraction (w : Fin N → ℝ) (s : ℝ) : ℝ := (∑ i, if w i < s then (1 : ℝ) else 0) / N

theorem fraction_nonneg (w : Fin N → ℝ) (s : ℝ) : 0 ≤ fraction w s :=
  div_nonneg (sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg N)

/-- **One step**: the repulsion inside the cluster cancels. -/
private theorem fraction_step (hN : 0 < N) {D s h : ℝ}
    (hh : 0 < h) (hD0 : 0 < D)
    (hD : ∀ k, w k < s → D * N ≤ ∑ j ∈ univ.erase k, (w j - w k)⁻¹) :
    D * fraction w (s - h) ≤ fraction w s * ((∑ j, (max h (w j - s))⁻¹) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set φ : Fin N → ℝ := fun i ↦ cut s h (w i) with hφ
  set e : Fin N → ℝ := fun i ↦ if w i < s then 1 else 0 with he
  set Q : Fin N → ℝ := fun j ↦ (max h (w j - s))⁻¹ with hQ
  have hQ0 : ∀ j, 0 ≤ Q j := fun j ↦ inv_nonneg.2 (hh.le.trans (le_max_left _ _))
  have he0 : ∀ j, 0 ≤ e j := fun j ↦ by simp only [he]; split_ifs <;> norm_num
  have h1 : D * N * ∑ i, (if w i < s - h then (1 : ℝ) else 0) ≤
      ∑ i, ∑ j, φ i * (w j - w i)⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h2 : ∑ j, φ i * (w j - w i)⁻¹ = φ i * ∑ j ∈ univ.erase i, (w j - w i)⁻¹ := by
      rw [← mul_sum, ← add_sum_erase univ _ (mem_univ i)]; simp
    rw [h2]
    by_cases hs : w i < s
    · have h3 : (if w i < s - h then (1 : ℝ) else 0) ≤ φ i := by
        split_ifs with hi
        · exact (cut_eq_one hh hi.le).ge
        · exact cut_nonneg _ _ _
      rw [mul_comm (φ i)]
      exact mul_le_mul (hD i hs) h3 (by split_ifs <;> norm_num)
        ((by positivity : (0 : ℝ) ≤ D * N).trans (hD i hs))
    · have : ¬ w i < s - h := fun hi ↦ hs (by linarith)
      simp [this, hφ, cut_eq_zero hh (not_lt.1 hs)]
  have h2 : ∑ i, ∑ j, φ i * (w j - w i)⁻¹ =
      (∑ i, ∑ j, (φ i - φ j) * (w j - w i)⁻¹) / 2 := by
    have h3 : ∑ i, ∑ j, φ j * (w j - w i)⁻¹ = -∑ i, ∑ j, φ i * (w j - w i)⁻¹ := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← neg_sub (w j) (w i), inv_neg]; ring
    simp only [sub_mul, sum_sub_distrib, h3]; ring
  have h3 : ∑ i, ∑ j, (φ i - φ j) * (w j - w i)⁻¹ ≤ ∑ i, ∑ j, (e i * Q j + e j * Q i) := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    have a1 := mul_nonneg (he0 i) (hQ0 j)
    have a2 := mul_nonneg (he0 j) (hQ0 i)
    rcases lt_trichotomy (w i) (w j) with h4 | h4 | h4
    · have := quot_le (s := s) hh h4
      rw [div_eq_mul_inv] at this
      simp only [hφ, he, hQ] at *; linarith
    · rw [h4, sub_self, inv_zero, mul_zero]; positivity
    · have := quot_le (s := s) hh h4
      rw [div_eq_mul_inv] at this
      have e1 : (φ i - φ j) * (w j - w i)⁻¹ = (φ j - φ i) * (w i - w j)⁻¹ := by
        rw [← neg_sub (w i) (w j), inv_neg]; ring
      rw [e1]
      simp only [hφ, he, hQ] at *; linarith
  have h4 : ∑ i, ∑ j, (e i * Q j + e j * Q i) = 2 * ((∑ i, e i) * ∑ j, Q j) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ e j * Q i), ← sum_mul_sum]; ring
  have h5 : D * N * ∑ i, (if w i < s - h then (1 : ℝ) else 0) ≤ (∑ i, e i) * ∑ j, Q j := by
    linarith
  unfold fraction
  rw [mul_div_assoc', div_mul_div_comm, div_le_div_iff₀ hN0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h5 hN0.le]

/-- A dyadic bound of the kernel. -/
theorem kernel_le {L a v : ℝ} (ha : 0 < a) (m : ℕ) :
    (max (a / 2 ^ (m + 1)) (v - (L + a / 2 ^ m)))⁻¹ ≤
      2 / a + ∑ k ∈ range (m + 1), 2 ^ (k + 2) / a * if v < L + a / 2 ^ k then 1 else 0 := by
  have hp : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hterm : ∀ k ∈ range (m + 1),
      (0 : ℝ) ≤ 2 ^ (k + 2) / a * if v < L + a / 2 ^ k then 1 else 0 := fun k _ ↦ by
    split_ifs <;> positivity
  have hh : 0 < a / 2 ^ (m + 1) := by positivity
  -- the kernel at distance `a / 2 ^ K` from the limit point
  have key : ∀ K ≤ m, L + a / 2 ^ K ≤ v →
      (max (a / 2 ^ (m + 1)) (v - (L + a / 2 ^ m)))⁻¹ ≤ 2 ^ (K + 1) / a := by
    intro K hK hv
    rw [← inv_div a (2 ^ (K + 1))]
    refine inv_anti₀ (by positivity) ?_
    rcases hK.eq_or_lt with rfl | hlt
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : a / 2 ^ m ≤ a / 2 ^ (K + 1) :=
        div_le_div_of_nonneg_left ha.le (hp _) (pow_le_pow_right₀ one_le_two hlt)
      have h2 : a / 2 ^ K = 2 * (a / 2 ^ (K + 1)) := by rw [pow_succ]; field_simp
      linarith
  by_cases h0 : v < L + a / 2 ^ 0
  · classical
    set K := Nat.findGreatest (fun k ↦ v < L + a / 2 ^ k) m with hKdef
    have hKm : K ≤ m := Nat.findGreatest_le m
    have hKs : v < L + a / 2 ^ K :=
      Nat.findGreatest_spec (P := fun k ↦ v < L + a / 2 ^ k) (Nat.zero_le m) h0
    have h1 : (max (a / 2 ^ (m + 1)) (v - (L + a / 2 ^ m)))⁻¹ ≤ 2 ^ (K + 2) / a := by
      rcases hKm.eq_or_lt with h | h
      · rw [← inv_div a (2 ^ (K + 2))]
        refine inv_anti₀ (by positivity) (le_trans ?_ (le_max_left _ _))
        rw [h]
        exact div_le_div_of_nonneg_left ha.le (hp _) (pow_le_pow_right₀ one_le_two (by omega))
      · exact key (K + 1) h (not_lt.1 (Nat.findGreatest_is_greatest
          (P := fun k ↦ v < L + a / 2 ^ k) (Nat.lt_succ_self K) h))
    have h2 := single_le_sum hterm (mem_range.2 (Nat.lt_succ_of_le hKm))
    rw [ite_eq_left hKs, mul_one] at h2
    have : 0 ≤ 2 / a := by positivity
    linarith
  · have h1 := key 0 (Nat.zero_le m) (not_lt.1 h0)
    have := sum_nonneg hterm
    rw [zero_add, pow_one] at h1
    linarith

/-- **The iteration**: under a force `D ≥ 40 / a` the fraction of the points below `L + a 2 ^ {-m}`
is at most `4 ^ {-m}`. -/
theorem fraction_le (hN : 0 < N) {D L a : ℝ} (ha : 0 < a)
    (haD : 40 ≤ D * a) (hD : ∀ k, w k < L + a → D * N ≤ ∑ j ∈ univ.erase k, (w j - w k)⁻¹)
    (m : ℕ) : fraction w (L + a / 2 ^ m) ≤ (1 / 4) ^ m := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hD0 : 0 < D := by by_contra h; nlinarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      rw [pow_zero (1 / 4 : ℝ), fraction, div_le_one hN0]
      refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by split_ifs <;> norm_num).trans ?_
      simp
    | succ m =>
      have hle : a / 2 ^ m ≤ a := div_le_self ha.le (one_le_pow₀ one_le_two)
      have h1 := fraction_step hN (s := L + a / 2 ^ m) (h := a / 2 ^ (m + 1)) (by positivity)
        hD0 fun k hk ↦ hD k (by linarith)
      rw [show L + a / 2 ^ m - a / 2 ^ (m + 1) = L + a / 2 ^ (m + 1) by
        rw [pow_succ]; field_simp; ring] at h1
      have h2 : (∑ j, (max (a / 2 ^ (m + 1)) (w j - (L + a / 2 ^ m)))⁻¹) / N ≤ 10 / a := by
        have h3 : (∑ j, (max (a / 2 ^ (m + 1)) (w j - (L + a / 2 ^ m)))⁻¹) / N ≤
            2 / a + ∑ k ∈ range (m + 1), 2 ^ (k + 2) / a * fraction w (L + a / 2 ^ k) := by
          rw [div_le_iff₀ hN0]
          refine (sum_le_sum fun j _ ↦ kernel_le ha m).trans (le_of_eq ?_)
          rw [sum_add_distrib, sum_comm, add_mul, sum_mul]
          congr 1
          · simp; ring
          · refine sum_congr rfl fun k _ ↦ ?_
            rw [← mul_sum, fraction, mul_assoc, div_mul_cancel₀ _ hN0.ne']
        have h4 : ∑ k ∈ range (m + 1), 2 ^ (k + 2) / a * fraction w (L + a / 2 ^ k) ≤
            ∑ k ∈ range (m + 1), 4 / a * (1 / 2 : ℝ) ^ k := by
          refine sum_le_sum fun k hk ↦ ?_
          have h5 := ih k (mem_range.1 hk)
          refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
          rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, pow_add, one_div_pow]
          field_simp; norm_num
        have h6 : ∑ k ∈ range (m + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
          have := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (m + 1)
          rw [this]
          have : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]; linarith
        rw [← mul_sum] at h4
        have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 4 / a)
        have h8 : 2 / a + 4 / a * 2 = 10 / a := by ring
        linarith
      have h3 := ih m (Nat.lt_succ_self m)
      have h4 : fraction w (L + a / 2 ^ m) *
          ((∑ j, (max (a / 2 ^ (m + 1)) (w j - (L + a / 2 ^ m)))⁻¹) / N) ≤
            (1 / 4) ^ m * (10 / a) :=
        mul_le_mul h3 h2 (div_nonneg (sum_nonneg fun j _ ↦ inv_nonneg.2
          ((by positivity : (0 : ℝ) ≤ a / 2 ^ (m + 1)).trans (le_max_left _ _))) hN0.le)
          (by positivity)
      have h5 : 10 / a ≤ D / 4 := by rw [div_le_iff₀ ha]; linarith
      have h6 : D * fraction w (L + a / 2 ^ (m + 1)) ≤ D * (1 / 4) ^ (m + 1) := by
        refine (h1.trans h4).trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans
          (le_of_eq ?_))
        rw [pow_succ]; ring
      exact le_of_mul_le_mul_left h6 hD0

/-- No point lies below `L`. -/
theorem le_of_force (hN : 0 < N) {D L a : ℝ} (ha : 0 < a)
    (haD : 40 ≤ D * a) (hD : ∀ k, w k < L + a → D * N ≤ ∑ j ∈ univ.erase k, (w j - w k)⁻¹)
    (k : Fin N) : L ≤ w k := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra hk
  rw [not_le] at hk
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / N by positivity)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  have h1 := fraction_le hN ha haD hD m
  have h2 : 1 / (N : ℝ) ≤ fraction w (L + a / 2 ^ m) := by
    refine div_le_div_of_nonneg_right ?_ hN0.le
    have h3 := single_le_sum (f := fun i ↦ if w i < L + a / 2 ^ m then (1 : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> norm_num) (mem_univ k)
    have h4 : w k < L + a / 2 ^ m := by
      have : 0 < a / 2 ^ m := by positivity
      linarith
    simpa [h4] using h3
  linarith

/-! ### The force on a small eigenvalue -/

/-- At the critical coupling the condition on one eigenvalue is an equality. -/
theorem eigenvalue_equation (hN : 0 < N) (hd : 0 < d) (h : β * d = 1)
    (hm : IsMinimizer β d x) (hx : ∀ i, 0 < x i) (hJ : scJ x = 1) (k : Fin N) :
    2 * ∑ j ∈ univ.erase k, (x j - x k)⁻¹ = -(N * d / 4) + d / 2 * ((√(x k))⁻¹ * N -
      (√(x k))⁻¹ * ∑ j, (√(x k) + √(x j))⁻¹) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs (i : Fin N) : 0 < √(x i) := Real.sqrt_pos.mpr (hx i)
  have hsum : ∑ i, (√(x i))⁻¹ = N := by
    rw [scJ, div_eq_one_iff_eq hN0.ne'] at hJ; exact hJ
  have hc := eigenvalue_condition hN hd h hm hx hJ
  have h1 : ∑ k, ∑ j ∈ univ.erase k, (x j - x k)⁻¹ = 0 := by
    have h2 : ∑ k, ∑ j ∈ univ.erase k, (x j - x k)⁻¹ = ∑ k, ∑ j, (x j - x k)⁻¹ :=
      sum_congr rfl fun k _ ↦ by rw [← add_sum_erase univ _ (mem_univ k)]; simp
    have h3 : ∑ k, ∑ j, (x j - x k)⁻¹ = -∑ k, ∑ j, (x j - x k)⁻¹ := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [← neg_sub (x j) (x i), inv_neg]
    rw [h2]; linarith
  have h2 : ∑ k, (√(x k))⁻¹ * ∑ j, (√(x k) + √(x j))⁻¹ = (N : ℝ) ^ 2 / 2 := by
    have h3 : ∑ k, (√(x k))⁻¹ * ∑ j, (√(x k) + √(x j))⁻¹ =
        ∑ k, ∑ j, (√(x k))⁻¹ * (√(x k) + √(x j))⁻¹ := sum_congr rfl fun k _ ↦ mul_sum _ _ _
    have h4 : ∑ k, ∑ j, (√(x k))⁻¹ * (√(x k) + √(x j))⁻¹ =
        ∑ k, ∑ j, (√(x j))⁻¹ * (√(x k) + √(x j))⁻¹ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [add_comm (√(x j))]
    have h5 : ∑ k, ∑ j, (√(x k))⁻¹ * (√(x k) + √(x j))⁻¹ +
        ∑ k, ∑ j, (√(x j))⁻¹ * (√(x k) + √(x j))⁻¹ = (N : ℝ) ^ 2 := by
      rw [← sum_add_distrib, sq, ← hsum, sum_mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      have := hs i; have := hs j
      field_simp; ring
    rw [h3]; linarith
  have h3 : ∑ k, (-(N * d / 4) + d / 2 * ((√(x k))⁻¹ * N - (√(x k))⁻¹ *
      ∑ j, (√(x k) + √(x j))⁻¹) - 2 * ∑ j ∈ univ.erase k, (x j - x k)⁻¹) = 0 := by
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2, ← sum_mul, hsum]
    simp; ring
  have h4 := (sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).1 h3 k (mem_univ k)
  linarith

/-- **The force on an eigenvalue** `z² < 1` is upwards and of order `d`. -/
theorem force_ge (hN : 0 < N) (hd : 0 < d) (h : β * d = 1)
    (hm : IsMinimizer β d x) (hx : ∀ i, 0 < x i) (hJ : scJ x = 1) (k : Fin N) :
    d * (1 - √(x k)) / (8 * (1 + √(x k))) * N ≤ ∑ j ∈ univ.erase k, (x j - x k)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs (i : Fin N) : 0 < √(x i) := Real.sqrt_pos.mpr (hx i)
  have hsum : ∑ i, (√(x i))⁻¹ = N := by
    rw [scJ, div_eq_one_iff_eq hN0.ne'] at hJ; exact hJ
  have he := eigenvalue_equation hN hd h hm hx hJ k
  set a := √(x k) with ha
  have ha0 : 0 < a := hs k
  -- the tangent of a convex function at `1`
  have h1 : ∀ j, 1 / (1 + a) + (2 + a) / (1 + a) ^ 2 * ((√(x j))⁻¹ - 1) ≤
      a⁻¹ * (√(x j))⁻¹ - a⁻¹ * (a + √(x j))⁻¹ := by
    intro j
    have hz := hs j
    set z := √(x j)
    rw [← sub_nonneg]
    have : a⁻¹ * z⁻¹ - a⁻¹ * (a + z)⁻¹ - (1 / (1 + a) + (2 + a) / (1 + a) ^ 2 * (z⁻¹ - 1)) =
        (z - 1) ^ 2 / (z * (a + z) * (1 + a) ^ 2) := by field_simp; ring
    rw [this]; positivity
  have h2 := sum_le_sum fun j (_ : j ∈ univ) ↦ h1 j
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self, mul_zero,
    add_zero] at h2
  have h3 : d * (1 - a) / (8 * (1 + a)) * N =
      (-(N * d / 4) + d / 2 * (N * (1 / (1 + a)))) / 2 := by field_simp; ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ d / 2 by positivity)
  linarith

/-! ### The critical parameter -/

/-- **A lower bound of the critical parameter uniform in `N`**: every minimizer at `β = 1/d`
satisfies `x_k + r ≥ s² - 320 (1 + s) / (d (1 - s))`, for every `0 < s < 1`. -/
theorem IsMinimizer.critical_ge (hN : 0 < N) (hd : 0 < d) (hm : IsMinimizer (1 / d) d x) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (k : Fin N) :
    s ^ 2 - 320 * (1 + s) / (d * (1 - s)) ≤ x k + scR x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 / d * d = 1 := by field_simp
  obtain ⟨hw, hpos, hJ⟩ := hm.shift_scR hN (by positivity) hd h1
  have h2 : 0 < 1 - s := by linarith
  change _ ≤ shift x (scR x) k
  refine le_of_force hN (D := d * (1 - s) / (8 * (1 + s)))
    (a := 320 * (1 + s) / (d * (1 - s))) (by positivity) (le_of_eq (by field_simp; norm_num))
    (fun i hi ↦ ?_) k
  refine le_trans ?_ (force_ge hN hd h1 hw hpos hJ i)
  rw [sub_add_cancel] at hi
  have h3 : √(shift x (scR x) i) ≤ s := Real.sqrt_le_iff.2 ⟨hs0.le, hi.le⟩
  have h4 := Real.sqrt_nonneg (shift x (scR x) i)
  refine mul_le_mul_of_nonneg_right ?_ hN0.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (1 - s) * (1 + √(shift x (scR x) i)) ≤ (1 - √(shift x (scR x) i)) * (1 + s) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hd.le]

/-- **`r` stays away from zero** for `d ≥ 4000`: `min_i x_i + r ≥ 1/100` for every `N`. -/
theorem IsMinimizer.critical_ge_of_le (hN : 0 < N) (hd : 4000 ≤ d)
    (hm : IsMinimizer (1 / d) d x) (k : Fin N) : 1 / 100 ≤ x k + scR x := by
  have hd0 : 0 < d := by linarith
  refine le_trans ?_ (hm.critical_ge hN hd0 (s := 1 / 2) (by norm_num) (by norm_num) k)
  have : 320 * (1 + 1 / 2) / (d * (1 - 1 / 2)) ≤ 24 / 100 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-! ### The limit `N → ∞` -/

/-- The second difference of the minimal action in the variable `1/β`, for a lower bound `c` of the
critical parameter. -/
theorem scMin_second_difference (hN : 0 < N) (hd0 : 0 < d) {c : ℝ}
    (hc : ∀ x : Fin N → ℝ, IsMinimizer (1 / d) d x → ∀ k, c ≤ x k + scR x) {τ : ℝ} (hτ : 0 < τ)
    (hτd : τ < d) :
    scMin N d (d + τ)⁻¹ + scMin N d (d - τ)⁻¹ - 2 * scMin N d d⁻¹ ≤
      (N : ℝ) ^ 2 * (d * ((d + τ)⁻¹ + (d - τ)⁻¹ - 2 * d⁻¹) - τ * c / 4) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hβ : 0 < 1 / d := by positivity
  obtain ⟨x, r, hr, hR, -, ⟨k, hk⟩, hm, -⟩ :=
    exists_coexistence (N := N) hN hβ hd0 (by field_simp)
  have h0 := hm 0 le_rfl hr.le
  rw [shift_zero] at h0
  have h1 := hm r hr.le le_rfl
  have hrc := hc x h0 k
  rw [hk, hR, zero_add] at hrc
  have e : ∀ (t : ℝ) (y : Fin N → ℝ), scS t⁻¹ d y - scS d⁻¹ d y =
      N / 4 * (t - d) * (∑ i, y i) + (N : ℝ) ^ 2 * d * (t⁻¹ - d⁻¹) := by
    intro t y
    simp only [scS, div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hp : 0 < (d + τ)⁻¹ := by positivity
  have hm' : 0 < (d - τ)⁻¹ := inv_pos.2 (by linarith)
  rw [one_div] at h0 h1
  have a1 := scMin_le hN hm' hd0 h1.mem
  have a2 := scMin_le hN hp hd0 h0.mem
  have b1 := e (d - τ) (shift x r)
  have b2 := e (d + τ) x
  rw [sum_shift] at b1
  have c0 := h0.scMin_eq
  have c1 := h1.scMin_eq
  have h2 : (N : ℝ) ^ 2 * (τ * c / 4) ≤ (N : ℝ) ^ 2 * (τ * r / 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  linarith

/-- **First-order transition at `N = ∞`** from a lower bound `c > 0` of the critical parameter
uniform in `N`: if `scMin N d β / N²` converges for every `β > 0`, for `N → ∞` or along a
subsequence, the limit is not differentiable at `β = 1/d`. -/
theorem not_differentiableAt_limit_of_le (hd0 : 0 < d) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ N, 0 < N → ∀ x : Fin N → ℝ, IsMinimizer (1 / d) d x → ∀ k, c ≤ x k + scR x)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {f : ℝ → ℝ} (hf : ∀ β, 0 < β → Tendsto (fun N ↦ scMin N d β / (N : ℝ) ^ 2) l (𝓝 (f β))) :
    ¬ DifferentiableAt ℝ f (1 / d) := by
  intro hD
  rw [one_div] at hD
  let G : ℝ → ℝ := fun t ↦ f t⁻¹ - d * t⁻¹
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd0.ne'
  obtain ⟨m, hG⟩ : ∃ m, HasDerivAt G m d :=
    ⟨_, (hD.hasDerivAt.comp d hinv).sub (hinv.const_mul d)⟩
  -- the inequality for the limit
  have h1 : ∀ τ, 0 < τ → τ < d → G (d + τ) + G (d - τ) - 2 * G d ≤ -(τ * c / 4) := by
    intro τ hτ hτd
    have h2 := ((hf (d + τ)⁻¹ (by positivity)).add (hf (d - τ)⁻¹ (inv_pos.2 (by linarith)))).sub
      ((hf d⁻¹ (by positivity)).const_mul 2)
    have h3 := le_of_tendsto h2 (b := d * ((d + τ)⁻¹ + (d - τ)⁻¹ - 2 * d⁻¹) - τ * c / 4) (by
      filter_upwards [hl (eventually_gt_atTop 0)] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have h4 := scMin_second_difference hN hd0 (hc N hN) hτ hτd
      have h5 : scMin N d (d + τ)⁻¹ / (N : ℝ) ^ 2 + scMin N d (d - τ)⁻¹ / (N : ℝ) ^ 2 -
          2 * (scMin N d d⁻¹ / (N : ℝ) ^ 2) =
            (scMin N d (d + τ)⁻¹ + scMin N d (d - τ)⁻¹ - 2 * scMin N d d⁻¹) / (N : ℝ) ^ 2 := by
        ring
      rw [h5, div_le_iff₀ (by positivity)]
      linarith)
    simp only [G]
    linarith
  -- the second difference of a differentiable function is `o(τ)`
  have h2 : HasDerivAt (fun τ ↦ G (d + τ) + G (d - τ) - 2 * G d) 0 0 := by
    have a1 : HasDerivAt (fun τ ↦ G (d + τ)) m 0 := by
      have := HasDerivAt.scomp (g₁ := G) (h := fun τ ↦ d + τ) (0 : ℝ) (by simpa using hG)
        ((hasDerivAt_id (0 : ℝ)).const_add d)
      exact this.congr_deriv (by simp)
    have a2 : HasDerivAt (fun τ ↦ G (d - τ)) (-m) 0 := by
      have := HasDerivAt.scomp (g₁ := G) (h := fun τ ↦ d - τ) (0 : ℝ) (by simpa using hG)
        ((hasDerivAt_id (0 : ℝ)).const_sub d)
      exact this.congr_deriv (by simp)
    exact ((a1.add a2).sub_const (2 * G d)).congr_deriv (by ring)
  have h3 := h2.hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h3
  have h4 := le_of_tendsto h3 (b := -(c / 4)) (by
    filter_upwards [Ioo_mem_nhdsGT hd0] with τ hτ
    have h5 := h1 τ hτ.1 hτ.2
    rw [slope_def_field]
    simp only [add_zero, sub_zero]
    rw [show G (d + τ) + G (d - τ) - 2 * G d - (G d + G d - 2 * G d) =
      G (d + τ) + G (d - τ) - 2 * G d by ring, div_le_iff₀ hτ.1]
    linarith)
  linarith

/-- The case `d ≥ 4000`. -/
theorem not_differentiableAt_limit (hd : 4000 ≤ d) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {f : ℝ → ℝ} (hf : ∀ β, 0 < β → Tendsto (fun N ↦ scMin N d β / (N : ℝ) ^ 2) l (𝓝 (f β))) :
    ¬ DifferentiableAt ℝ f (1 / d) :=
  not_differentiableAt_limit_of_le (by linarith) (by norm_num : (0 : ℝ) < 1 / 100)
    (fun _ hN _ hm k ↦ hm.critical_ge_of_le hN hd k) hl hf

end LGT.OneLink
