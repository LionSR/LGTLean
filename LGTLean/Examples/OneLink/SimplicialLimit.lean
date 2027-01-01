/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SimplicialGap

/-!
# The large-`N` limit of the minimal action of the simplicial chiral models exists

For all `β, d > 0` the minimum of the effective action of hep-th/9508015, Eq. (seff), divided by
`N²`, converges as `N → ∞` (`LGT.OneLink.exists_tendsto_scMin`). With the bound of
`LGTLean.Examples.OneLink.SimplicialGap` the limit is not differentiable in `β` at `1/d` for every
`d > 4` (`LGT.OneLink.simplicial_first_order`): a transition of first order.

## The proof

Remove one of the `N + 1` eigenvalues of a minimizer and average over the choice. The sums over
pairs scale by `(N - 1)/(N + 1)`. The parameter `r` changes, but at fixed eigenvalues the derivative
of `W(x + ρ) - ρ/4` in `ρ` is `-(1 - J)²/4`, and `J ≤ 1 + 1/N` after the removal, so that the action
changes by a bounded amount only (`LGT.OneLink.scF_ge_of_scJ_le`). Hence
`min S_N ≤ (N - 1)/(N + 1) min S_{N+1} + C`, and `min S_N / (N (N - 1)) - C / (N - 1)` is monotone.
-/

open Finset Filter

open scoped Topology Nat

namespace LGT.OneLink

variable {N : ℕ} {β d : ℝ} {x : Fin N → ℝ}

/-! ### The parameter `r` -/

theorem scR_le_one (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) : scR x ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h0, -, h2⟩ := scR_spec hN hx
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact zero_le_one
  have h3 := h2 h
  rw [scJ, div_eq_one_iff_eq hN0.ne'] at h3
  have h4 : ∑ i, (√(shift x (scR x) i))⁻¹ ≤ ∑ _i : Fin N, (√(scR x))⁻¹ :=
    sum_le_sum fun i _ ↦ inv_anti₀ (Real.sqrt_pos.2 h)
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (hx i)))
  rw [h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : 1 ≤ (√(scR x))⁻¹ := by
    refine le_of_mul_le_mul_left ?_ hN0
    linarith
  have h6 := (one_le_inv₀ (Real.sqrt_pos.2 h)).1 h5
  exact Real.sqrt_le_one.1 h6

/-- The derivative of `W(x + ρ) - ρ/4` in `ρ`. -/
theorem hasDerivAt_scW_shift (hN : 0 < N) {ρ : ℝ} (h : ∀ i, 0 < shift x ρ i) :
    HasDerivAt (fun s ↦ scW (shift x s) - s / 4) (-(1 - scJ (shift x ρ)) ^ 2 / 4) ρ := by
  have h1 := hasDerivAt_scW hN h
  have h2 : HasDerivAt (fun s ↦ scW (shift x s))
      (scJ (shift x ρ) / 2 - scJ (shift x ρ) ^ 2 / 4) ρ := by
    have h3 : HasDerivAt (fun s : ℝ ↦ s - ρ) 1 ρ := (hasDerivAt_id ρ).sub_const ρ
    have h4 := HasDerivAt.scomp ρ (by rw [sub_self]; exact h1) h3
    rw [one_smul] at h4
    refine (h4.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [Function.comp_apply, shift_shift]
    congr 2; ring
  exact (h2.sub ((hasDerivAt_id ρ).div_const 4)).congr_deriv (by ring)

/-- **The stability of `F`** in `r`: a parameter `ρ` at which the constraint is violated by at most
`δ` gives the value of `F` up to `δ²/4`. -/
theorem scF_ge_of_scJ_le (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) {ρ δ : ℝ}
    (hpos : ∀ i, 0 < shift x ρ i) (hδ : 0 ≤ δ) (hJ : scJ (shift x ρ) ≤ 1 + δ) (hρ : 0 ≤ ρ) :
    scW (shift x ρ) - ρ / 4 - 3 / 4 - δ ^ 2 / 4 ≤ scF x := by
  obtain ⟨h0, h1, h2⟩ := scR_spec hN hx
  have hr1 := scR_le_one hN hx
  set r := scR x
  have hq : ∀ s, (∀ i, 0 < shift x s i) → HasDerivAt (fun s ↦ scW (shift x s) - s / 4)
      (-(1 - scJ (shift x s)) ^ 2 / 4) s := fun s hs ↦ hasDerivAt_scW_shift hN hs
  have hup : ∀ {a s : ℝ}, (∀ i, 0 < shift x a i) → a ≤ s → ∀ i, 0 < shift x s i :=
    fun ha has i ↦ (ha i).trans_le (by simp only [shift]; linarith)
  change _ ≤ scW (shift x r) - r / 4 - 3 / 4
  suffices h : scW (shift x ρ) - ρ / 4 - δ ^ 2 / 4 ≤ scW (shift x r) - r / 4 by linarith
  rcases le_total r ρ with hle | hle
  · have h3 : AntitoneOn (fun s ↦ scW (shift x s) - s / 4) (Set.Icc r ρ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun s hs ↦ (hq s (hup h1.1 hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hq s (hup h1.1 (interior_subset hs).1)).hasDerivWithinAt) fun s _ ↦ ?_
      have := sq_nonneg (1 - scJ (shift x s))
      linarith
    have h4 := h3 (Set.left_mem_Icc.2 hle) (Set.right_mem_Icc.2 hle) hle
    simp only at h4
    have := sq_nonneg δ
    linarith
  · have h3 : MonotoneOn (fun s ↦ scW (shift x s) - s / 4 + δ ^ 2 / 4 * s) (Set.Icc ρ r) := by
      have hd : ∀ s, ρ ≤ s → HasDerivAt (fun s ↦ scW (shift x s) - s / 4 + δ ^ 2 / 4 * s)
          (-(1 - scJ (shift x s)) ^ 2 / 4 + δ ^ 2 / 4) s := fun s hs ↦
        ((hq s (hup hpos hs)).add ((hasDerivAt_id s).const_mul (δ ^ 2 / 4))).congr_deriv (by ring)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun s hs ↦ (hd s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hd s (interior_subset hs).1).hasDerivWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have mono : ∀ {a b : ℝ}, (∀ i, 0 < shift x a i) → a ≤ b →
          scJ (shift x b) ≤ scJ (shift x a) := fun {a b} ha hab ↦ by
        rw [scJ, scJ]
        exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ inv_anti₀ (Real.sqrt_pos.2 (ha i))
          (Real.sqrt_le_sqrt (by simp only [shift]; linarith))) (Nat.cast_nonneg N)
      have a1 := mono hpos hs.1.le
      have a2 := mono (hup hpos hs.1.le) hs.2.le
      rw [h2 (hρ.trans_lt (hs.1.trans hs.2))] at a2
      nlinarith
    have h4 := h3 (Set.left_mem_Icc.2 hle) (Set.right_mem_Icc.2 hle) hle
    simp only at h4
    have h5 : δ ^ 2 / 4 * (r - ρ) ≤ δ ^ 2 / 4 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-! ### Bounds of the minimal action -/

private theorem sum_log_div_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, Real.log (N / m) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ m ∈ Icc 1 N, Real.log (N / m) = Real.log ((N : ℝ) ^ N / N !) := by
    have hp : ((N ! : ℕ) : ℝ) = ∏ m ∈ Icc 1 N, ((m : ℕ) : ℝ) := by
      clear hN hN0
      induction N with
      | zero => simp
      | succ n ih =>
        rw [prod_Icc_succ_top (by omega), ← ih, Nat.factorial_succ]; push_cast; ring
    rw [hp, Real.log_div (by positivity)
      (prod_ne_zero_iff.2 fun m hm ↦ Nat.cast_ne_zero.2 (by have := mem_Icc.1 hm; omega)),
      Real.log_pow, Real.log_prod
        (fun m hm ↦ Nat.cast_ne_zero.2 (by have := mem_Icc.1 hm; omega))]
    rw [sum_congr rfl fun m hm ↦ Real.log_div hN0.ne'
      (Nat.cast_ne_zero.2 (by have := mem_Icc.1 hm; omega)), sum_sub_distrib]
    simp
  rw [h1, Real.log_le_iff_le_exp (by positivity)]
  exact Real.pow_div_factorial_le_exp _ hN0.le _

/-- The logarithmic energy of equally spaced points. -/
private theorem log_energy_le (hN : 0 < N) :
    -(2 * (N : ℝ) ^ 2) ≤
      ∑ i : Fin N, ∑ j ∈ univ.erase i, Real.log |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ i : Fin N,
      -(2 * (N : ℝ)) ≤ ∑ j ∈ univ.erase i, Real.log |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| := by
    intro i
    let f : ℕ → ℝ := fun m ↦ Real.log (N / m)
    have hf : ∀ m ∈ Icc 1 N, 0 ≤ f m := fun m hm ↦ by
      simp only [mem_Icc] at hm
      refine Real.log_nonneg ((one_le_div (by exact_mod_cast hm.1)).2 (by exact_mod_cast hm.2))
    have h2 : ∀ j ∈ univ.erase i, -Real.log |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| ≤
        ∑ m ∈ Icc 1 N, f m * ((if (j : ℕ) = i + m then 1 else 0) +
          if (j : ℕ) + m = i then 1 else 0) := by
      intro j hj
      have hij : (i : ℕ) ≠ j := fun h ↦ ne_of_mem_erase hj (Fin.ext h.symm)
      have hnn : ∀ m ∈ Icc 1 N, 0 ≤ f m * ((if (j : ℕ) = i + m then (1 : ℝ) else 0) +
          if (j : ℕ) + m = i then 1 else 0) := fun m hm ↦
        mul_nonneg (hf m hm) (by split_ifs <;> norm_num)
      have hi := i.2; have hj := j.2
      have key : ∀ m : ℕ, 0 < m → |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| = m / N →
          -Real.log |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| = f m := fun m hm h ↦ by
        rw [h, ← Real.log_inv, inv_div]
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
        have e : |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| = ((m + 1 : ℕ) : ℝ) / N := by
          rw [← sub_div, abs_div, abs_of_pos hN0, abs_sub_comm, hm]
          push_cast
          rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]; ring
        rw [key _ (Nat.succ_pos m) e]
        refine le_trans ?_ (single_le_sum hnn (mem_Icc.2 ⟨by omega, by omega⟩ : m + 1 ∈ Icc 1 N))
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
        have e : |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| = ((m + 1 : ℕ) : ℝ) / N := by
          rw [← sub_div, abs_div, abs_of_pos hN0, hm]
          push_cast
          rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]; ring
        rw [key _ (Nat.succ_pos m) e]
        refine le_trans ?_ (single_le_sum hnn (mem_Icc.2 ⟨by omega, by omega⟩ : m + 1 ∈ Icc 1 N))
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    have h3 := sum_le_sum h2
    rw [sum_comm, sum_neg_distrib] at h3
    have h4 : ∑ m ∈ Icc 1 N, ∑ j ∈ univ.erase i, f m * ((if (j : ℕ) = i + m then (1 : ℝ) else 0) +
        if (j : ℕ) + m = i then 1 else 0) ≤ ∑ m ∈ Icc 1 N, f m * 2 := by
      refine sum_le_sum fun m hm ↦ ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hf m hm)
      have one : ∀ p : Fin N → Prop, [DecidablePred p] → (∀ a b, p a → p b → a = b) →
          ∑ j ∈ univ.erase i, (if p j then (1 : ℝ) else 0) ≤ 1 := by
        intro p _ hp
        rw [sum_boole]
        exact_mod_cast card_le_one.2 fun a ha b hb ↦
          hp a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
      rw [sum_add_distrib]
      have o1 := one (fun j ↦ (j : ℕ) = i + m) fun a b ha hb ↦ Fin.ext (ha.trans hb.symm)
      have o2 := one (fun j ↦ (j : ℕ) + m = i) fun a b ha hb ↦ Fin.ext (by omega)
      linarith
    rw [← sum_mul] at h4
    have h5 := sum_log_div_le N
    linarith
  have h2 := sum_le_sum fun i (_ : i ∈ univ) ↦ h1 i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

/-- **An upper bound** of the minimal action. -/
theorem scMin_le_mul_sq (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) :
    scMin N d β ≤ (N : ℝ) ^ 2 * (1 / (4 * β) + 3 / 2 * d + 2 + β * d) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let y : Fin N → ℝ := fun i ↦ ((i : ℕ) : ℝ) / N
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by positivity
  have hy1 : ∀ i, y i ≤ 1 := fun i ↦ (div_le_one hN0).2 (by exact_mod_cast i.2.le)
  have hyD : y ∈ scDomain N := ⟨hy0, fun i j hij ↦ Fin.ext (by
    have := (div_left_inj₀ hN0.ne').1 hij
    exact_mod_cast this)⟩
  refine (scMin_le hN hβ hd hyD).trans ?_
  -- the lower bound of `F`
  obtain ⟨h0, h1, -⟩ := scR_spec hN hy0
  have hr1 := scR_le_one hN hy0
  have hF : -(3 / 2) ≤ scF y := by
    have hs : ∀ i, 0 < √(shift y (scR y) i) := fun i ↦ Real.sqrt_pos.2 (h1.1 i)
    have hs2 : ∀ i, √(shift y (scR y) i) ≤ 2 := fun i ↦ Real.sqrt_le_iff.2 ⟨by norm_num, by
      have := hy1 i; simp only [shift]; linarith⟩
    have h2 : ∑ i, ∑ j, Real.log ((√(shift y (scR y) i) + √(shift y (scR y) j)) / 2) ≤
        ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      have a := hs i; have b := hs j
      have := Real.log_le_sub_one_of_pos
        (show 0 < (√(shift y (scR y) i) + √(shift y (scR y) j)) / 2 by positivity)
      linarith [hs2 i, hs2 j]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have h3 : (∑ i, ∑ j, Real.log ((√(shift y (scR y) i) + √(shift y (scR y) j)) / 2)) /
        (2 * (N : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : 0 ≤ (∑ i, √(shift y (scR y) i)) / N :=
      div_nonneg (sum_nonneg fun i _ ↦ (hs i).le) hN0.le
    rw [scF, scW]
    linarith
  have hsum : ∑ i, y i ≤ N := by
    have := sum_le_sum fun i (_ : i ∈ univ) ↦ hy1 i
    simpa using this
  have h2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ N / (4 * β) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hF (show 0 ≤ (N : ℝ) ^ 2 * d by positivity)
  have h4 := log_energy_le hN
  have h5 : N / (4 * β) * N = (N : ℝ) ^ 2 * (1 / (4 * β)) := by ring
  rw [scS]
  change _ - ∑ i : Fin N, ∑ j ∈ univ.erase i, Real.log |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| +
    _ ≤ _
  linarith

/-- The sum of the eigenvalues of a minimizer. -/
theorem IsMinimizer.sum_le (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (hm : IsMinimizer β d x) :
    ∑ i, x i ≤ N * (8 * β * (1 / (4 * β) + 2 * d + 2 + β * d + 2 * β * (d + 4) ^ 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := scS_ge hN hβ hd hm.mem.1 (e := 0) (by
    rw [add_zero]
    exact (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ log_sub_le hm.mem.1 i j).trans sum_sqrt_le)
  have h2 := scMin_le_mul_sq hN hβ hd
  rw [hm.scMin_eq] at h2
  have h3 : N / (8 * β) * ∑ i, x i ≤
      (N : ℝ) ^ 2 * (1 / (4 * β) + 2 * d + 2 + β * d + 2 * β * (d + 4) ^ 2) := by
    have : 0 < (N : ℝ) ^ 2 * d := by positivity
    linarith
  have h4 : 0 < N / (8 * β) := by positivity
  refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) h4
  field_simp

/-! ### Removing one eigenvalue -/

private theorem sum_succAbove (f : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    ∑ i, f (k.succAbove i) = ∑ i, f i - f k := by
  rw [Fin.sum_univ_succAbove f k]; ring

private theorem sum_sum_succAbove (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), ∑ i, f (k.succAbove i) = N * ∑ i, f i := by
  simp only [sum_succAbove, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

private theorem pair_sum_succAbove (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), ∑ i, ∑ j, f (k.succAbove i) (k.succAbove j) =
      (N - 1) * ∑ i, ∑ j, f i j + ∑ i, f i i := by
  have h1 : ∀ k : Fin (N + 1), ∑ i, ∑ j, f (k.succAbove i) (k.succAbove j) =
      ∑ i, ∑ j, f i j - ∑ j, f k j - ∑ i, f i k + f k k := by
    intro k
    have h2 : ∀ i, ∑ j, f (k.succAbove i) (k.succAbove j) =
        (fun i ↦ ∑ j, f i j - f i k) (k.succAbove i) := fun i ↦ sum_succAbove (f (k.succAbove i)) k
    simp only [h2]
    rw [sum_succAbove (fun i ↦ ∑ j, f i j - f i k) k, sum_sub_distrib]; ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_comm (f := fun k i ↦ f i k)]
  push_cast; ring

private theorem log_sum_erase (x : Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, Real.log |x i - x j| = ∑ i, ∑ j, Real.log |x i - x j| :=
  sum_congr rfl fun i _ ↦ by rw [← add_sum_erase univ _ (mem_univ i)]; simp

/-- **The recursion**: `(N + 1) min S_N ≤ (N - 1) min S_{N+1} + C (N + 1)`. -/
theorem scMin_recursion (hβ : 0 < β) (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
    ((N : ℝ) + 1) * scMin N d β ≤ (N - 1) * scMin (N + 1) d β + C * (N + 1) := by
  set K := 8 * β * (1 / (4 * β) + 2 * d + 2 + β * d + 2 * β * (d + 4) ^ 2) with hK
  refine ⟨K / (4 * β) + 5 / 4 * d + β * d, by positivity, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨x, hm⟩ := exists_isMinimizer (N := N + 1) (Nat.succ_pos N) hβ hd
  have hx := hm.mem.1
  obtain ⟨h0, h1, -⟩ := scR_spec (Nat.succ_pos N) hx
  have hr1 := scR_le_one (Nat.succ_pos N) hx
  have ha := hm.sum_le (Nat.succ_pos N) hβ hd
  rw [← hK] at ha
  set r := scR x
  set z : Fin (N + 1) → ℝ := fun i ↦ √(shift x r i) with hz
  have hz0 : ∀ i, 0 < z i := fun i ↦ Real.sqrt_pos.2 (h1.1 i)
  let y : Fin (N + 1) → Fin N → ℝ := fun k i ↦ x (k.succAbove i)
  have hyD : ∀ k, y k ∈ scDomain N := fun k ↦
    ⟨fun i ↦ hx _, fun i j h ↦ Fin.succAbove_right_injective (hm.mem.2 h)⟩
  -- the constraint after the removal
  have hJ : ∀ k, scJ (shift (y k) r) ≤ 1 + 1 / N := by
    intro k
    have h2 := h1.2
    rw [scJ, div_le_one (by positivity)] at h2
    have h3 : ∑ i, (√(shift (y k) r i))⁻¹ = ∑ i, (z i)⁻¹ - (z k)⁻¹ :=
      sum_succAbove (fun i ↦ (z i)⁻¹) k
    have h4 := inv_pos.2 (hz0 k)
    rw [scJ, h3, div_le_iff₀ hN0]
    push_cast at h2
    have : (1 + 1 / (N : ℝ)) * N = N + 1 := by field_simp
    rw [this]
    linarith
  have hF : ∀ k, (N : ℝ) ^ 2 * (scW (shift (y k) r) - r / 4 - 3 / 4) - 1 / 4 ≤
      (N : ℝ) ^ 2 * scF (y k) := by
    intro k
    have h2 := scF_ge_of_scJ_le hN (hyD k).1 (ρ := r) (δ := 1 / N) (fun i ↦ h1.1 _)
      (by positivity) (hJ k) h0
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (N : ℝ) ^ 2 by positivity)
    have h4 : (N : ℝ) ^ 2 * (scW (shift (y k) r) - r / 4 - 3 / 4 - (1 / N) ^ 2 / 4) =
        (N : ℝ) ^ 2 * (scW (shift (y k) r) - r / 4 - 3 / 4) - 1 / 4 := by field_simp
    linarith
  -- the sums
  set L := ∑ i, ∑ j, Real.log ((z i + z j) / 2) with hL
  set G := ∑ i, ∑ j, Real.log |x i - x j| with hG
  set b := ∑ i, z i with hb
  set a := ∑ i, x i with hadef
  have hW : ∀ k : Fin (N + 1), (N : ℝ) ^ 2 * scW (shift (y k) r) = N * ∑ i, z (k.succAbove i) -
      (∑ i, ∑ j, Real.log ((z (k.succAbove i) + z (k.succAbove j)) / 2)) / 2 := by
    intro k
    have : scW (shift (y k) r) = (∑ i, z (k.succAbove i)) / N -
      (∑ i, ∑ j, Real.log ((z (k.succAbove i) + z (k.succAbove j)) / 2)) / (2 * (N : ℝ) ^ 2) := rfl
    rw [this]; field_simp
  have hS : ∀ k : Fin (N + 1), scMin N d β ≤ N / (4 * β) * ∑ i, x (k.succAbove i) -
      d * (N * ∑ i, z (k.succAbove i) -
        (∑ i, ∑ j, Real.log ((z (k.succAbove i) + z (k.succAbove j)) / 2)) / 2 -
          (N : ℝ) ^ 2 * (r / 4 + 3 / 4) - 1 / 4) -
      ∑ i, ∑ j, Real.log |x (k.succAbove i) - x (k.succAbove j)| + (N : ℝ) ^ 2 * β * d := by
    intro k
    refine (scMin_le hN hβ hd (hyD k)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hF k) hd.le
    rw [scS, log_sum_erase, ← hW k]
    change N / (4 * β) * ∑ i, x (k.succAbove i) - _ -
      ∑ i, ∑ j, Real.log |x (k.succAbove i) - x (k.succAbove j)| + _ ≤ _
    linarith
  have hsum := sum_le_sum fun k (_ : k ∈ univ) ↦ hS k
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [sum_sum_succAbove, sum_sum_succAbove, pair_sum_succAbove fun i j ↦ Real.log |x i - x j|,
    pair_sum_succAbove fun i j ↦ Real.log ((z i + z j) / 2)] at hsum
  simp only [sub_self, abs_zero, Real.log_zero, sum_const_zero, add_zero, add_self_div_two] at hsum
  -- the action of the minimizer
  have hM : scMin (N + 1) d β = ((N : ℝ) + 1) / (4 * β) * a -
      d * ((N + 1) * b - L / 2 - ((N : ℝ) + 1) ^ 2 * (r / 4 + 3 / 4)) - G +
        ((N : ℝ) + 1) ^ 2 * β * d := by
    rw [hm.scMin_eq, scS, log_sum_erase, scF]
    have : scW (shift x r) = b / ((N + 1 : ℕ) : ℝ) - L / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) := rfl
    rw [this]
    push_cast
    field_simp
    ring
  -- the diagonal terms
  have hlog : ∑ i, Real.log (z i) ≤ b := sum_le_sum fun i _ ↦ by
    have := Real.log_le_sub_one_of_pos (hz0 i); linarith
  have hb0 : 0 ≤ b := sum_nonneg fun i _ ↦ (hz0 i).le
  have ha' : a / (4 * β) ≤ K / (4 * β) * (N + 1) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at ha; linarith
  have hr2 : d * (r / 4) * (N + 1) ≤ d * (1 / 4) * (N + 1) := by gcongr
  have hdl : d * ∑ i, Real.log (z i) ≤ d * b := mul_le_mul_of_nonneg_left hlog hd.le
  have hdb : 0 ≤ d * b := by positivity
  rw [hM]
  push_cast at hsum
  have e : N / (4 * β) * (N * a) = (N - 1) * (((N : ℝ) + 1) / (4 * β) * a) + a / (4 * β) := by
    field_simp; ring
  rw [e] at hsum
  nlinarith

/-! ### Convergence -/

/-- **The large-`N` limit of the minimal action exists**, for all `β, d > 0`. -/
theorem exists_tendsto_scMin (hβ : 0 < β) (hd : 0 < d) :
    ∃ f : ℝ, Tendsto (fun N ↦ scMin N d β / (N : ℝ) ^ 2) atTop (𝓝 f) := by
  obtain ⟨C, hC, hrec⟩ := scMin_recursion hβ hd
  set B := 1 / (4 * β) + 3 / 2 * d + 2 + β * d
  have hB : 0 < B := by positivity
  let v : ℕ → ℝ := fun n ↦
    scMin (n + 2) d β / (((n : ℝ) + 2) * (n + 1)) - C / (n + 1)
  have hv : Monotone v := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have h1 := hrec (n + 2) (by omega)
    push_cast at h1
    have e1 : v n = (((n : ℝ) + 2 + 1) * scMin (n + 2) d β - C * (n + 2 + 1) * (n + 2)) /
        ((n + 1) * (n + 2) * (n + 3)) := by simp only [v]; field_simp; ring
    have e2 : v (n + 1) = (((n : ℝ) + 2 - 1) * scMin (n + 2 + 1) d β - C * (n + 1) * (n + 3)) /
        ((n + 1) * (n + 2) * (n + 3)) := by
      simp only [v]; push_cast
      rw [show n + 1 + 2 = n + 2 + 1 by ring]
      field_simp; ring
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hbdd : BddAbove (Set.range v) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := scMin_le_mul_sq (N := n + 2) (by omega) hβ hd
    push_cast at h1
    change _ ≤ ((n : ℝ) + 2) ^ 2 * B at h1
    have h2 : scMin (n + 2) d β / (((n : ℝ) + 2) * (n + 1)) ≤ 2 * B := by
      rw [div_le_iff₀ (by positivity)]
      refine h1.trans ?_
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : ((n : ℝ) + 2) ^ 2 ≤ 2 * ((n + 2) * (n + 1)) := by nlinarith
      have := mul_le_mul_of_nonneg_right h3 hB.le
      linarith
    have h3 : 0 ≤ C / ((n : ℝ) + 1) := by positivity
    simp only [v]; linarith
  have hlim := tendsto_atTop_ciSup hv hbdd
  refine ⟨⨆ n, v n, (tendsto_add_atTop_iff_nat 2).1 ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have h3 := (hlim.add (h1.const_mul C)).mul (h2.const_sub 1)
  rw [mul_zero, add_zero, sub_zero, mul_one] at h3
  refine h3.congr fun n ↦ ?_
  simp only [v]
  push_cast
  field_simp
  ring

/-- The large-`N` limit of the minimal action divided by `N²`. -/
noncomputable def scFree (d β : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ scMin N d β / (N : ℝ) ^ 2

theorem tendsto_scFree (hβ : 0 < β) (hd : 0 < d) :
    Tendsto (fun N ↦ scMin N d β / (N : ℝ) ^ 2) atTop (𝓝 (scFree d β)) :=
  tendsto_nhds_limUnder (exists_tendsto_scMin hβ hd)

/-- **The transition is of first order for every `d > 4`**: the large-`N` limit of the minimal
effective action is not differentiable in `β` at `1/d`. -/
theorem simplicial_first_order (hd : 4 < d) : ¬ DifferentiableAt ℝ (scFree d) (1 / d) :=
  not_differentiableAt_limit_of_four_lt hd le_rfl fun _ hβ ↦ tendsto_scFree hβ (by linarith)

end LGT.OneLink
