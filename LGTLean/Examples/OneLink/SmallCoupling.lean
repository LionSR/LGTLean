/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.FixedCoupling

/-!
# Absolute convergence of the planar series of the one-link integral

`LGTLean.Examples.OneLink.FixedCoupling` gives the limit of `N⁻² log H_N(h, q)` of the one-link
integral `H_N` of `SU(N)` for every real source `h`, in terms of a parameter `K`. To identify it
with the series `h² / 4 - P(x)` of arXiv:2008.00773, equations `Hfunct_res` and `Px_def`, this
file sums double series in `x` and `s = h² / 4`.

The formal solution `LGT.OneLink.Param` of `LGTLean.Examples.OneLink.ClosedForm` contains two
series `u` and `W` with coefficients expressed by the numbers `Ω(k, m)` (`omega`). They converge
absolutely if `0 ≤ x ≤ y³`, `0 < y < 1` and `4 s < (1 - y)³` (`LGT.OneLink.Region`). This follows
from the bound `LGT.OneLink.omega_le` of `Ω` by binomial coefficients. So the polynomial relations
`LGT.OneLink.Param.W_relation` and `LGT.OneLink.Param.u_relation` between the formal series hold
for their sums. The conclusion is in `LGTLean.Examples.OneLink.SmallCouplingLimit`.

## Main definitions

* `LGT.OneLink.AbsConv`, `LGT.OneLink.AbsConv₂`: absolute convergence of a series in one and in
  two variables at a point. `LGT.OneLink.eval₂`: the sum of a double series.
* `LGT.OneLink.Region`: the region of convergence.

## Main results

* `LGT.OneLink.Region.conv_W`, `LGT.OneLink.Region.conv_u`: absolute convergence in the region.
* `LGT.OneLink.AbsConv₂.mul`: the sum of a product is the product of the sums.
-/

open Finset PowerSeries

open scoped Nat Topology

namespace LGT.OneLink

/-! ### Absolutely convergent series at a point -/

/-- `Σ |a_n| x^n`. -/
noncomputable def absSum (x : ℝ) (f : ℝ⟦X⟧) : ℝ := ∑' n, |coeff n f| * x ^ n

/-- Absolute convergence at `x`. -/
def AbsConv (x : ℝ) (f : ℝ⟦X⟧) : Prop := Summable fun n ↦ |coeff n f| * x ^ n

section OneVariable

variable {x : ℝ} {f g : ℝ⟦X⟧}

theorem absSum_nonneg (hx : 0 ≤ x) (f : ℝ⟦X⟧) : 0 ≤ absSum x f :=
  tsum_nonneg fun _ ↦ by positivity

theorem AbsConv.norm (hx : 0 ≤ x) (hf : AbsConv x f) :
    Summable fun n ↦ ‖coeff n f * x ^ n‖ :=
  hf.congr fun n ↦ by rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]

/-- The sum of two series which converge absolutely at `x ≥ 0` converges absolutely, and the sum of
absolute values is subadditive. -/
theorem AbsConv.add (hx : 0 ≤ x) (hf : AbsConv x f) (hg : AbsConv x g) :
    AbsConv x (f + g) ∧ absSum x (f + g) ≤ absSum x f + absSum x g := by
  have h (n : ℕ) : |coeff n (f + g)| * x ^ n ≤ |coeff n f| * x ^ n + |coeff n g| * x ^ n := by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  have hs : AbsConv x (f + g) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) h (Summable.add hf hg)
  exact ⟨hs, (hs.tsum_le_tsum h (Summable.add hf hg)).trans_eq (Summable.tsum_add hf hg)⟩

/-- The product of two series which converge absolutely at `x ≥ 0` converges absolutely, and the sum
of absolute values is submultiplicative. -/
theorem AbsConv.mul (hx : 0 ≤ x) (hf : AbsConv x f) (hg : AbsConv x g) :
    AbsConv x (f * g) ∧ absSum x (f * g) ≤ absSum x f * absSum x g := by
  have hf' : Summable fun n ↦ ‖|coeff n f| * x ^ n‖ := Summable.norm hf
  have hg' : Summable fun n ↦ ‖|coeff n g| * x ^ n‖ := Summable.norm hg
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg'
  have h (n : ℕ) : |coeff n (f * g)| * x ^ n ≤
      ∑ p ∈ antidiagonal n, |coeff p.1 f| * x ^ p.1 * (|coeff p.2 g| * x ^ p.2) := by
    rw [coeff_mul]
    calc |∑ p ∈ antidiagonal n, coeff p.1 f * coeff p.2 g| * x ^ n
        ≤ (∑ p ∈ antidiagonal n, |coeff p.1 f * coeff p.2 g|) * x ^ n :=
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun p hp ↦ ?_
          rw [← mem_antidiagonal.mp hp, pow_add, abs_mul]
          ring
  have hs : AbsConv x (f * g) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) h hsum.of_norm
  refine ⟨hs, (hs.tsum_le_tsum h hsum.of_norm).trans_eq ?_⟩
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg').symm

theorem abs_evalR_le (hx : 0 ≤ x) (hf : AbsConv x f) : |evalR f x| ≤ absSum x f := by
  have := norm_tsum_le_tsum_norm (hf.norm hx)
  refine this.trans_eq (tsum_congr fun n ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]

/-- Evaluation at `x ≥ 0` is multiplicative on absolutely convergent series. -/
theorem AbsConv.evalR_mul (hx : 0 ≤ x) (hf : AbsConv x f) (hg : AbsConv x g) :
    evalR (f * g) x = evalR f x * evalR g x := by
  rw [evalR, evalR, evalR,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.norm hx) (hg.norm hx)]
  refine tsum_congr fun m ↦ ?_
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

theorem AbsConv.evalR_add (hx : 0 ≤ x) (hf : AbsConv x f) (hg : AbsConv x g) :
    evalR (f + g) x = evalR f x + evalR g x := by
  simp only [evalR, map_add, add_mul]
  exact (hf.norm hx).of_norm.tsum_add (hg.norm hx).of_norm

theorem absConv_C (c : ℝ) : AbsConv x (C c) := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
  have : m ≠ 0 := by simpa using hm
  simp [coeff_C, this]

theorem absConv_X : AbsConv x X := by
  refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
  have : m ≠ 1 := by simpa using hm
  simp [coeff_X, this]

theorem AbsConv.sum {ι : Type*} (hx : 0 ≤ x) (s : Finset ι) {F : ι → ℝ⟦X⟧}
    (h : ∀ i ∈ s, AbsConv x (F i)) : AbsConv x (∑ i ∈ s, F i) ∧
      absSum x (∑ i ∈ s, F i) ≤ ∑ i ∈ s, absSum x (F i) ∧
      evalR (∑ i ∈ s, F i) x = ∑ i ∈ s, evalR (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simpa using absConv_C (x := x) 0
    · simp [absSum]
    · simp [evalR]
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    have h4 := h a (mem_insert_self _ _)
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    exact ⟨(h4.add hx h1).1, (h4.add hx h1).2.trans (by gcongr),
      by rw [h4.evalR_add hx h1, h3]⟩

end OneVariable

/-! ### Absolutely convergent double series at a point -/

/-- Absolute convergence of a series in `ℝ⟦x⟧⟦T⟧` at `(x, T) = (x, s)`. -/
def AbsConv₂ (x s : ℝ) (F : Biv) : Prop :=
  (∀ n, AbsConv x (coeff n F)) ∧ Summable fun n ↦ absSum x (coeff n F) * s ^ n

/-- The sum of a double series at `(x, s)`. -/
noncomputable def eval₂ (x s : ℝ) (F : Biv) : ℝ := ∑' n, evalR (coeff n F) x * s ^ n

section TwoVariables

variable {x s : ℝ} {F G : Biv}

theorem AbsConv₂.norm (hx : 0 ≤ x) (hs : 0 ≤ s) (hF : AbsConv₂ x s F) :
    Summable fun n ↦ ‖evalR (coeff n F) x * s ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hF.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_evalR_le hx (hF.1 n)) (by positivity)

/-- Sums of absolutely convergent double series converge absolutely, and evaluation is additive. -/
theorem AbsConv₂.add (hx : 0 ≤ x) (hs : 0 ≤ s) (hF : AbsConv₂ x s F) (hG : AbsConv₂ x s G) :
    AbsConv₂ x s (F + G) ∧ eval₂ x s (F + G) = eval₂ x s F + eval₂ x s G := by
  have h (n : ℕ) := (hF.1 n).add hx (hG.1 n)
  refine ⟨⟨fun n ↦ by rw [map_add]; exact (h n).1, ?_⟩, ?_⟩
  · refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (absSum_nonneg hx _) (by positivity)) (fun n ↦ ?_) (hF.2.add hG.2)
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (h n).2 (by positivity)
  · simp only [eval₂, map_add]
    rw [← (hF.norm hx hs).of_norm.tsum_add (hG.norm hx hs).of_norm]
    exact tsum_congr fun n ↦ by rw [(hF.1 n).evalR_add hx (hG.1 n), add_mul]

/-- Products of absolutely convergent double series converge absolutely, and evaluation is
multiplicative. -/
theorem AbsConv₂.mul (hx : 0 ≤ x) (hs : 0 ≤ s) (hF : AbsConv₂ x s F) (hG : AbsConv₂ x s G) :
    AbsConv₂ x s (F * G) ∧ eval₂ x s (F * G) = eval₂ x s F * eval₂ x s G := by
  have hm (p : ℕ × ℕ) := (hF.1 p.1).mul hx (hG.1 p.2)
  have h (n : ℕ) := AbsConv.sum hx (antidiagonal n)
    (F := fun p ↦ coeff p.1 F * coeff p.2 G) fun p _ ↦ (hm p).1
  have nn (F : Biv) (n : ℕ) : 0 ≤ absSum x (coeff n F) * s ^ n :=
    mul_nonneg (absSum_nonneg hx _) (by positivity)
  have hF' : Summable fun n ↦ ‖absSum x (coeff n F) * s ^ n‖ := Summable.norm hF.2
  have hG' : Summable fun n ↦ ‖absSum x (coeff n G) * s ^ n‖ := Summable.norm hG.2
  refine ⟨⟨fun n ↦ by rw [coeff_mul]; exact (h n).1, ?_⟩, ?_⟩
  · refine Summable.of_nonneg_of_le (nn _) (fun n ↦ ?_)
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hF' hG').of_norm
    rw [coeff_mul]
    calc absSum x (∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 G) * s ^ n
        ≤ (∑ p ∈ antidiagonal n, absSum x (coeff p.1 F) * absSum x (coeff p.2 G)) * s ^ n :=
          mul_le_mul_of_nonneg_right ((h n).2.1.trans (sum_le_sum fun p _ ↦ (hm p).2))
            (by positivity)
      _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun p hp ↦ ?_
          rw [← mem_antidiagonal.mp hp, pow_add]
          ring
  · rw [eval₂, eval₂, eval₂, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hF.norm hx hs) (hG.norm hx hs)]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_mul, (h n).2.2, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [(hF.1 p.1).evalR_mul hx (hG.1 p.2), ← mem_antidiagonal.mp hp, pow_add]
    ring

theorem absConv₂_C {f : ℝ⟦X⟧} (hf : AbsConv x f) :
    AbsConv₂ x s (C f) ∧ eval₂ x s (C f) = evalR f x := by
  have h0 : AbsConv x 0 := by simpa using absConv_C (x := x) 0
  refine ⟨⟨fun n ↦ by rw [coeff_C]; split_ifs <;> assumption, ?_⟩, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    have : m ≠ 0 := by simpa using hm
    simp [coeff_C, this, absSum]
  · rw [eval₂, tsum_eq_single 0 fun m hm ↦ by simp [coeff_C, hm, evalR]]
    simp

theorem absConv₂_X : AbsConv₂ x s X ∧ eval₂ x s X = s := by
  have h0 : AbsConv x 0 := by simpa using absConv_C (x := x) 0
  have h1 : AbsConv x 1 := by simpa using absConv_C (x := x) 1
  have e1 : evalR 1 x = 1 := by simpa using evalR_C 1 x
  refine ⟨⟨fun n ↦ by rw [coeff_X]; split_ifs <;> assumption, ?_⟩, ?_⟩
  · refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
    have : m ≠ 1 := by simpa using hm
    simp [coeff_X, this, absSum]
  · rw [eval₂, tsum_eq_single 1 fun m hm ↦ by simp [coeff_X, hm, evalR]]
    simp [e1]

end TwoVariables

/-! ### Bounds for the coefficients -/

/-- `(2 k + j + 1) Ω(k, j + 1) ≤ 4^k C(k + j + 1, j + 1) C(2 k + 1 + j, j)`. -/
theorem omega_le (k j : ℕ) : (2 * k + j + 1) * omega k (j + 1) ≤
    4 ^ k * ((k + (j + 1)).choose (j + 1) * (2 * k + 1 + j).choose j) := by
  have h1 : (∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) * (j + 1)! ≤ (k + (j + 1))! := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : k + 1 + (j + 1) = k + (j + 1) + 1 := by ring
      rw [prod_range_succ, e, Nat.factorial_succ (k + (j + 1)), Nat.cast_mul]
      have h2 : (j + 3 : ℝ) / 2 + k ≤ k + (j + 1) + 1 := by
        have : (0 : ℝ) ≤ j := by positivity
        linarith
      calc (∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) * ((j + 3) / 2 + k) * (j + 1)!
          = ((j + 3 : ℝ) / 2 + k) * ((∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) * (j + 1)!) := by ring
        _ ≤ (k + (j + 1) + 1) * (k + (j + 1))! := by gcongr
        _ = _ := by push_cast; ring
  have h2 : ((k + (j + 1)).choose (j + 1) : ℝ) = (k + (j + 1))! / (k ! * (j + 1)!) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left _ _), Nat.add_sub_cancel]
    ring
  have h3 : ((2 * k + 1 + j).choose j : ℝ) = (2 * k + 1 + j)! / ((2 * k + 1)! * j !) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left _ _), Nat.add_sub_cancel]
    ring
  have h4 : ((2 * k + 1 + j)! : ℝ) = (2 * k + j + 1) * (2 * k + j)! := by
    have : 2 * k + 1 + j = 2 * k + j + 1 := by ring
    rw [this, Nat.factorial_succ]; push_cast; ring
  have h5 : (k ! : ℝ) ≤ (k + 1)! := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  rw [omega_succ, h2, h3, h4]
  have h6 : (∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) ≤ (k + (j + 1))! / (j + 1)! := by
    rwa [le_div_iff₀ (by positivity)]
  have h7 : (0 : ℝ) ≤ ∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i) := prod_nonneg fun _ _ ↦ by positivity
  calc (2 * k + j + 1 : ℝ) * (4 ^ k * (∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) * (2 * k + j)! /
        (j ! * (k + 1)! * (2 * k + 1)!))
      = 4 ^ k * ((∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) / (k + 1)! *
        ((2 * k + j + 1) * (2 * k + j)! / ((2 * k + 1)! * j !))) := by field_simp
    _ ≤ 4 ^ k * ((k + (j + 1))! / (j + 1)! / k ! *
        ((2 * k + j + 1) * (2 * k + j)! / ((2 * k + 1)! * j !))) := by gcongr
    _ = _ := by field_simp

theorem omega_nonneg (k j : ℕ) : 0 ≤ omega k (j + 1) := by
  rw [omega_succ]
  have : (0 : ℝ) ≤ ∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i) := prod_nonneg fun _ _ ↦ by positivity
  positivity

/-- `C(k + i, i) y^i ≤ (1 - y)^{-(k + 1)}` for `0 ≤ y < 1`. -/
theorem choose_mul_pow_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (k i : ℕ) :
    ((k + i).choose i : ℝ) * y ^ i ≤ 1 / (1 - y) ^ (k + 1) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k
    (r := y) (by rwa [Real.norm_of_nonneg h0])
  have h2 := le_hasSum h i fun j _ ↦ by positivity
  rwa [add_comm i k, Nat.choose_symm_add] at h2

/-- The bound of a coefficient of `W` at `x ≤ y³`. -/
theorem omega_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1) (hxy : x ≤ y ^ 3)
    (k j : ℕ) : (2 * k + j + 1) * omega k (j + 1) * x ^ j ≤
      (4 ^ k * (1 / (1 - y) ^ (3 * k + 3)) / y) * y ^ j := by
  have hb : 0 < 1 - y := sub_pos.mpr hy1
  have h1 := choose_mul_pow_le hy0.le hy1 k (j + 1)
  have h2 := choose_mul_pow_le hy0.le hy1 (2 * k + 1) j
  have h3 : x ^ j ≤ (y ^ 3) ^ j := by gcongr
  have h4 := omega_nonneg k j
  calc (2 * k + j + 1) * omega k (j + 1) * x ^ j
      ≤ (4 ^ k * ((k + (j + 1)).choose (j + 1) * (2 * k + 1 + j).choose j)) * (y ^ 3) ^ j :=
        mul_le_mul (omega_le k j) h3 (by positivity) (by positivity)
    _ = 4 ^ k * ((((k + (j + 1)).choose (j + 1) : ℝ) * y ^ (j + 1)) *
        ((2 * k + 1 + j).choose j * y ^ j)) / y * y ^ j := by
        field_simp
        ring
    _ ≤ 4 ^ k * (1 / (1 - y) ^ (k + 1) * (1 / (1 - y) ^ (2 * k + 1 + 1))) / y * y ^ j := by
        gcongr
    _ = _ := by
        have e : 3 * k + 3 = k + 1 + (2 * k + 1 + 1) := by ring
        rw [one_div_mul_one_div, ← pow_add, e]

/-- If the coefficients of `F` satisfy `|F_{n m}| x^m ≤ D R^n y^m` with `0 ≤ y < 1` and `R s < 1`,
then `F` converges absolutely at `(x, s)`. -/
theorem absConv₂_of_le {x s y D R : ℝ} {F : Biv} (hx : 0 ≤ x) (hs : 0 ≤ s) (hy0 : 0 ≤ y)
    (hy1 : y < 1) (hR : 0 ≤ R) (hRs : R * s < 1)
    (h : ∀ n m, |coeff m (coeff n F)| * x ^ m ≤ D * R ^ n * y ^ m) : AbsConv₂ x s F := by
  have hg (n : ℕ) : Summable fun m ↦ D * R ^ n * y ^ m :=
    (summable_geometric_of_lt_one hy0 hy1).mul_left _
  have h1 (n : ℕ) : AbsConv x (coeff n F) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (h n) (hg n)
  refine ⟨h1, ?_⟩
  have h2 (n : ℕ) : absSum x (coeff n F) ≤ D * R ^ n * (1 - y)⁻¹ := by
    refine ((h1 n).tsum_le_tsum (h n) (hg n)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hy0 hy1]
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (absSum_nonneg hx _) (by positivity))
    (fun n ↦ mul_le_mul_of_nonneg_right (h2 n) (by positivity))
    (((summable_geometric_of_lt_one (by positivity) hRs).mul_left (D * (1 - y)⁻¹)).congr
      fun n ↦ ?_)
  rw [mul_pow]
  ring

/-- The region of convergence: `x ≤ y³`, `0 < y < 1` and `4 s < (1 - y)³`. -/
structure Region (x y s : ℝ) : Prop where
  /-- `x ≥ 0`. -/
  hx : 0 ≤ x
  /-- `y > 0`. -/
  hy0 : 0 < y
  /-- `y < 1`. -/
  hy1 : y < 1
  /-- `x ≤ y³`. -/
  hxy : x ≤ y ^ 3
  /-- `s ≥ 0`. -/
  hs : 0 ≤ s
  /-- `4 s < (1 - y)³`. -/
  hsy : 4 * s < (1 - y) ^ 3

namespace Region

variable {x y s : ℝ}

/-- The region contains with `s` every `s' ∈ [0, s]`. -/
theorem mono (r : Region x y s) {s' : ℝ} (h0 : 0 ≤ s') (h : s' ≤ s) : Region x y s' :=
  ⟨r.hx, r.hy0, r.hy1, r.hxy, h0, by linarith [r.hsy]⟩

theorem x_lt_one (r : Region x y s) : x < 1 :=
  r.hxy.trans_lt (pow_lt_one₀ r.hy0.le r.hy1 three_ne_zero)

theorem ratio_lt (r : Region x y s) : 4 / (1 - y) ^ 3 * s < 1 := by
  have : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr r.hy1) 3
  rw [div_mul_eq_mul_div, div_lt_one this]
  exact r.hsy

theorem one_le_ratio (r : Region x y s) : 1 ≤ 4 / (1 - y) ^ 3 := by
  have h0 : 0 < 1 - y := sub_pos.mpr r.hy1
  have h1 : 1 - y ≤ 1 := by linarith [r.hy0]
  have : (1 - y) ^ 3 ≤ 1 := pow_le_one₀ h0.le h1
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem bound_eq (r : Region x y s) (k : ℕ) : 4 ^ k * (1 / (1 - y) ^ (3 * k + 3)) / y =
    1 / ((1 - y) ^ 3 * y) * (4 / (1 - y) ^ 3) ^ k := by
  have h0 : 0 < 1 - y := sub_pos.mpr r.hy1
  have h1 := r.hy0
  rw [div_pow, ← pow_mul, pow_add]
  field_simp

/-- The series `W` converges absolutely in the region. -/
theorem conv_W (r : Region x y s) (P : Param) : AbsConv₂ x s P.W := by
  have h0 : 0 < 1 - y := sub_pos.mpr r.hy1
  have hx := r.hx
  have hy := r.hy0
  refine absConv₂_of_le (y := y) (D := 1 / ((1 - y) ^ 3 * y)) (R := 4 / (1 - y) ^ 3) hx r.hs
    hy.le r.hy1 (by positivity) r.ratio_lt fun n m ↦ ?_
  cases n with
  | zero =>
    have : coeff 0 P.W = 0 := by simp [Param.W, P.K_zero]
    rw [this]
    simp only [map_zero, abs_zero, zero_mul]
    positivity
  | succ k =>
    have h1 : (0 : ℝ) ≤ (2 * k + m + 1) * omega k (m + 1) :=
      mul_nonneg (by positivity) (omega_nonneg k m)
    rw [P.coeff_coeff_W_eq, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg h1]
    refine (omega_mul_pow_le hx hy r.hy1 r.hxy k m).trans ?_
    rw [r.bound_eq]
    have h2 : (4 / (1 - y) ^ 3) ^ k ≤ (4 / (1 - y) ^ 3) ^ (k + 1) :=
      pow_le_pow_right₀ r.one_le_ratio (Nat.le_succ k)
    gcongr

/-- The series `u` converges absolutely in the region. -/
theorem conv_u (r : Region x y s) (P : Param) : AbsConv₂ x s P.u := by
  have h0 : 0 < 1 - y := sub_pos.mpr r.hy1
  have hx := r.hx
  have hy := r.hy0
  refine absConv₂_of_le (y := y) (D := 1 / ((1 - y) ^ 3 * y) / y) (R := 4 / (1 - y) ^ 3) hx r.hs
    hy.le r.hy1 (by positivity) r.ratio_lt fun n m ↦ ?_
  rw [← P.sq_mul_limitSeries, coeff_C_mul, limitSeries, coeff_mk]
  cases m with
  | zero =>
    have h1 : |(n + 1 : ℝ) ^ 2 * (if n = 0 then 1 else 0)| ≤ 1 := by
      split_ifs with h
      · simp [h]
      · simp
    have h2 : 1 ≤ 1 / ((1 - y) ^ 3 * y) / y * (4 / (1 - y) ^ 3) ^ n := by
      have a1 : 1 ≤ (4 / (1 - y) ^ 3) ^ n := one_le_pow₀ r.one_le_ratio
      have a2 : (1 - y) ^ 3 ≤ 1 := pow_le_one₀ h0.le (by linarith)
      have a3 : 1 ≤ 1 / ((1 - y) ^ 3 * y) / y := by
        rw [div_div, le_div_iff₀ (by positivity), one_mul]
        have a4 : (1 - y) ^ 3 * y ≤ 1 := (mul_le_of_le_one_right (by positivity) r.hy1.le).trans a2
        exact (mul_le_of_le_one_right (by positivity) r.hy1.le).trans a4
      exact one_le_mul_of_one_le_of_one_le a3 a1
    simpa using h1.trans h2
  | succ j =>
    have h1 := omega_nonneg n j
    have e : (n + 1 : ℝ) ^ 2 * ((-1) ^ (j + 1) * omega n (j + 1) / ((n + 1 : ℕ) : ℝ)) =
        (-1) ^ (j + 1) * ((n + 1) * omega n (j + 1)) := by push_cast; field_simp
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
    have h2 := omega_mul_pow_le hx hy r.hy1 r.hxy n j
    rw [r.bound_eq] at h2
    have h3 : x ^ (j + 1) ≤ x ^ j := pow_le_pow_of_le_one hx r.x_lt_one.le (Nat.le_succ j)
    have h4 : (n + 1 : ℝ) ≤ 2 * n + j + 1 := by
      have : (0 : ℝ) ≤ n := by positivity
      have : (0 : ℝ) ≤ j := by positivity
      linarith
    calc (n + 1 : ℝ) * omega n (j + 1) * x ^ (j + 1)
        ≤ (2 * n + j + 1) * omega n (j + 1) * x ^ j := by gcongr
      _ ≤ _ := h2
      _ = _ := by field_simp; ring

end Region

/-! ### The relations between the sums -/

namespace Param

variable (P : Param)

theorem one_add_two_W : 1 + 2 * P.W = (1 + P.K) * P.p := by
  rw [W]; linear_combination -P.hp

theorem one_add_xx_mul : 1 + xx * (1 + 2 * P.W) = ((1 - P.K) + xx * (1 + P.K)) * P.p := by
  rw [one_add_two_W]; linear_combination -P.hp

/-- With `w = 1 + 2 W`, the formal series satisfy `4 T w² = (w² - 1) (1 + x w)²`, where `T` is the
second variable. -/
theorem W_relation : 4 * X * (1 + 2 * P.W) ^ 2 =
    ((1 + 2 * P.W) ^ 2 - 1) * (1 + xx * (1 + 2 * P.W)) ^ 2 := by
  rw [one_add_xx_mul, one_add_two_W]
  have h1 : ((1 + P.K) * P.p) ^ 2 - 1 = 4 * P.K * P.p ^ 2 := by
    linear_combination (P.p * (1 - P.K) + 1) * P.hp
  have h2 : P.p ^ 2 * (1 - P.K) ^ 2 = 1 := by
    linear_combination (P.p * (1 - P.K) + 1) * P.hp
  rw [h1]
  linear_combination -4 * P.p ^ 4 * P.eq - 4 * X * (1 + P.K) ^ 2 * P.p ^ 2 * h2

/-- The formal series satisfy `u (1 + x (1 + 2 W)) = 1`. -/
theorem u_relation : P.u * (1 + xx * (1 + 2 * P.W)) = 1 := by
  rw [one_add_xx_mul, u]
  linear_combination P.r * ((1 - P.K) + xx * (1 + P.K)) * P.hp + P.hr

end Param

end LGT.OneLink
