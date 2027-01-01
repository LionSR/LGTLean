/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Walsh coefficients of the maximally coupled magnetic term

In the `U(1)` lattice gauge theory in `2 + 1` dimensions, with the magnetic Gauss law solved, the
magnetic energy contains the term `cos (B_1 + ⋯ + B_N)`, which couples all `N` plaquettes. In
arXiv:2211.10497v1 (`main_arxiv_submission_v1.tex`) every `B` has the values `-b + l * (2 * b / 2
^ n)`, `0 ≤ l < 2 ^ n`, on `n` qubits (line 167), with `b ≤ π`. A time step is a product of
rotations, one for each Walsh function, and rotations by an angle below a cutoff are dropped.

* `abs_coeff`: **the absolute value of every Walsh coefficient.** It is a product over the qubits.
* `sum_abs_coeff_le`, `le_sum_abs_coeff`, `one_lt_growth`: the sum `‖a‖₁` of the absolute values
  is between `(G ^ N - |D| ^ N) / 2` and `G ^ N`, where `|D| ≤ 1 < G` do not depend on `N`. So
  **it grows exponentially in the number of plaquettes, with the exact rate `G`**. The source
  found the growth numerically for `N * n ≤ 21` and was "unable to show" it analytically (line
  728).
* `card_kept_le`: the number of the rotations kept is at most `(2 δt / (g² θ_min))²`, **for every
  `N` and `n`**; `eventually_kept_eq_empty`: for large `N` **none is kept**. For `θ_min / δt`
  fixed the source reads a polynomial scaling in `N` from `N ≤ 6` (line 953); it does not persist
  for large `N`.

The case `n = 1`, `b = π` is excluded by the condition `b / 2 ^ n < π / 2` where it is needed:
there the sum does not grow. The source counts CNOT gates, here the rotations are counted.
-/

open Finset Filter Real

noncomputable section

namespace LGT.DualMagneticTerm

/-! ### A cosine of a sum of spins -/

section General

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The eigenvalue of the Pauli matrix `Z` on a qubit. -/
def sgn (β : Bool) : ℝ := if β then -1 else 1

/-- The coefficient of the Walsh function of the set `S` of qubits. -/
def walshCoeff (f : (Q → Bool) → ℝ) (S : Finset Q) : ℝ :=
  (∑ x, f x * ∏ q ∈ S, sgn (x q)) / 2 ^ Fintype.card Q

theorem walshCoeff_cos (φ : ℝ) (θ : Q → ℝ) (S : Finset Q) :
    walshCoeff (fun x ↦ cos (φ + ∑ q, θ q * sgn (x q))) S =
      (Complex.exp (φ * Complex.I) *
        ∏ q, if q ∈ S then sin (θ q) * Complex.I else (cos (θ q) : ℂ)).re := by
  have h1 (q : Q) : ∑ β : Bool, Complex.exp (θ q * sgn β * Complex.I) *
      (if q ∈ S then (sgn β : ℂ) else 1) =
        2 * if q ∈ S then sin (θ q) * Complex.I else (cos (θ q) : ℂ) := by
    split_ifs <;> simp [sgn, Complex.exp_mul_I] <;> ring
  have h2 : (∏ q, if q ∈ S then sin (θ q) * Complex.I else (cos (θ q) : ℂ)) =
      (∑ x : Q → Bool, ∏ q, Complex.exp (θ q * sgn (x q) * Complex.I) *
        (if q ∈ S then (sgn (x q) : ℂ) else 1)) / 2 ^ Fintype.card Q := by
    rw [← Fintype.prod_sum fun q β ↦ Complex.exp (θ q * sgn β * Complex.I) *
      (if q ∈ S then (sgn β : ℂ) else 1), prod_congr rfl fun q _ ↦ h1 q, prod_mul_distrib,
      prod_const, card_univ, mul_div_cancel_left₀ _ (by positivity)]
  rw [h2, walshCoeff, mul_div_assoc', mul_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib, ← Complex.exp_sum, prod_ite_mem, univ_inter, ← mul_assoc, ← Complex.exp_add,
    ← sum_mul, ← add_mul, ← Complex.ofReal_prod, Complex.re_mul_ofReal]
  congr 1
  rw [← Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

theorem abs_walshCoeff_cos (φ : ℝ) {θ : Q → ℝ} (h0 : ∀ q, 0 ≤ sin (θ q)) (h1 : ∀ q, 0 ≤ cos (θ q))
    (S : Finset Q) : |walshCoeff (fun x ↦ cos (φ + ∑ q, θ q * sgn (x q))) S| =
      (∏ q ∈ S, sin (θ q)) * (∏ q ∈ univ \ S, cos (θ q)) *
        if Even #S then |cos φ| else |sin φ| := by
  have h2 : (∏ q, if q ∈ S then sin (θ q) * Complex.I else (cos (θ q) : ℂ)) =
      (((∏ q ∈ S, sin (θ q)) * ∏ q ∈ univ \ S, cos (θ q) : ℝ) : ℂ) * Complex.I ^ #S := by
    rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, prod_mul_distrib,
      prod_const]
    push_cast
    ring
  rw [walshCoeff_cos, h2, mul_left_comm, Complex.re_ofReal_mul, abs_mul,
    abs_of_nonneg (mul_nonneg (prod_nonneg fun q _ ↦ h0 q) (prod_nonneg fun q _ ↦ h1 q))]
  congr 1
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' #S
  all_goals
    simp only [hk, pow_succ, pow_mul, pow_zero, one_mul, Complex.I_mul_I]
    rcases neg_one_pow_eq_or ℂ k with h | h <;>
      simp [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end General

/-! ### The magnetic term -/

variable {N n : ℕ} {b : ℝ}

/-- The value `-b + l * (2 * b / 2 ^ n)` of `B`, where the qubits are the binary digits of `l`. -/
def fieldValue (b : ℝ) (x : Fin n → Bool) : ℝ :=
  -b + (∑ m, if x m then 2 ^ m.val else 0 : ℕ) * (2 * b / 2 ^ n)

/-- **The magnetic term** `cos (B_1 + ⋯ + B_N)` of `N` plaquettes with `n` qubits each. -/
def magneticTerm (N n : ℕ) (b : ℝ) (x : Fin N × Fin n → Bool) : ℝ :=
  cos (∑ p, fieldValue b fun m ↦ x (p, m))

/-- The coefficients `a_S` of the magnetic term. -/
def coeff (N n : ℕ) (b : ℝ) (S : Finset (Fin N × Fin n)) : ℝ := walshCoeff (magneticTerm N n b) S

/-- The angle `b 2 ^ m / 2 ^ n` of a qubit. -/
def angle (b : ℝ) (m : Fin n) : ℝ := b * 2 ^ m.val / 2 ^ n

theorem fieldValue_eq (b : ℝ) (x : Fin n → Bool) :
    fieldValue b x = -(b / 2 ^ n + ∑ m, angle b m * sgn (x m)) := by
  have h1 : ∑ m : Fin n, (2 : ℝ) ^ m.val = 2 ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (2 : ℝ) ^ m), geom_sum_eq (by norm_num)]; norm_num
  have h2 (m : Fin n) : angle b m * sgn (x m) =
      b / 2 ^ n * 2 ^ m.val - 2 * b / 2 ^ n * if x m then 2 ^ m.val else 0 := by
    unfold angle sgn; split_ifs <;> ring
  rw [fieldValue, sum_congr rfl fun m _ ↦ h2 m, sum_sub_distrib, ← mul_sum, ← mul_sum, h1]
  push_cast
  field_simp
  ring

theorem magneticTerm_eq (N n : ℕ) (b : ℝ) : magneticTerm N n b =
    fun x ↦ cos (N * (b / 2 ^ n) + ∑ q : Fin N × Fin n, angle b q.2 * sgn (x q)) := by
  funext x
  simp only [magneticTerm, fieldValue_eq, sum_neg_distrib, cos_neg, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]

theorem angle_mem (h0 : 0 < b) (hb : b ≤ π) (m : Fin n) : 0 < angle b m ∧ angle b m ≤ π / 2 := by
  refine ⟨by unfold angle; positivity, ?_⟩
  have h1 : (2 : ℝ) * 2 ^ m.val ≤ 2 ^ n := by
    rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two m.isLt
  rw [angle, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [mul_le_mul hb h1 (by positivity) pi_pos.le]

theorem trig_nonneg (h0 : 0 < b) (hb : b ≤ π) (m : Fin n) :
    0 < sin (angle b m) ∧ 0 ≤ cos (angle b m) := by
  obtain ⟨h1, h2⟩ := angle_mem h0 hb m
  exact ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos]),
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2⟩

/-- **The Walsh coefficients of the magnetic term.** -/
theorem abs_coeff (h0 : 0 < b) (hb : b ≤ π) (S : Finset (Fin N × Fin n)) : |coeff N n b S| =
    (∏ q ∈ S, sin (angle b q.2)) * (∏ q ∈ univ \ S, cos (angle b q.2)) *
      if Even #S then |cos (N * (b / 2 ^ n))| else |sin (N * (b / 2 ^ n))| := by
  rw [coeff, magneticTerm_eq]
  have h1 (q : Fin N × Fin n) := trig_nonneg h0 hb q.2
  exact abs_walshCoeff_cos (N * (b / 2 ^ n)) (fun q ↦ (h1 q).1.le) (fun q ↦ (h1 q).2) S

/-! ### The sum of the absolute values -/

/-- The growth rate `G` of the sum for one plaquette. -/
def growth (n : ℕ) (b : ℝ) : ℝ := ∏ m : Fin n, (cos (angle b m) + sin (angle b m))

/-- The smaller rate `D`. -/
def smallRate (n : ℕ) (b : ℝ) : ℝ := ∏ m : Fin n, (cos (angle b m) - sin (angle b m))

theorem sum_prod_eq (u v : Fin n → ℝ) : ∑ S : Finset (Fin N × Fin n),
    (∏ q ∈ S, u q.2) * ∏ q ∈ univ \ S, v q.2 = (∏ m, (v m + u m)) ^ N := by
  rw [← powerset_univ, ← prod_add, Fintype.prod_prod_type]
  simp only [add_comm, prod_const, card_univ, Fintype.card_fin]

theorem weight_nonneg (h0 : 0 < b) (hb : b ≤ π) (S : Finset (Fin N × Fin n)) :
    0 ≤ (∏ q ∈ S, sin (angle b q.2)) * ∏ q ∈ univ \ S, cos (angle b q.2) :=
  mul_nonneg (prod_nonneg fun q _ ↦ (trig_nonneg h0 hb q.2).1.le)
    (prod_nonneg fun q _ ↦ (trig_nonneg h0 hb q.2).2)

theorem abs_coeff_le (h0 : 0 < b) (hb : b ≤ π) (S : Finset (Fin N × Fin n)) : |coeff N n b S| ≤
    (∏ q ∈ S, sin (angle b q.2)) * ∏ q ∈ univ \ S, cos (angle b q.2) := by
  rw [abs_coeff h0 hb]
  refine mul_le_of_le_one_right (weight_nonneg h0 hb S) ?_
  split_ifs
  exacts [abs_cos_le_one _, abs_sin_le_one _]

/-- **The upper bound** `‖a‖₁ ≤ G ^ N`. -/
theorem sum_abs_coeff_le (h0 : 0 < b) (hb : b ≤ π) :
    ∑ S, |coeff N n b S| ≤ growth n b ^ N :=
  (sum_le_sum fun S _ ↦ abs_coeff_le h0 hb S).trans_eq
    (sum_prod_eq (fun m ↦ sin (angle b m)) fun m ↦ cos (angle b m))

/-- **The lower bound** `(G ^ N - |D| ^ N) / 2 ≤ ‖a‖₁`. -/
theorem le_sum_abs_coeff (h0 : 0 < b) (hb : b ≤ π) :
    (growth n b ^ N - |smallRate n b| ^ N) / 2 ≤ ∑ S, |coeff N n b S| := by
  set w : Finset (Fin N × Fin n) → ℝ := fun S ↦
    (∏ q ∈ S, sin (angle b q.2)) * ∏ q ∈ univ \ S, cos (angle b q.2) with hw
  have h1 : ∑ S, w S = growth n b ^ N :=
    sum_prod_eq (fun m ↦ sin (angle b m)) fun m ↦ cos (angle b m)
  have h2 : ∑ S, (-1) ^ #S * w S = smallRate n b ^ N := by
    refine Eq.trans (sum_congr rfl fun S _ ↦ ?_)
      (sum_prod_eq (fun m ↦ -sin (angle b m)) fun m ↦ cos (angle b m))
    rw [prod_neg, hw, mul_assoc]
  set c := |cos (N * (b / 2 ^ n))|
  set s := |sin (N * (b / 2 ^ n))|
  have h3 : ∑ S, |coeff N n b S| = (c + s) / 2 * ∑ S, w S + (c - s) / 2 * ∑ S, (-1) ^ #S * w S := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [abs_coeff h0 hb]
    split_ifs with h
    · rw [h.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring
  have h4 : |smallRate n b ^ N| ≤ growth n b ^ N := by
    rw [← h1, ← h2]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun S _ ↦ ?_)
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (weight_nonneg h0 hb S)]
  have h5 : c ^ 2 + s ^ 2 = 1 := by rw [sq_abs, sq_abs, cos_sq_add_sin_sq]
  have hc : 0 ≤ c := abs_nonneg _
  have hs : 0 ≤ s := abs_nonneg _
  have h6 : 1 ≤ c + s := by nlinarith
  have h7 : -((c + s) * |smallRate n b ^ N|) ≤ (c - s) * smallRate n b ^ N := by
    have : |(c - s) * smallRate n b ^ N| ≤ (c + s) * |smallRate n b ^ N| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    exact (abs_le.1 this).1
  rw [h3, h1, h2, ← abs_pow]
  nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h4)]

/-- **The rate is larger than one**, so the sum grows exponentially in the number of plaquettes. -/
theorem one_lt_growth [NeZero n] (h0 : 0 < b) (hb : b ≤ π) (h : b / 2 ^ n < π / 2) :
    1 < growth n b := by
  have h1 (m : Fin n) : 1 ≤ cos (angle b m) + sin (angle b m) := by
    obtain ⟨h1, h2⟩ := trig_nonneg h0 hb m
    nlinarith [cos_sq_add_sin_sq (angle b m), mul_nonneg h1.le h2]
  have h2 : 0 < cos (angle b (0 : Fin n)) := cos_pos_of_mem_Ioo
    ⟨by linarith [(angle_mem h0 hb (0 : Fin n)).1, pi_pos], by simpa [angle] using h⟩
  have h3 := (trig_nonneg h0 hb (0 : Fin n)).1
  refine (prod_const_one (s := univ)).symm.trans_lt (prod_lt_prod₀
    (fun _ _ ↦ one_pos) (fun m _ ↦ h1 m)
    ⟨0, mem_univ _, ?_⟩)
  nlinarith [cos_sq_add_sin_sq (angle b (0 : Fin n)), mul_pos h2 h3]

theorem abs_smallRate_le (h0 : 0 < b) (hb : b ≤ π) : |smallRate n b| ≤ 1 := by
  rw [smallRate, abs_prod]
  refine prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ ?_
  obtain ⟨h1, h2⟩ := trig_nonneg h0 hb m
  exact abs_le.2 ⟨by linarith [sin_le_one (angle b m)], by linarith [cos_le_one (angle b m)]⟩

/-! ### The rotations above a cutoff -/

/-- The rotations of a time step `δt` that are kept: the angle `2 δt a_S / g²` is at least `θ`. -/
def kept (N n : ℕ) (b g δt θ : ℝ) : Finset (Finset (Fin N × Fin n)) :=
  univ.filter fun S ↦ θ ≤ |2 * (δt / g ^ 2 * coeff N n b S)|

/-- **The number of rotations kept is bounded**, for every number of plaquettes and qubits. -/
theorem card_kept_le (h0 : 0 < b) (hb : b ≤ π) (g δt : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (#(kept N n b g δt θ) : ℝ) ≤ (2 * δt / (g ^ 2 * θ)) ^ 2 := by
  have h1 : ∑ S, coeff N n b S ^ 2 ≤ 1 := by
    refine (sum_le_sum fun S _ ↦ ?_).trans_eq ((sum_prod_eq (N := N)
      (fun m : Fin n ↦ sin (angle b m) ^ 2) fun m ↦ cos (angle b m) ^ 2).trans (by simp))
    rw [← sq_abs, prod_pow, prod_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeff_le h0 hb S) 2
  have h2 : #(kept N n b g δt θ) * θ ^ 2 ≤ (2 * δt / g ^ 2) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc _ ≤ ∑ S ∈ kept N n b g δt θ, (2 * δt / g ^ 2) ^ 2 * coeff N n b S ^ 2 :=
          sum_le_sum fun S hS ↦ by
            rw [← mul_pow, ← sq_abs (_ * _)]
            refine pow_le_pow_left₀ hθ.le ((mem_filter.1 hS).2.trans_eq (congrArg _ ?_)) 2
            ring
      _ ≤ ∑ S, (2 * δt / g ^ 2) ^ 2 * coeff N n b S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun S ↦ by positivity
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) h1
  rwa [← div_div, div_pow _ θ, le_div_iff₀ (by positivity)]

/-- **For a large number of plaquettes no rotation is kept.** -/
theorem eventually_kept_eq_empty [NeZero n] (h0 : 0 < b) (hb : b ≤ π) (h : b / 2 ^ n < π / 2)
    (g δt : ℝ) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ N in atTop, kept N n b g δt θ = ∅ := by
  set M : Fin n → ℝ := fun m ↦ max (sin (angle b m)) (cos (angle b m))
  have hM (m : Fin n) : 0 < M m := (trig_nonneg h0 hb m).1.trans_le (le_max_left _ _)
  have hr : ∏ m, M m < 1 := by
    have h1 := (trig_nonneg h0 hb (0 : Fin n)).1
    have h2 : 0 < cos (angle b (0 : Fin n)) := cos_pos_of_mem_Ioo
      ⟨by linarith [(angle_mem h0 hb (0 : Fin n)).1, pi_pos], by simpa [angle] using h⟩
    have h4 := cos_sq_add_sin_sq (angle b (0 : Fin n))
    exact (prod_lt_prod₀ (fun m _ ↦ hM m) (fun m _ ↦ max_le (sin_le_one _) (cos_le_one _))
      ⟨0, mem_univ _, max_lt (by nlinarith) (by nlinarith)⟩).trans_eq prod_const_one
  have h2 (N : ℕ) (S : Finset (Fin N × Fin n)) : |coeff N n b S| ≤ (∏ m, M m) ^ N := by
    have h5 : ∏ q : Fin N × Fin n, M q.2 = (∏ m, M m) ^ N := by simp [Fintype.prod_prod_type]
    rw [← h5, ← prod_sdiff (subset_univ S), mul_comm (∏ q ∈ univ \ S, _)]
    refine (abs_coeff_le h0 hb S).trans (mul_le_mul
      (prod_le_prod₀ (fun q _ ↦ (trig_nonneg h0 hb q.2).1.le) fun q _ ↦ le_max_left _ _)
      (prod_le_prod₀ (fun q _ ↦ (trig_nonneg h0 hb q.2).2) fun q _ ↦ le_max_right _ _)
      (prod_nonneg fun q _ ↦ (trig_nonneg h0 hb q.2).2) (prod_nonneg fun q _ ↦ (hM q.2).le))
  have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (prod_nonneg fun m _ ↦ (hM m).le) hr).const_mul |2 * (δt / g ^ 2)|
  rw [mul_zero] at h3
  filter_upwards [h3.eventually_lt_const hθ] with N hN
  refine filter_eq_empty_iff.2 fun S _ ↦ not_le.2 ?_
  rw [← mul_assoc, abs_mul]
  exact (mul_le_mul_of_nonneg_left (h2 N S) (abs_nonneg _)).trans_lt hN

end LGT.DualMagneticTerm
