/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two levels from a cut of the configurations

Let `M` be a real symmetric matrix on a finite set of configurations, nonnegative outside of the
diagonal, and `Ω > 0` with `M Ω = l Ω`. So `l` is the largest eigenvalue. Let `A` be a set of
configurations.

* `LGT.CutLevels.cutTop`: the largest mean of `M` in the normalized functions supported in `A`.
* `LGT.CutLevels.le_cutTop`: **the cost of a cut**: if `W` contains the two ends of every entry of
  `M` between `A` and its complement, has at most the part `ε` of the weight of `Ω²`, the sums of
  the rows are at most `R`, and `A` has at least half of the weight, then `cutTop ≥ l - R ε`.
* `LGT.CutLevels.exists_two_levels`: **if `cutTop ≥ l - ε` for `A` and a disjoint set, then there
  are two orthonormal functions, with disjoint supports, such that the mean of `M` is at least
  `l - 2 ε` in all combinations.** No estimate of the matrix element between them is needed, since
  `l` is the largest mean.
* `LGT.CutLevels.exists_crossing`: for `M + t D`, `D` diagonal, the two numbers are continuous in
  `t`, so they are equal at some `t`, if their order changes.
-/

open Finset Matrix

noncomputable section

namespace LGT.CutLevels

variable {X : Type*} [Fintype X]

/-- The quadratic form. -/
def form (M : Matrix X X ℝ) (v : X → ℝ) : ℝ := ∑ x, v x * (M *ᵥ v) x

theorem form_eq (M : Matrix X X ℝ) (v : X → ℝ) : form M v = ∑ x, ∑ y, M x y * (v x * v y) := by
  simp only [form, mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

theorem continuous_form (M : Matrix X X ℝ) : Continuous (form M) := by
  have h1 : form M = fun v ↦ ∑ x, ∑ y, M x y * (v x * v y) := funext (form_eq M)
  rw [h1]
  fun_prop

/-- The normalized functions supported in `A`. -/
def unitOn (A : Set X) : Set (X → ℝ) := {v | ∑ x, v x ^ 2 = 1 ∧ ∀ x ∉ A, v x = 0}

theorem isCompact_unitOn (A : Set X) : IsCompact (unitOn A) := by
  refine (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun v hv x _ ↦ ?_
  · have h1 : Continuous fun v : X → ℝ ↦ ∑ x, v x ^ 2 := by fun_prop
    have h2 : unitOn A = {v : X → ℝ | ∑ x, v x ^ 2 = 1} ∩ ⋂ x ∈ Aᶜ, {v | v x = 0} := by
      ext v
      simp [unitOn]
    rw [h2]
    exact (isClosed_eq h1 continuous_const).inter (isClosed_biInter fun x _ ↦
      isClosed_eq (continuous_apply x) continuous_const)
  · have h1 : v x ^ 2 ≤ 1 := hv.1 ▸ single_le_sum (fun y _ ↦ sq_nonneg (v y)) (mem_univ x)
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)

theorem unitOn_nonempty [DecidableEq X] {A : Set X} (hA : A.Nonempty) : (unitOn A).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨Pi.single x 1, ?_, fun y hy ↦
    Pi.single_eq_of_ne (fun h : y = x ↦ hy (by rw [h]; exact hx)) _⟩
  rw [sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
  simp

/-- **The largest mean in the functions supported in `A`.** -/
def cutTop (M : Matrix X X ℝ) (A : Set X) : ℝ := sSup (form M '' unitOn A)

theorem exists_cutTop [DecidableEq X] (M : Matrix X X ℝ) {A : Set X} (hA : A.Nonempty) :
    ∃ v ∈ unitOn A, form M v = cutTop M A ∧ ∀ u ∈ unitOn A, form M u ≤ cutTop M A := by
  have h1 := (isCompact_unitOn A).image (continuous_form M)
  obtain ⟨v, hv, h2⟩ := h1.sSup_mem ((unitOn_nonempty hA).image _)
  exact ⟨v, hv, h2, fun u hu ↦ le_csSup h1.bddAbove ⟨u, hu, rfl⟩⟩

theorem form_smul (M : Matrix X X ℝ) (c : ℝ) (v : X → ℝ) : form M (c • v) = c ^ 2 * form M v := by
  simp only [form, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

/-- A function that is not normalized. -/
theorem form_le [DecidableEq X] (M : Matrix X X ℝ) {A : Set X} (hA : A.Nonempty) {u : X → ℝ}
    (hu : ∀ x ∉ A, u x = 0) : form M u ≤ cutTop M A * ∑ x, u x ^ 2 := by
  obtain ⟨-, -, -, h1⟩ := exists_cutTop M hA
  rcases (sum_nonneg fun x (_ : x ∈ univ) ↦ sq_nonneg (u x)).eq_or_lt with h2 | h2
  · have h3 : u = 0 := funext fun x ↦ by
      have := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg (u x)).1 h2.symm x (mem_univ x)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    subst h3
    simp [form]
  · set N := ∑ x, u x ^ 2 with hN
    have h3 : (√N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt h2.le]
    have h4 := h1 ((√N)⁻¹ • u) ⟨by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h3, ← mul_sum]
      exact inv_mul_cancel₀ h2.ne', fun x hx ↦ by simp [hu x hx]⟩
    rwa [form_smul, h3, inv_mul_le_iff₀ h2, mul_comm] at h4

/-! ### The cost of a cut -/

open scoped Classical in
/-- **The cost of a cut.** -/
theorem form_cut_ge {M : Matrix X X ℝ} (hM : ∀ x y, M x y = M y x) {Ω : X → ℝ} {l R : ℝ}
    (hpos : ∀ x y, 0 ≤ M x y) (hl : M *ᵥ Ω = l • Ω) (hR : ∀ x, ∑ y, M x y ≤ R) (A W : Set X)
    (hW : ∀ x ∈ A, ∀ y ∉ A, M x y ≠ 0 → x ∈ W ∧ y ∈ W) :
    l * ∑ x with x ∈ A, Ω x ^ 2 - R / 2 * ∑ x with x ∈ W, Ω x ^ 2 ≤
      form M fun x ↦ if x ∈ A then Ω x else 0 := by
  set χ : X → ℝ := fun x ↦ if x ∈ A then 1 else 0 with hχ
  set ω : X → ℝ := fun x ↦ if x ∈ W then 1 else 0 with hω
  have hχ0 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦ by simp only [hχ]; split_ifs <;> norm_num
  have h0 : (fun x ↦ if x ∈ A then Ω x else 0) = fun x ↦ χ x * Ω x := funext fun x ↦ by
    simp only [hχ]; split_ifs <;> simp
  have h1 : ∑ x with x ∈ A, Ω x ^ 2 = ∑ x, χ x * Ω x ^ 2 := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ ↦ by simp only [hχ]; split_ifs <;> simp
  have h2 : ∑ x with x ∈ W, Ω x ^ 2 = ∑ x, ω x * Ω x ^ 2 := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ ↦ by simp only [hω]; split_ifs <;> simp
  -- the part between `A` and its complement
  have h3 : form M (fun x ↦ χ x * Ω x) = l * ∑ x, χ x * Ω x ^ 2 -
      ∑ x, ∑ y, M x y * (χ x * (1 - χ y)) * (Ω x * Ω y) := by
    have h4 : l * ∑ x, χ x * Ω x ^ 2 = ∑ x, ∑ y, M x y * χ x * (Ω x * Ω y) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      have h5 := congrFun hl x
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h5
      calc _ = χ x * Ω x * (l * Ω x) := by ring
        _ = _ := by
          rw [← h5, mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
    rw [form_eq, h4, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ ↦ by ring
  have h4 : ∀ x y, M x y * (χ x * (1 - χ y)) * (Ω x * Ω y) ≤
      M x y * (χ x * ω x * Ω x ^ 2) / 2 + M y x * ((1 - χ y) * ω y * Ω y ^ 2) / 2 := fun x y ↦ by
    by_cases hx : x ∈ A ∧ y ∉ A ∧ M x y ≠ 0
    · obtain ⟨hx, hy, h5⟩ := hx
      obtain ⟨h6, h7⟩ := hW x hx y hy h5
      simp only [hχ, hω, hx, hy, h6, h7, ite_true, ite_false, hM y x]
      nlinarith [mul_nonneg (hpos x y) (sq_nonneg (Ω x - Ω y))]
    · have h5 : M x y * (χ x * (1 - χ y)) = 0 := by
        by_cases h6 : x ∈ A
        · by_cases h7 : y ∈ A
          · simp [hχ, h7]
          · have h8 : M x y = 0 := by
              by_contra h8
              exact hx ⟨h6, h7, h8⟩
            simp [h8]
        · simp [hχ, h6]
      rw [h5, zero_mul]
      have h6 : ∀ x, 0 ≤ ω x := fun x ↦ by simp only [hω]; split_ifs <;> norm_num
      have h7 := sub_nonneg.2 (hχ0 y).2
      have h8 := hpos x y
      have h9 := hpos y x
      have := (hχ0 x).1
      have := h6 x
      have := h6 y
      positivity
  have h5 : ∀ c : X → ℝ, (∀ x, 0 ≤ c x) → ∑ x, ∑ y, M x y * c x / 2 ≤ R / 2 * ∑ x, c x :=
    fun c hc ↦ by
      rw [mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← sum_div, ← sum_mul]
      have := mul_le_mul_of_nonneg_right (hR x) (hc x)
      linarith
  have hω0 : ∀ x, 0 ≤ ω x := fun x ↦ by simp only [hω]; split_ifs <;> norm_num
  have h6 : ∑ x, ∑ y, M x y * (χ x * (1 - χ y)) * (Ω x * Ω y) ≤ R / 2 * ∑ x, ω x * Ω x ^ 2 := by
    calc _ ≤ ∑ x, ∑ y, (M x y * (χ x * ω x * Ω x ^ 2) / 2 +
          M y x * ((1 - χ y) * ω y * Ω y ^ 2) / 2) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h4 x y
      _ = ∑ x, ∑ y, M x y * (χ x * ω x * Ω x ^ 2) / 2 +
          ∑ y, ∑ x, M y x * ((1 - χ y) * ω y * Ω y ^ 2) / 2 := by
          simp only [sum_add_distrib]
          congr 1
          exact sum_comm
      _ ≤ R / 2 * ∑ x, χ x * ω x * Ω x ^ 2 + R / 2 * ∑ x, (1 - χ x) * ω x * Ω x ^ 2 :=
          add_le_add (h5 _ fun x ↦ mul_nonneg (mul_nonneg (hχ0 x).1 (hω0 x)) (sq_nonneg _))
            (h5 _ fun x ↦ mul_nonneg (mul_nonneg (sub_nonneg.2 (hχ0 x).2) (hω0 x)) (sq_nonneg _))
      _ = _ := by
          rw [← mul_add, ← sum_add_distrib]
          congr 1
          exact sum_congr rfl fun x _ ↦ by ring
  rw [h0, h1, h2, h3]
  linarith

open scoped Classical in
/-- **The cut costs little**, if `A` has at least half of the weight. -/
theorem le_cutTop {M : Matrix X X ℝ} (hM : ∀ x y, M x y = M y x) {Ω : X → ℝ} {l R ε : ℝ}
    (hpos : ∀ x y, 0 ≤ M x y) (hl : M *ᵥ Ω = l • Ω) (hR : ∀ x, ∑ y, M x y ≤ R) (hR0 : 0 ≤ R)
    (A W : Set X) (hW : ∀ x ∈ A, ∀ y ∉ A, M x y ≠ 0 → x ∈ W ∧ y ∈ W)
    (hΩ : 0 < ∑ x, Ω x ^ 2) (hε : ∑ x with x ∈ W, Ω x ^ 2 ≤ ε * ∑ x, Ω x ^ 2)
    (hA : ∑ x, Ω x ^ 2 ≤ 2 * ∑ x with x ∈ A, Ω x ^ 2) : l - R * ε ≤ cutTop M A := by
  set a := ∑ x with x ∈ A, Ω x ^ 2 with ha
  have ha0 : 0 < a := by linarith
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [ha, h] at ha0
  have h1 := form_cut_ge hM hpos hl hR A W hW
  have h2 := form_le M hne (u := fun x ↦ if x ∈ A then Ω x else 0) fun x hx ↦ ite_eq_right hx
  have h3 : ∑ x, (if x ∈ A then Ω x else 0) ^ 2 = a := by
    rw [ha, sum_filter]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [h3] at h2
  have hε0 : 0 ≤ ε := by
    by_contra h
    have h4 := mul_neg_of_neg_of_pos (not_le.1 h) hΩ
    have h5 : 0 ≤ ∑ x with x ∈ W, Ω x ^ 2 := sum_nonneg fun x _ ↦ sq_nonneg _
    linarith
  have h4 := mul_le_mul_of_nonneg_left (hε.trans (mul_le_mul_of_nonneg_left hA hε0))
    (by linarith : 0 ≤ R / 2)
  refine le_of_mul_le_mul_right ?_ ha0
  linarith

/-! ### Two levels -/

/-- The mixed part of the form. -/
theorem form_add {M : Matrix X X ℝ} (hM : ∀ x y, M x y = M y x) (α β : ℝ) (v w : X → ℝ) :
    form M (fun x ↦ α * v x + β * w x) =
      α ^ 2 * form M v + β ^ 2 * form M w + 2 * (α * β) * ∑ x, ∑ y, M x y * (v x * w y) := by
  have h1 : ∑ x, ∑ y, M x y * (w x * v y) = ∑ x, ∑ y, M x y * (v x * w y) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hM y x]; ring
  rw [form_eq, form_eq, form_eq, two_mul, add_mul]
  nth_rewrite 1 [← h1]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- **Two levels from a cut.** -/
theorem exists_two_levels [DecidableEq X] {M : Matrix X X ℝ} (hM : ∀ x y, M x y = M y x) {l ε : ℝ}
    (hl : ∀ u : X → ℝ, form M u ≤ l * ∑ x, u x ^ 2) {A B : Set X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : Disjoint A B) (h1 : l - ε ≤ cutTop M A) (h2 : l - ε ≤ cutTop M B) :
    ∃ v ∈ unitOn A, ∃ w ∈ unitOn B, ∀ α β : ℝ,
      (l - 2 * ε) * (α ^ 2 + β ^ 2) ≤ form M fun x ↦ α * v x + β * w x := by
  obtain ⟨v, hv, hv1, -⟩ := exists_cutTop M hA
  obtain ⟨w, hw, hw1, -⟩ := exists_cutTop M hB
  refine ⟨v, hv, w, hw, fun α β ↦ ?_⟩
  have h0 : ∀ x, v x * w x = 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [hw.2 x (Set.disjoint_left.1 hAB hx), mul_zero]
    · rw [hv.2 x hx, zero_mul]
  have h3 : ∀ α β : ℝ, ∑ x, (α * v x + β * w x) ^ 2 = α ^ 2 + β ^ 2 := fun α β ↦ by
    have h4 : ∀ x, (α * v x + β * w x) ^ 2 = α ^ 2 * v x ^ 2 + β ^ 2 * w x ^ 2 := fun x ↦ by
      linear_combination 2 * α * β * h0 x
    simp only [h4, sum_add_distrib, ← mul_sum, hv.1, hw.1, mul_one]
  have h4 := hl fun x ↦ 1 * v x + 1 * w x
  have h5 := hl fun x ↦ 1 * v x + (-1) * w x
  rw [h3, form_add hM, hv1, hw1] at h4 h5
  rw [form_add hM, hv1, hw1]
  set m := ∑ x, ∑ y, M x y * (v x * w y) with hm
  have h6 : m ≤ ε := by linarith
  have h7 : -ε ≤ m := by linarith
  have h8 := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
  have h9 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
  nlinarith [mul_nonneg (sub_nonneg.2 h6) (sq_nonneg (α - β)),
    mul_nonneg (by linarith : 0 ≤ m + ε) (sq_nonneg (α + β))]

/-! ### The crossing -/

/-- The form of a diagonal perturbation. -/
theorem form_diagonal [DecidableEq X] (M : ℝ → Matrix X X ℝ) {d : X → ℝ}
    (hd : ∀ s t x y, M s x y = M t x y + if x = y then (s - t) * d x else 0) (s t : ℝ)
    (u : X → ℝ) : form (M s) u = form (M t) u + (s - t) * ∑ x, d x * u x ^ 2 := by
  rw [form_eq, form_eq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [hd s t, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  ring

/-- **The largest mean is continuous** in a diagonal perturbation. -/
theorem continuous_cutTop [DecidableEq X] (M : ℝ → Matrix X X ℝ) {d : X → ℝ}
    (hd : ∀ s t x y, M s x y = M t x y + if x = y then (s - t) * d x else 0) {A : Set X}
    (hA : A.Nonempty) : Continuous fun t ↦ cutTop (M t) A := by
  set c : ℝ := ∑ x, |d x| with hc
  have h1 := form_diagonal M hd
  have h2 : ∀ s t, cutTop (M s) A ≤ cutTop (M t) A + c * |s - t| := fun s t ↦ by
    obtain ⟨u, hu, h3, -⟩ := exists_cutTop (M s) hA
    obtain ⟨-, -, -, h4⟩ := exists_cutTop (M t) hA
    rw [← h3, h1 s t]
    refine add_le_add (h4 u hu) ((le_abs_self _).trans ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
    have h5 : u x ^ 2 ≤ 1 := hu.1 ▸ single_le_sum (fun y _ ↦ sq_nonneg (u y)) (mem_univ x)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u x))]
    exact mul_le_of_le_one_right (abs_nonneg _) h5
  refine (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun s t ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal c (sum_nonneg fun x _ ↦ abs_nonneg _), abs_le]
  have h3 := h2 s t
  have h4 := h2 t s
  rw [abs_sub_comm t s] at h4
  constructor <;> linarith

/-- **The crossing.** -/
theorem exists_crossing [DecidableEq X] (M : ℝ → Matrix X X ℝ) {d : X → ℝ}
    (hd : ∀ s t x y, M s x y = M t x y + if x = y then (s - t) * d x else 0) {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) {s t : ℝ} (hst : s ≤ t)
    (h1 : cutTop (M s) B ≤ cutTop (M s) A) (h2 : cutTop (M t) A ≤ cutTop (M t) B) :
    ∃ r ∈ Set.Icc s t, cutTop (M r) A = cutTop (M r) B := by
  have h3 := intermediate_value_Icc' hst
    ((continuous_cutTop M hd hA).sub (continuous_cutTop M hd hB)).continuousOn
  obtain ⟨r, hr, h4⟩ := h3 (show (0 : ℝ) ∈ _ from ⟨by simpa using h2, by simpa using h1⟩)
  exact ⟨r, hr, sub_eq_zero.1 h4⟩

end LGT.CutLevels

end
