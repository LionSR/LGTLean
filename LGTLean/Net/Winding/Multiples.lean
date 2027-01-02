/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The size of a union of finite sets with intersections of arithmetic type

Let `A_i`, `i ∈ I`, be finitely many finite sets with `K_i` elements. Suppose that for every `i`
one can attach to each `j` with `A_i ∩ A_j ≠ ∅` positive integers `r_j`, `s_j` such that

`|A_i ∩ A_j| ≤ min (K_i / r_j, K_j / s_j)`,

and that the pairs `(r_j, s_j)` are distinct for distinct `j`. Then

`(∑_i K_i²)^{1/2} ≤ 14 |⋃_i A_i|`.

The model case is `A_i = {v_i, 2 v_i, …, K_i v_i}` for distinct nonzero real vectors `v_i`: if two
of these sets meet, then `r v_i = s v_j` with coprime `r` and `s`, and the number of common points
is bounded as above; see `LGT.Winding.sqrt_sum_sq_le_rays`.

The proof is a second moment argument. Let `U² = ∑ K_i²` and count each point `x` with the weight
`w(x) = ∑_{i : x ∈ A_i} K_i`. Then `∑ w = U²`, whereas the hypothesis gives
`∑ w² = ∑_{i,j} K_i K_j |A_i ∩ A_j| ≤ 14 U³`, and the Cauchy–Schwarz inequality yields the claim.

## Main results

* `LGT.Winding.sqrt_sum_sq_le_biUnion`: the lower bound for the union.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {J X : Type*} {S : Finset J} {M T : ℕ}

private theorem sum_triangular (r s : J → ℕ)
    (hinj : Set.InjOn (fun j ↦ (r j, s j)) S)
    (h : ∀ j ∈ S, 0 < s j ∧ s j ≤ r j ∧ r j ≤ T) :
    (∑ j ∈ S, 1 / (r j : ℝ)) ≤ T := by
  let D := (Icc 1 T).sigma (fun n ↦ Icc 1 n)
  let f (j : J) : Sigma (fun _ : ℕ ↦ ℕ) := ⟨r j, s j⟩
  have hf : Set.InjOn f S := by
    intro i hi j hj hij
    exact hinj hi hj (congrArg (fun p ↦ (p.1, p.2)) hij)
  have he : S.image f ⊆ D := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂, h₃⟩ := h j hj
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₁.trans_le h₂, h₃⟩, mem_Icc.mpr ⟨h₁, h₂⟩⟩
  calc
    _ = ∑ p ∈ S.image f, 1 / (p.1 : ℝ) := by rw [sum_image hf]
    _ ≤ ∑ p ∈ D, 1 / (p.1 : ℝ) := sum_le_sum_of_subset_of_nonneg he (by intros; positivity)
    _ = ∑ _ ∈ Icc 1 T, (1 : ℝ) := by
      rw [show D = _ from rfl, sum_sigma]
      refine sum_congr rfl fun n hn ↦ ?_
      have hn' : 0 < n := (mem_Icc.mp hn).1
      dsimp only
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    _ = _ := by simp [Nat.card_Icc]

private theorem sum_tail (r s : J → ℕ) (hT : 0 < T)
    (hinj : Set.InjOn (fun j ↦ (r j, s j)) S)
    (h : ∀ j ∈ S, 0 < s j ∧ s j ≤ T ∧ T < r j ∧ r j ≤ M) :
    (∑ j ∈ S, 1 / (r j : ℝ) ^ 2) ≤ 1 := by
  let D := Ico T (T + M) ×ˢ Icc 1 T
  let f (j : J) := (r j - 1, s j)
  have hf : Set.InjOn f S := by
    intro i hi j hj hij
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
    exact hinj hi hj (Prod.ext (by
      have := (h i hi).2.2.1
      have := (h j hj).2.2.1
      change r i = r j
      omega) h₂)
  have he : S.image f ⊆ D := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h j hj
    exact mem_product.mpr ⟨mem_Ico.mpr (by unfold f; dsimp; omega), mem_Icc.mpr ⟨h₁, h₂⟩⟩
  calc
    _ = ∑ p ∈ S.image f, 1 / ((p.1 : ℝ) + 1) ^ 2 := by
      rw [sum_image hf]
      refine sum_congr rfl fun j hj ↦ ?_
      have := (h j hj).2.2.1
      simp only [f, Nat.cast_sub (show 1 ≤ r j by omega), Nat.cast_one, sub_add_cancel]
    _ ≤ ∑ p ∈ D, 1 / ((p.1 : ℝ) + 1) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg he (by intros; positivity)
    _ ≤ ∑ m ∈ Ico T (T + M), (-(T : ℝ) / (m + 1) - -(T : ℝ) / m) := by
      rw [show D = _ from rfl, sum_product]
      refine sum_le_sum fun m hm ↦ ?_
      have hm' := hT.trans_le (mem_Ico.mp hm).1
      dsimp only
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
      linarith
    _ = -(T : ℝ) / ((T : ℝ) + M) - -(T : ℝ) / T := by
      simpa only [Nat.cast_add, Nat.cast_one] using sum_Ico_sub
        (fun m ↦ -(T : ℝ) / m) (Nat.le_add_right T M)
    _ ≤ _ := by
      have h₁ : -(T : ℝ) / T = -1 := by field_simp
      have h₂ : -(T : ℝ) / ((T : ℝ) + M) ≤ 0 := by
        rw [neg_div]
        exact neg_nonpos.mpr (by positivity)
      linarith only [h₁, h₂]

private theorem weighted_row (d K r s : J → ℕ) (hT : 0 < T)
    (hinj : Set.InjOn (fun j ↦ (r j, s j)) S)
    (h : ∀ j ∈ S, K j ≤ M ∧ 0 < r j ∧ 0 < s j ∧ 0 < d j ∧
        d j * r j ≤ M ∧ d j * s j ≤ K j) :
    (∑ j ∈ S, (K j : ℝ) * d j) ≤
      (∑ j ∈ S, (K j : ℝ) ^ 2) / T + 3 * T * (M : ℝ) ^ 2 := by
  let R (j) := if s j ≤ r j ∧ r j ≤ T then 1 / (r j : ℝ) else 0
  let P (j) := if r j ≤ s j ∧ s j ≤ T then 1 / (s j : ℝ) else 0
  let Q (j) := if T < r j ∧ s j ≤ T then 1 / (r j : ℝ) ^ 2 else 0
  have hR : ∑ j ∈ S, R j ≤ T := by
    unfold R
    rw [← sum_filter]
    refine sum_triangular r s (hinj.mono (filter_subset _ _)) fun j hj ↦ ?_
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    exact ⟨(h j hj).2.2.1, hj'⟩
  have hP : ∑ j ∈ S, P j ≤ T := by
    unfold P
    rw [← sum_filter]
    refine sum_triangular s r ?_ fun j hj ↦ ?_
    · intro i hi j hj hij
      exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (congrArg Prod.swap hij)
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    exact ⟨(h j hj).2.1, hj'⟩
  have hQ : ∑ j ∈ S, Q j ≤ 1 := by
    unfold Q
    rw [← sum_filter]
    refine sum_tail (M := M) r s hT (hinj.mono (filter_subset _ _)) fun j hj ↦ ?_
    obtain ⟨hj, h₁, h₂⟩ := mem_filter.mp hj
    obtain ⟨_, _, hs, hd, hd', _⟩ := h j hj
    exact ⟨hs, h₂, h₁, le_trans (Nat.le_mul_of_pos_left _ hd) hd'⟩
  have ha (j) (hj : j ∈ S) : (K j : ℝ) * d j ≤ (K j : ℝ) ^ 2 / T +
      (M : ℝ) ^ 2 * (R j + P j + T * Q j) := by
    obtain ⟨hK, hr, hs, _, h₁, h₂⟩ := h j hj
    have h₃ : (d j : ℝ) ≤ M / (r j : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h₁)
    have h₄ : (d j : ℝ) ≤ K j / (s j : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h₂)
    have hR' : 0 ≤ R j := by unfold R; split <;> positivity
    have hP' : 0 ≤ P j := by unfold P; split <;> positivity
    have hQ' : 0 ≤ Q j := by unfold Q; split <;> positivity
    by_cases hst : s j ≤ T
    · by_cases hrt : r j ≤ T
      · apply le_add_of_nonneg_of_le (by positivity)
        rcases le_total (s j) (r j) with hsr | hrs
        · have hR'' : R j = 1 / (r j : ℝ) := ite_eq_left ⟨hsr, hrt⟩
          calc
            _ ≤ (M : ℝ) * (M / (r j : ℝ)) := by gcongr
            _ = (M : ℝ) ^ 2 * R j := by rw [hR'']; ring
            _ ≤ _ := by
              gcongr
              exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hP') (by positivity)
        have hP'' : P j = 1 / (s j : ℝ) := ite_eq_left ⟨hrs, hst⟩
        calc
          _ ≤ (M : ℝ) * (M / (s j : ℝ)) := by gcongr; exact h₄.trans (by gcongr)
          _ = (M : ℝ) ^ 2 * P j := by rw [hP'']; ring
          _ ≤ _ := by
            gcongr
            exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hR') (by positivity)
      have hQ'' : Q j = 1 / (r j : ℝ) ^ 2 := ite_eq_left ⟨not_le.mp hrt, hst⟩
      calc
        _ ≤ (K j : ℝ) * (M / (r j : ℝ)) := by gcongr
        _ ≤ (K j : ℝ) ^ 2 / T + (M : ℝ) ^ 2 * (T * Q j) := by
          rw [hQ'']
          field_simp
          nlinarith [sq_nonneg ((K j : ℝ) * r j - M * T)]
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ (K j : ℝ) * (K j / (T : ℝ)) := by
        gcongr
        exact h₄.trans (by gcongr; omega)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ S, ((K j : ℝ) ^ 2 / T + (M : ℝ) ^ 2 * (R j + P j + T * Q j)) := sum_le_sum ha
    _ = (∑ j ∈ S, (K j : ℝ) ^ 2) / T + (M : ℝ) ^ 2 *
        ((∑ j ∈ S, R j) + (∑ j ∈ S, P j) + T * ∑ j ∈ S, Q j) := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
    _ ≤ (∑ j ∈ S, (K j : ℝ) ^ 2) / T + (M : ℝ) ^ 2 * (T + (T : ℝ) + T * (1 : ℝ)) := by gcongr
    _ = _ := by ring

private theorem weighted_half (I : Finset J) (K d r s : J → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hu : ∑ j ∈ I, (K j : ℝ) ^ 2 = U ^ 2) (hm : M ≤ U)
    (hinj : Set.InjOn (fun j ↦ (r j, s j)) {j ∈ I | 0 < d j})
    (h : ∀ j ∈ I, 0 < d j → 0 < r j ∧ 0 < s j ∧ d j * r j ≤ M ∧ d j * s j ≤ K j) :
    (∑ j ∈ I, if K j ≤ M ∧ 0 < d j then (M : ℝ) * (K j : ℝ) * d j else 0) ≤
      7 * U * (M : ℝ) ^ 2 := by
  by_cases hm' : M = 0
  · simp [hm']
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm'
  let T := ⌈U / M⌉₊
  have ht : U ≤ (T : ℝ) * M := (div_le_iff₀ hM).mp (Nat.le_ceil _)
  have ht' : (T : ℝ) * M ≤ 2 * U := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ U / M by positivity)
    have := (lt_div_iff₀ hM).mp (show (T : ℝ) - 1 < U / M by linarith only [hceil])
    linarith
  have hT : 0 < T := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at ht
    linarith
  let S := {j ∈ I | K j ≤ M ∧ 0 < d j}
  have hw : (∑ j ∈ S, (K j : ℝ) * d j) ≤
      (∑ j ∈ S, (K j : ℝ) ^ 2) / T + 3 * T * (M : ℝ) ^ 2 := by
    refine weighted_row d K r s hT (hinj.mono ?_) fun j hj ↦ ?_
    · intro j hj
      obtain ⟨hj, _, hd⟩ := mem_filter.mp hj
      exact ⟨hj, hd⟩
    obtain ⟨hj, hk, hd⟩ := mem_filter.mp hj
    obtain ⟨hr, hs, hh⟩ := h j hj hd
    exact ⟨hk, hr, hs, hd, hh⟩
  have ha : (∑ j ∈ S, (K j : ℝ) ^ 2) / T ≤ U * M := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ j ∈ I, (K j : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = U ^ 2 := hu
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht hU]
  have hb : (T : ℝ) * M ^ 2 ≤ 2 * U * M := by
    linarith only [mul_le_mul_of_nonneg_right ht' hM.le]
  rw [← sum_filter]
  simp_rw [mul_assoc (M : ℝ), ← mul_sum]
  have hh : (∑ j ∈ S, (K j : ℝ) * d j) ≤ 7 * U * M := by linarith only [ha, hb, hw]
  exact (mul_le_mul_of_nonneg_left hh hM.le).trans_eq (by ring)

variable [DecidableEq X]

private theorem weighted_cross (I : Finset J) (K : J → ℕ) (A : J → Finset X)
    (h : ∀ i ∈ I, ∃ r s : J → ℕ,
      Set.InjOn (fun j ↦ (r j, s j)) {j ∈ I | 0 < #(A i ∩ A j)} ∧
      ∀ j ∈ I, 0 < #(A i ∩ A j) → 0 < r j ∧ 0 < s j ∧
        #(A i ∩ A j) * r j ≤ K i ∧ #(A i ∩ A j) * s j ≤ K j)
    {U : ℝ} (hU : 0 ≤ U) (hu : ∑ j ∈ I, (K j : ℝ) ^ 2 = U ^ 2) :
    (∑ i ∈ I, ∑ j ∈ I, (K i : ℝ) * K j * #(A i ∩ A j)) ≤ 14 * U ^ 3 := by
  let F (i j) := if K j ≤ K i ∧ 0 < #(A i ∩ A j) then
    (K i : ℝ) * K j * #(A i ∩ A j) else 0
  have hF : ∑ i ∈ I, ∑ j ∈ I, F i j ≤ 7 * U ^ 3 := by
    calc
      _ ≤ ∑ i ∈ I, 7 * U * (K i : ℝ) ^ 2 := by
        refine sum_le_sum fun i hi ↦ ?_
        obtain ⟨r, s, hinj, hl⟩ := h i hi
        have hK : (K i : ℝ) ^ 2 ≤ U ^ 2 := by
          rw [← hu]
          exact single_le_sum (f := fun i ↦ (K i : ℝ) ^ 2) (by intros; positivity) hi
        exact weighted_half I K (fun j ↦ #(A i ∩ A j)) r s hU hu
          (le_of_sq_le_sq hK hU) hinj hl
      _ = _ := by rw [← mul_sum, hu]; ring
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (F i j + F j i) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      unfold F
      rw [inter_comm (A j), mul_comm (K j : ℝ) (K i : ℝ)]
      by_cases hg : 0 < #(A i ∩ A j)
      · split_ifs with h₁ h₂ h₃
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_right le_rfl
        · exact le_add_of_nonneg_left le_rfl
        · omega
      simp [Nat.eq_zero_of_le_zero (not_lt.mp hg)]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j ↦ F j i)]
      linarith

/-- Let `A_i`, `i ∈ I`, be finite sets with `K_i` elements. Suppose that for each `i` there are
positive integers `r_j`, `s_j` for the `j` with `A_i ∩ A_j ≠ ∅` such that the pairs `(r_j, s_j)`
are distinct, `|A_i ∩ A_j| r_j ≤ K_i` and `|A_i ∩ A_j| s_j ≤ K_j`. Then
`(∑_i K_i²)^{1/2} ≤ 14 |⋃_i A_i|`. The pairs need not be distinct for different `i`. -/
theorem sqrt_sum_sq_le_biUnion (I : Finset J) (K : J → ℕ) (A : J → Finset X)
    (hcard : ∀ i ∈ I, #(A i) = K i)
    (h : ∀ i ∈ I, ∃ r s : J → ℕ,
      Set.InjOn (fun j ↦ (r j, s j)) {j ∈ I | 0 < #(A i ∩ A j)} ∧
      ∀ j ∈ I, 0 < #(A i ∩ A j) → 0 < r j ∧ 0 < s j ∧
        #(A i ∩ A j) * r j ≤ K i ∧ #(A i ∩ A j) * s j ≤ K j) :
    Real.sqrt (∑ i ∈ I, (K i : ℝ) ^ 2) ≤ 14 * #(I.biUnion A) := by
  let U := Real.sqrt (∑ i ∈ I, (K i : ℝ) ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hu : ∑ i ∈ I, (K i : ℝ) ^ 2 = U ^ 2 := (Real.sq_sqrt (by positivity)).symm
  let S := I.biUnion A
  let g (i x) := if x ∈ A i then (K i : ℝ) else 0
  let W (x) := ∑ i ∈ I, g i x
  have ha (i) (hi : i ∈ I) : S ∩ A i = A i :=
    inter_eq_right.mpr (subset_biUnion_of_mem A hi)
  have hw : ∑ x ∈ S, W x = U ^ 2 := by
    unfold W g
    rw [sum_comm, ← hu]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_ite_mem, ha i hi, sum_const, hcard i hi, nsmul_eq_mul, sq]
  have hw₂ : ∑ x ∈ S, W x ^ 2 ≤ 14 * U ^ 3 := by
    refine le_trans (le_of_eq ?_) (weighted_cross I K A h hU hu)
    simp only [W, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [g, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_ite_mem, ha i hi, sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm, mul_comm (K j : ℝ)]
  have he : (U ^ 2) ^ 2 ≤ (#S : ℝ) * (14 * U ^ 3) := by
    rw [← hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg _))
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) W
  by_cases hp : 0 < U
  · exact (mul_le_mul_iff_right₀ (show 0 < U ^ 3 by positivity)).mp
      (show U ^ 3 * U ≤ U ^ 3 * (14 * #S) by linarith only [he])
  exact (not_lt.mp hp).trans (by positivity)

end LGT.Winding
