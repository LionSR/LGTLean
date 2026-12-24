/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import LGTLean.Net.ProductFormula.ChargeCommutators
import LGTLean.Net.ProductFormula.WeightedBracket

/-!
# Commutators with unbounded functions, relative to a weight

Let `E` and `w > 0` be real functions of the configurations and `T` a bounded operator. If `T`
changes `E` by at most the value of `w` at the configuration from which it starts, and `w` by at
most `η ≤ w / 2`, then `‖[E, T] w⁻¹‖ ≤ 3 ‖T‖` (`ManyBody.isL2Bounded_lie_mul_inv`). Neither function
has to be bounded, and nothing else is assumed: in particular, a function obtained from `E` by
clipping its values satisfies the same bound. The operators that conjugate with `w` are close to the
identity, `‖w^m T w^{-m} - T‖ ≤ ((1 + ε)^m - 1) ‖T‖` if `η ≤ ε w`
(`ManyBody.isL2Bounded_conj_pow_sub`).

For several functions `E_i` with weights `w_i` it follows that the nested commutators
`[E_{i_1}, … [E_{i_n}, T]]`, multiplied by the inverses of `w_{i_1}, …, w_{i_n}`, are bounded, and
remain so after conjugation with further weights (`ManyBody.isRescaled_adWord`). This is the
hypothesis of `ProductFormula.Bracket.isRescaled_eval`.

*Proof of the first bound.* Cut the configurations into the cells on which `w` lies between `m η`
and `(m + 1) η`. On the cell `m` the operator changes `E` by at most `(m + 1) η`, so that the
commutator is at most `(m + 1) η ‖T‖` there, by the bound for functions with bounded changes
(`ManyBody.IsStep.isL2Bounded_lie`), and `T` connects only neighbouring cells.

These statements mention no gauge theory and belong in QICLean. The bounds are not in the sources of
this directory.
-/

open LGT ProductFormula
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-! ### One function -/

section One

variable {X T : Module.End ℂ M} {E w : κ → ℝ} {η c ε : ℝ}

variable (b) in
/-- Every nonzero matrix element of `X` is one of `T`. -/
def IsWithin (T X : Module.End ℂ M) : Prop :=
  ∀ k j, b.repr (X (b k)) j ≠ 0 → b.repr (T (b k)) j ≠ 0

theorem IsWithin.refl (T : Module.End ℂ M) : IsWithin b T T := fun _ _ ↦ id

theorem IsWithin.lie (h : IsWithin b T X) (f : κ → ℂ) : IsWithin b T ⁅diagonalEnd b f, X⁆ :=
  fun k j hj ↦ h k j (by rw [repr_lie_diagonalEnd] at hj; exact right_ne_zero_of_mul hj)

theorem IsWithin.mul_right (h : IsWithin b T X) (f : κ → ℂ) : IsWithin b T (X * diagonalEnd b f) :=
  fun k j hj ↦ h k j (by rw [repr_mul_diagonalEnd] at hj; exact left_ne_zero_of_mul hj)

theorem IsWithin.mul_left (h : IsWithin b T X) (f : κ → ℂ) : IsWithin b T (diagonalEnd b f * X) :=
  fun k j hj ↦ h k j (by rw [repr_diagonalEnd_mul] at hj; exact right_ne_zero_of_mul hj)

theorem IsStep.of_isWithin {f : κ → ℝ} {δ : ℝ} (hT : IsStep b f δ T) (h : IsWithin b T X) :
    IsStep b f δ X := fun k j hj ↦ hT k j (h k j hj)

/-- If the images of the pieces of a vector meet only neighbouring cells, the norm of the sum of the
images is at most `√3` times the square root of the sum of the squares. -/
private theorem norm_toL2_sum_sq_le (n : κ → ℤ) (S : Finset ℤ) (y : ℤ → M)
    (hy : ∀ m ∈ S, ∀ j, b.repr (y m) j ≠ 0 → |n j - m| ≤ 1) :
    ‖toL2 b (∑ m ∈ S, y m)‖ ^ 2 ≤ 3 * ∑ m ∈ S, ‖toL2 b (y m)‖ ^ 2 := by
  classical
  set R : Finset κ := S.biUnion fun m ↦ (b.repr (y m)).support with hR
  have h1 : ∀ m ∈ S, (b.repr (y m)).support ⊆ R := fun m hm ↦ Finset.subset_biUnion_of_mem
    (fun m ↦ (b.repr (y m)).support) hm
  have h2 : (b.repr (∑ m ∈ S, y m)).support ⊆ R := by
    rw [map_sum]
    exact Finsupp.support_finsetSum
  rw [norm_toL2_sq _ R h2, Finset.sum_congr rfl fun m hm ↦ norm_toL2_sq (y m) R (h1 m hm),
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  set A := S.filter fun m ↦ b.repr (y m) j ≠ 0 with hA
  have h3 : A.card ≤ 3 := by
    refine (Finset.card_le_card (t := Finset.Icc (n j - 1) (n j + 1)) fun m hm ↦ ?_).trans
      (by rw [Int.card_Icc]; omega)
    rw [hA, Finset.mem_filter] at hm
    have := abs_le.1 (hy m hm.1 j hm.2)
    exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
  calc ‖∑ m ∈ S, b.repr (y m) j‖ ^ 2 = ‖∑ m ∈ A, b.repr (y m) j‖ ^ 2 := by
        rw [hA, Finset.sum_filter_ne_zero]
    _ ≤ (∑ m ∈ A, ‖b.repr (y m) j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ A.card * ∑ m ∈ A, ‖b.repr (y m) j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 3 * ∑ m ∈ S, ‖b.repr (y m) j‖ ^ 2 := by
        gcongr
        · exact_mod_cast h3
        · exact Finset.filter_subset _ _

variable (b) in
/-- The restriction to the configurations with `n k = m`. -/
private def cell (n : κ → ℤ) (m : ℤ) : Module.End ℂ M :=
  diagonalEnd b fun k ↦ if n k = m then 1 else 0

private theorem isL2Bounded_cell (n : κ → ℤ) (m : ℤ) : IsL2Bounded b (cell b n m) 1 :=
  isL2Bounded_diagonalEnd zero_le_one fun k ↦ by split_ifs <;> simp

private theorem sum_cell [DecidableEq ℤ] (n : κ → ℤ) (φ : M) :
    ∑ m ∈ (b.repr φ).support.image n, cell b n m φ = φ := by
  refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, cell, repr_diagonalEnd, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra h0
    exact h (Finset.mem_image_of_mem n (Finsupp.mem_support_iff.2 (Ne.symm h0)))

private theorem sum_norm_cell_sq [DecidableEq ℤ] (n : κ → ℤ) (φ : M) :
    ∑ m ∈ (b.repr φ).support.image n, ‖toL2 b (cell b n m φ)‖ ^ 2 = ‖toL2 b φ‖ ^ 2 := by
  have h5 : ∀ m, ‖toL2 b (cell b n m φ)‖ ^ 2 =
      ∑ k ∈ (b.repr φ).support, if n k = m then ‖b.repr φ k‖ ^ 2 else 0 := fun m ↦ by
    have hs : (b.repr (cell b n m φ)).support ⊆ (b.repr φ).support := fun k hk ↦ by
      rw [cell, Finsupp.mem_support_iff, repr_diagonalEnd] at hk
      exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk)
    rw [norm_toL2_sq _ _ hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cell, repr_diagonalEnd]
    split_ifs <;> simp
  rw [norm_toL2_sq φ _ subset_rfl, Finset.sum_congr rfl fun m _ ↦ h5 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem n hk)]

/-- An operator that connects only neighbouring cells and is bounded by `K` on every cell is
bounded by `√3 K`. -/
private theorem norm_toL2_apply_sq_le {Z : Module.End ℂ M} (n : κ → ℤ) {K : ℝ}
    (hn : ∀ k j, b.repr (Z (b k)) j ≠ 0 → |n j - n k| ≤ 1)
    (hZ : ∀ k φ, ‖toL2 b (Z (cell b n (n k) φ))‖ ≤ K * ‖toL2 b (cell b n (n k) φ)‖) (φ : M) :
    ‖toL2 b (Z φ)‖ ^ 2 ≤ 3 * K ^ 2 * ‖toL2 b φ‖ ^ 2 := by
  classical
  set S : Finset ℤ := (b.repr φ).support.image n with hS
  have h2 : ∀ m ∈ S, ∀ j, b.repr (Z (cell b n m φ)) j ≠ 0 → |n j - m| ≤ 1 := fun m _ j hj ↦ by
    have h3 : Z (cell b n m φ) = ∑ k ∈ (b.repr (cell b n m φ)).support,
        b.repr (cell b n m φ) k • Z (b k) := by
      conv_lhs => rw [← b.linearCombination_repr (cell b n m φ), Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      simp only [map_smul]
    rw [h3, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hj
    obtain ⟨k, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hj
    have h4 : n k = m := by
      have := left_ne_zero_of_mul hj
      rw [cell, repr_diagonalEnd] at this
      by_contra h
      exact left_ne_zero_of_mul this (ite_eq_right h)
    rw [← h4]
    exact hn k j (right_ne_zero_of_mul hj)
  calc ‖toL2 b (Z φ)‖ ^ 2 = ‖toL2 b (∑ m ∈ S, Z (cell b n m φ))‖ ^ 2 := by
        rw [← map_sum Z, hS, sum_cell]
    _ ≤ 3 * ∑ m ∈ S, ‖toL2 b (Z (cell b n m φ))‖ ^ 2 := norm_toL2_sum_sq_le n S _ h2
    _ ≤ 3 * ∑ m ∈ S, (K * ‖toL2 b (cell b n m φ)‖) ^ 2 := by
        gcongr with m hm
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hm
        exact hZ k φ
    _ = _ := by
        simp only [mul_pow, ← Finset.mul_sum]
        rw [hS, sum_norm_cell_sq]; ring

/-- The commutator, divided by the weight, on one cell. -/
private theorem norm_lie_mul_inv_cell_le (hη : 0 < η) (hc : 0 ≤ c) (hX : IsL2Bounded b X c)
    (hE : ∀ k j, b.repr (X (b k)) j ≠ 0 → |E j - E k| ≤ w k) {n : κ → ℤ} {m : ℤ} (hm : 2 ≤ m)
    (hn1 : ∀ k, n k = m → m * η ≤ w k) (hn2 : ∀ k, n k = m → w k ≤ (m + 1) * η) (φ : M) :
    ‖toL2 b ((⁅diagonalEnd b fun k ↦ (E k : ℂ), X⁆ *
      diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) (cell b n m φ))‖ ≤
        3 / 2 * c * ‖toL2 b (cell b n m φ)‖ := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m * η := by positivity
  let V : Module.End ℂ M := diagonalEnd b fun k ↦ if n k = m then (((w k)⁻¹ : ℝ) : ℂ) else 0
  have e0 : (diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) * cell b n m = cell b n m * V := by
    simp only [cell, V, diagonalEnd_mul_diagonalEnd]
    congr 1; funext k
    split_ifs <;> simp
  have e2 : V * cell b n m = V := by
    simp only [cell, V, diagonalEnd_mul_diagonalEnd]
    congr 1; funext k
    split_ifs <;> simp
  have e1 : ⁅diagonalEnd b fun k ↦ (E k : ℂ), X⁆ * (diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) *
      cell b n m = ⁅diagonalEnd b fun k ↦ (E k : ℂ), X * cell b n m⁆ * V * cell b n m := by
    rw [mul_assoc, e0, mul_assoc _ V, e2, cell, lie_diagonalEnd_mul, mul_assoc]
  have h2 : IsStep b E ((m + 1) * η) (X * cell b n m) := fun k j hj ↦ by
    rw [cell, repr_mul_diagonalEnd] at hj
    have h3 : n k = m := by
      by_contra h3
      exact right_ne_zero_of_mul hj (ite_eq_right h3)
    exact (hE k j (left_ne_zero_of_mul hj)).trans (hn2 k h3)
  have h4 : IsL2Bounded b (X * cell b n m) c := (hX.mul hc (isL2Bounded_cell n m)).mono (by simp)
  have h6 : IsL2Bounded b V (m * η)⁻¹ := isL2Bounded_diagonalEnd (by positivity) fun k ↦ by
    split_ifs with h
    · have h6 := hn1 k h
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hm0.le.trans h6))]
      exact inv_anti₀ hm0 h6
    · rw [norm_zero]; positivity
  have h5 := (h2.isL2Bounded_lie (by positivity) hc h4).mul (by positivity) h6
  have e3 := LinearMap.congr_fun e1 φ
  simp only [mul_apply_eq_comp] at e3 ⊢
  rw [e3]
  refine (h5 (cell b n m φ)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc (m + 1) * η * c * (m * η)⁻¹ = (m + 1) / m * c := by field_simp
    _ ≤ 3 / 2 * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        rw [div_le_iff₀ (by linarith)]; linarith

/-- **The commutator with an unbounded function, relative to a weight.** Let `X` change the real
function `E` of the configurations by at most the value of `w` at the initial configuration, and
`w` by at most `η > 0`, where `w ≥ 2 η`. Then `‖[E, X] w⁻¹‖ ≤ 3 ‖X‖`. -/
theorem isL2Bounded_lie_mul_inv (hη : 0 < η) (hc : 0 ≤ c) (hX : IsL2Bounded b X c)
    (hw : ∀ k, 2 * η ≤ w k) (hE : ∀ k j, b.repr (X (b k)) j ≠ 0 → |E j - E k| ≤ w k)
    (hwX : IsStep b w η X) :
    IsL2Bounded b (⁅diagonalEnd b fun k ↦ (E k : ℂ), X⁆ *
      diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) (3 * c) := by
  intro φ
  set n : κ → ℤ := fun k ↦ ⌊w k / η⌋
  have hn : ∀ k j, b.repr ((⁅diagonalEnd b fun k ↦ (E k : ℂ), X⁆ *
      diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) (b k)) j ≠ 0 → |n j - n k| ≤ 1 := fun k j hj ↦ by
    have h5 := hwX k j ((((IsWithin.refl X).lie _).mul_right _) k j hj)
    have h6 : |w j / η - w k / η| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos hη, div_le_one hη]; exact h5
    have h7 := abs_le.1 h6
    refine abs_le.2 ⟨?_, ?_⟩
    · have : n k - 1 ≤ n j := Int.le_floor.2 (by
        push_cast; linarith [Int.floor_le (w k / η)])
      linarith
    · have : n j < n k + 1 + 1 := by
        have h8 : ((n j : ℤ) : ℝ) < ((n k + 1 + 1 : ℤ) : ℝ) := by
          push_cast; linarith [Int.floor_le (w j / η), Int.lt_floor_add_one (w k / η)]
        exact_mod_cast h8
      omega
  have h6 := norm_toL2_apply_sq_le n (K := 3 / 2 * c) hn (fun k φ ↦ norm_lie_mul_inv_cell_le
    hη hc hX hE (Int.le_floor.2 (by push_cast; exact (le_div_iff₀ hη).2 (hw k)))
    (fun j hj ↦ by rw [← hj]; exact (le_div_iff₀ hη).1 (Int.floor_le _))
    (fun j hj ↦ by rw [← hj]; exact ((div_lt_iff₀ hη).1 (Int.lt_floor_add_one _)).le) φ) φ
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h6.trans ?_)
  have : 0 ≤ c ^ 2 * ‖toL2 b φ‖ ^ 2 := by positivity
  nlinarith

/-- The operator with the inverse of a positive function is the inverse. -/
theorem diagonalEnd_mul_inv {f : κ → ℝ} (hf : ∀ k, f k ≠ 0) :
    (diagonalEnd b fun k ↦ (f k : ℂ)) * (diagonalEnd b fun k ↦ (((f k)⁻¹ : ℝ) : ℂ)) = 1 := by
  rw [diagonalEnd_mul_diagonalEnd]
  refine b.ext fun k ↦ ?_
  rw [diagonalEnd_basis, ← Complex.ofReal_mul, mul_inv_cancel₀ (hf k), Complex.ofReal_one,
    one_smul]
  rfl

/-- **Conjugation with a slowly varying weight**: if `X` changes `w > 0` by at most `η ≤ ε w`, then
`‖w X w⁻¹ - X‖ ≤ ε ‖X‖`. -/
theorem isL2Bounded_conj_sub (hη : 0 < η) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hX : IsL2Bounded b X c)
    (hw : ∀ k, η ≤ ε * w k) (hwX : IsStep b w η X) :
    IsL2Bounded b ((diagonalEnd b fun k ↦ (w k : ℂ)) * X *
      (diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) - X) (ε * c) := by
  have hw0 : ∀ k, 0 < w k := fun k ↦ pos_of_mul_pos_right (hη.trans_le (hw k)) hε
  have e : (diagonalEnd b fun k ↦ (w k : ℂ)) * X *
      (diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) - X =
      ⁅diagonalEnd b fun k ↦ (w k : ℂ), X⁆ * diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ) := by
    rw [Ring.lie_def, sub_mul, mul_assoc X, diagonalEnd_mul_inv fun k ↦ (hw0 k).ne', mul_one]
  rw [e]
  refine ((hwX.isL2Bounded_lie hη.le hc hX).mul (by positivity) (isL2Bounded_diagonalEnd (b := b)
    (f := fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) (C := ε / η) (by positivity) fun k ↦ ?_)).mono
      (by field_simp; rfl)
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hw0 k).le),
    inv_le_iff_one_le_mul₀ (hw0 k), div_mul_eq_mul_div, one_le_div hη]
  exact hw k

/-- **Conjugation with a power of a slowly varying weight**: if `X` changes `w > 0` by at most
`η ≤ ε w`, then `‖w^m X w^{-m} - X‖ ≤ ((1 + ε)^m - 1) ‖X‖`. -/
theorem isL2Bounded_conj_pow_sub (hη : 0 < η) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hX : IsL2Bounded b X c)
    (hw : ∀ k, η ≤ ε * w k) (hwX : IsStep b w η X) (m : ℕ) :
    IsL2Bounded b ((diagonalEnd b fun k ↦ ((w k ^ m : ℝ) : ℂ)) * X *
      (diagonalEnd b fun k ↦ (((w k ^ m)⁻¹ : ℝ) : ℂ)) - X) (((1 + ε) ^ m - 1) * c) := by
  induction m with
  | zero =>
    have h1 : (diagonalEnd b fun _ ↦ (1 : ℂ)) = 1 := b.ext fun k ↦ by
      rw [diagonalEnd_basis, one_smul]; rfl
    simpa [h1] using isL2Bounded_zero (b := b)
  | succ m ih =>
    set Y : Module.End ℂ M := (diagonalEnd b fun k ↦ ((w k ^ m : ℝ) : ℂ)) * X *
      (diagonalEnd b fun k ↦ (((w k ^ m)⁻¹ : ℝ) : ℂ)) with hY
    have h1 : 0 ≤ (1 + ε) ^ m := by positivity
    have hYb : IsL2Bounded b Y ((1 + ε) ^ m * c) := by
      have := ih.add hX
      rw [sub_add_cancel] at this
      exact this.mono (by linarith)
    have hYs : IsStep b w η Y := hwX.of_isWithin (((IsWithin.refl X).mul_left _).mul_right _)
    have h2 := (isL2Bounded_conj_sub hη hε (by positivity) hYb hw hYs).add ih
    have e : (diagonalEnd b fun k ↦ (w k : ℂ)) * Y *
        (diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ)) =
        (diagonalEnd b fun k ↦ ((w k ^ (m + 1) : ℝ) : ℂ)) * X *
          (diagonalEnd b fun k ↦ (((w k ^ (m + 1))⁻¹ : ℝ) : ℂ)) := by
      have e1 : (diagonalEnd b fun k ↦ ((w k ^ (m + 1) : ℝ) : ℂ)) =
          (diagonalEnd b fun k ↦ (w k : ℂ)) * diagonalEnd b fun k ↦ ((w k ^ m : ℝ) : ℂ) := by
        rw [diagonalEnd_mul_diagonalEnd]
        congr 1; funext k; push_cast; ring
      have e2 : (diagonalEnd b fun k ↦ (((w k ^ (m + 1))⁻¹ : ℝ) : ℂ)) =
          (diagonalEnd b fun k ↦ (((w k ^ m)⁻¹ : ℝ) : ℂ)) *
            diagonalEnd b fun k ↦ (((w k)⁻¹ : ℝ) : ℂ) := by
        rw [diagonalEnd_mul_diagonalEnd]
        congr 1; funext k; push_cast; rw [pow_succ, mul_inv]
      rw [e1, e2, hY]
      simp only [mul_assoc]
    rw [sub_add_sub_cancel, e] at h2
    exact h2.mono (by rw [pow_succ]; linarith)

end One

/-! ### Several functions -/

section Several

variable {I : Type*} {E w : I → κ → ℝ} {η μ : I → ℝ} {ε c : ℝ} {T : Module.End ℂ M}
  {s : I → Prop} [DecidablePred s]

variable (b E) in
/-- `[E_{i_1}, … [E_{i_n}, T]]` as an operator on the finitely supported vectors; it extends to
`ProductFormula.adWord` of the extensions. -/
private def lieWord (v : List I) (T : Module.End ℂ M) : Module.End ℂ M :=
  v.foldr (fun i Y ↦ ⁅diagonalEnd b fun k ↦ (E i k : ℂ), Y⁆) T

private theorem lieWord_cons (i : I) (v : List I) (T : Module.End ℂ M) :
    lieWord b E (i :: v) T = ⁅diagonalEnd b fun k ↦ (E i k : ℂ), lieWord b E v T⁆ := rfl

variable (b w μ) in
/-- The operator that divides by the weight `w_i`, in units of `μ_i`. -/
def invWeight (i : I) : Module.End ℂ M := diagonalEnd b fun k ↦ ((μ i * (w i k)⁻¹ : ℝ) : ℂ)

theorem commute_invWeight (i j : I) : Commute (invWeight b w μ i) (invWeight b w μ j) :=
  commute_diagonalEnd _ _

theorem commute_prod_invWeight (i : I) (v : List I) :
    Commute (invWeight b w μ i) (v.map (invWeight b w μ)).prod :=
  Commute.list_prod_right _ _ fun y hy ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact commute_invWeight i j

/-- A product of inverse weights is a diagonal operator. -/
theorem prod_invWeight (v : List I) : (v.map (invWeight b w μ)).prod =
    diagonalEnd b fun k ↦ (((v.map fun i ↦ μ i * (w i k)⁻¹).prod : ℝ) : ℂ) := by
  induction v with
  | nil =>
    refine b.ext fun k ↦ ?_
    rw [diagonalEnd_basis]; simp
  | cons i v ih =>
    rw [List.map_cons, List.prod_cons, ih, invWeight, diagonalEnd_mul_diagonalEnd]
    congr 1; funext k
    rw [List.map_cons, List.prod_cons]; push_cast; rfl

variable (hη : ∀ i, 0 < η i) (hμ : ∀ i, 0 < μ i) (hw : ∀ i k, 2 * η i ≤ w i k)
  (hwT : ∀ i, IsStep b (w i) (η i) T)
include hη hμ hw hwT

/-- The dressed term `[E_{i_1}, … [E_{i_n}, T]]`, divided by the weights of the letters. -/
private theorem isL2Bounded_adWord_mul (hc : 0 ≤ c) (hT : IsL2Bounded b T c)
    (hE : ∀ i k j, b.repr (T (b k)) j ≠ 0 → |E i j - E i k| ≤ w i k ∧ (¬s i → E i j = E i k))
    (v : List I) :
    IsL2Bounded b (lieWord b E v T *
      (v.map (invWeight b w μ)).prod) (c * (v.map fun i ↦ if s i then 3 * μ i else 0).prod) ∧
    IsWithin b T (lieWord b E v T *
      (v.map (invWeight b w μ)).prod) := by
  induction v with
  | nil => simpa [lieWord] using ⟨hT, IsWithin.refl T⟩
  | cons i v ih =>
    obtain ⟨h1, h2⟩ := ih
    set Z := lieWord b E v T *
      (v.map (invWeight b w μ)).prod with hZ
    have hv0 : 0 ≤ (v.map fun i ↦ if s i then 3 * μ i else 0).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      have := hμ i
      split_ifs <;> positivity
    have e : lieWord b E (i :: v) T *
        ((i :: v).map (invWeight b w μ)).prod =
          ⁅diagonalEnd b fun k ↦ (E i k : ℂ), Z⁆ * invWeight b w μ i := by
      rw [List.map_cons, List.prod_cons, (commute_prod_invWeight i v).eq,
        ← mul_assoc, hZ, prod_invWeight, lie_diagonalEnd_mul]
      rfl
    rw [e]
    refine ⟨?_, (h2.lie _).mul_right _⟩
    rw [List.map_cons, List.prod_cons]
    split_ifs with hi
    · have h3 := isL2Bounded_lie_mul_inv (hη i) (by positivity) h1 (hw i)
        (fun k j hj ↦ (hE i k j (h2 k j hj)).1) ((hwT i).of_isWithin h2)
      have h4 : invWeight b w μ i = (μ i : ℂ) •
          diagonalEnd b fun k ↦ (((w i k)⁻¹ : ℝ) : ℂ) := b.ext fun k ↦ by
        rw [invWeight, LinearMap.smul_apply, diagonalEnd_basis, diagonalEnd_basis, smul_smul]
        push_cast; rfl
      rw [h4, mul_smul_comm]
      intro x
      rw [LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (hμ i).le]
      exact (mul_le_mul_of_nonneg_left (h3 x) (hμ i).le).trans_eq (by ring)
    · rw [lie_diagonalEnd_eq_zero fun k j hj ↦ (hE i k j (h2 k j hj)).2 hi, zero_mul, zero_mul,
        mul_zero]
      exact isL2Bounded_zero

omit hμ in
/-- **Conjugation with several weights** of an operator that changes them slowly. -/
theorem exists_conj_invWeight (hε : 0 ≤ ε) (hwε : ∀ i k, η i ≤ ε * w i k) {Z : Module.End ℂ M}
    (hc : 0 ≤ c) (hZ : IsL2Bounded b Z c) (hZT : IsWithin b T Z) (v : List I) :
    ∃ Y, IsL2Bounded b Y ((1 + ε) ^ v.length * c) ∧ IsWithin b T Y ∧
      Z * (v.map (invWeight b w μ)).prod = (v.map (invWeight b w μ)).prod * Y := by
  have hw0 : ∀ i k, 0 < w i k := fun i k ↦ by linarith [hw i k, hη i]
  induction v with
  | nil => exact ⟨Z, by simpa using hZ, hZT, by simp⟩
  | cons i v ih =>
    obtain ⟨Y, h1, h2, h3⟩ := ih
    have h4 := (isL2Bounded_conj_sub (hη i) hε (by positivity) h1 (hwε i)
      ((hwT i).of_isWithin h2)).add h1
    rw [sub_add_cancel] at h4
    refine ⟨_, h4.mono (by rw [List.length_cons, pow_succ]; linarith),
      (h2.mul_left _).mul_right _, ?_⟩
    have h5 : invWeight b w μ i * (diagonalEnd b fun k ↦ (w i k : ℂ)) = (μ i : ℂ) • 1 := by
      rw [invWeight, diagonalEnd_mul_diagonalEnd]
      refine b.ext fun k ↦ ?_
      rw [diagonalEnd_basis, ← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ (hw0 i k).ne',
        mul_one]
      rfl
    have h6 : (μ i : ℂ) • (diagonalEnd b fun k ↦ (((w i k)⁻¹ : ℝ) : ℂ)) = invWeight b w μ i :=
      b.ext fun k ↦ by
        rw [invWeight, LinearMap.smul_apply, diagonalEnd_basis, diagonalEnd_basis, smul_smul]
        push_cast; rfl
    rw [List.map_cons, List.prod_cons, (commute_prod_invWeight i v).eq, ← mul_assoc, h3]
    simp only [mul_assoc]
    rw [← mul_assoc (invWeight b w μ i) (diagonalEnd b fun k ↦ (w i k : ℂ)), h5, smul_mul_assoc,
      one_mul, ← mul_smul_comm, h6]

/-- **The dressed terms are bounded relative to the weights of their letters.** Let `T` change `E_i`
by at most the value of `w_i` at the initial configuration, and not at all unless `s i`, and let
`T` change `w_i` by at most `η_i`, where `2 η_i ≤ w_i` and `η_i ≤ ε w_i` with `(1 + ε)^p ≤ 2`. For
bounded `E_i` and words with at most `p` letters the operators on `ℓ²` satisfy
`ProductFormula.IsRescaled` with the inverse weights `μ_i / w_i` and the bound
`2 ‖T‖ ∏_j 3 μ_{i_j}`, where the letters with `¬s i` contribute zero. The bounds of the `E_i` do not
enter. -/
theorem isRescaled_adWord (hc : 0 ≤ c) (hT : IsL2Bounded b T c)
    (hE : ∀ i k j, b.repr (T (b k)) j ≠ 0 → |E i j - E i k| ≤ w i k ∧ (¬s i → E i j = E i k))
    (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (hε : 0 ≤ ε) (hwε : ∀ i k, η i ≤ ε * w i k) {p : ℕ}
    (hp : (1 + ε) ^ p ≤ 2) (u : List I) :
    IsRescaled (fun i ↦ extendL2 b (invWeight b w μ i)) p
      (adWord (fun i ↦ extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) u (extendL2 b T)) u
      (2 * c * (u.map fun i ↦ if s i then 3 * μ i else 0).prod) := fun v hv ↦ by
  have hw0 : ∀ i k, 0 < w i k := fun i k ↦ by linarith [hw i k, hη i]
  obtain ⟨h1, h2⟩ := isL2Bounded_adWord_mul (μ := μ) hη hμ hw hwT hc hT hE u
  have hu0 : 0 ≤ (u.map fun i ↦ if s i then 3 * μ i else 0).prod := List.prod_nonneg fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have := hμ i
    split_ifs <;> positivity
  obtain ⟨Y, h3, -, h4⟩ := exists_conj_invWeight (μ := μ) hη hw hwT hε hwε (by positivity)
    h1 h2 v
  -- the inverse weights are bounded
  have hPb : ∀ i, IsL2Bounded b (invWeight b w μ i) (μ i * (2 * η i)⁻¹) := fun i ↦ by
    have := hμ i
    have := hη i
    refine isL2Bounded_diagonalEnd (by positivity) fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hμ i).le (inv_nonneg.2 (hw0 i k).le))]
    gcongr
    exact hw i k
  have hprod : ∀ v : List I, (∃ C, 0 ≤ C ∧ IsL2Bounded b (v.map (invWeight b w μ)).prod C) ∧
      extendL2 b (v.map (invWeight b w μ)).prod =
        (v.map fun i ↦ extendL2 b (invWeight b w μ i)).prod := fun v ↦ by
    induction v with
    | nil =>
      have h5 : IsL2Bounded b (1 : Module.End ℂ M) 1 := fun x ↦ by simp
      refine ⟨⟨1, zero_le_one, by simpa using h5⟩, ?_⟩
      simp only [List.map_nil, List.prod_nil]
      exact extendL2_eq_of_toL2 h5 fun x ↦ rfl
    | cons i v ih =>
      obtain ⟨⟨C, hC, hCb⟩, he⟩ := ih
      have h6 : 0 ≤ μ i * (2 * η i)⁻¹ := by have := hμ i; have := hη i; positivity
      refine ⟨⟨_, mul_nonneg h6 hC, by
        rw [List.map_cons, List.prod_cons]; exact (hPb i).mul h6 hCb⟩, ?_⟩
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, extendL2_mul h6 (hPb i) hCb,
        he]
  -- the dressed term
  choose B hB using hEb
  have hEb : ∀ i, IsL2Bounded b (diagonalEnd b fun k ↦ (E i k : ℂ)) |B i| := fun i ↦
    isL2Bounded_diagonalEnd (abs_nonneg _) fun k ↦ by
      rw [Complex.norm_real]; exact (hB i k).trans (le_abs_self _)
  have hword : ∀ u : List I, (∃ C, 0 ≤ C ∧
      IsL2Bounded b (lieWord b E u T) C) ∧
      extendL2 b (lieWord b E u T) =
        adWord (fun i ↦ extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) u (extendL2 b T) :=
    fun u ↦ by
      induction u with
      | nil => exact ⟨⟨c, hc, hT⟩, rfl⟩
      | cons i u ih =>
        obtain ⟨⟨C, hC, hCb⟩, he⟩ := ih
        have h7 := (hEb i).mul (abs_nonneg _) hCb
        have h8 := hCb.mul hC (hEb i)
        refine ⟨⟨|B i| * C + C * |B i|, by positivity, fun x ↦ ?_⟩, ?_⟩
        · rw [lieWord_cons, Ring.lie_def, LinearMap.sub_apply, map_sub, add_mul]
          exact (norm_sub_le _ _).trans (add_le_add (h7 x) (h8 x))
        · rw [adWord_cons, ← he, lieWord_cons, Ring.lie_def, Ring.lie_def,
            ← extendL2_mul (abs_nonneg _) (hEb i) hCb, ← extendL2_mul hC hCb (hEb i)]
          refine extendL2_eq_of_toL2 (C := |B i| * C + C * |B i|) (fun x ↦ ?_) fun x ↦ ?_
          · rw [LinearMap.sub_apply, map_sub, add_mul]
            exact (norm_sub_le _ _).trans (add_le_add (h7 x) (h8 x))
          · rw [sub_apply, extendL2_toL2 h7, extendL2_toL2 h8, LinearMap.sub_apply, map_sub]
  obtain ⟨⟨Cu, hCu, hCub⟩, eu⟩ := hword u
  obtain ⟨⟨Pu, hPu, hPub⟩, epu⟩ := hprod u
  obtain ⟨⟨Pv, hPv, hPvb⟩, epv⟩ := hprod v
  have hK : (1 + ε) ^ v.length * (c * (u.map fun i ↦ if s i then 3 * μ i else 0).prod) ≤
      2 * c * (u.map fun i ↦ if s i then 3 * μ i else 0).prod := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hp) (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h9 := h3.mono hK
  refine ⟨extendL2 b Y, norm_extendL2_le (by positivity) h9, ?_⟩
  rw [← eu, ← epu, ← epv, ← extendL2_mul hCu hCub hPub, ← extendL2_mul (by positivity) h1 hPvb,
    ← extendL2_mul hPv hPvb h9, h4]

end Several

end ManyBody

end
