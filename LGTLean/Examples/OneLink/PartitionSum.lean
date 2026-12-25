/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.Defs
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The sum over partitions `Q_N(r, q)` and the coefficients `B_N(r, q)`

The source defines `Q_N(r, q) = Σ_{λ ⊢ r} d(λ) d(λ + q^N)` (arXiv:2008.00773, equation `QSUN`),
with `d(λ)` the dimension of the representation `λ` of the symmetric group, equation `dim_l`, and
states that `Q_N(r, q) = (r + q N)! A_N(q) B_N(r, q)` (equation `QSUN_small`) with `B_N(r, q)`
given by equation `BNrs`. `LGT.OneLink.coeffQ_eq` proves this for all `N`, `r` and `q ≥ 0`, so the
function `H_N` of `LGTLean.Examples.OneLink.Defs` is the one built from the sum over partitions.

A partition of `r` is, as in the source, a sequence `λ_1 ≥ ⋯ ≥ λ_N ≥ 0` with sum `r`. The source
writes `dim_l` with the number `l(λ)` of nonzero parts; here the product runs over all `N` entries,
which is the same number, and is what the source needs for `λ + q^N`.
-/

open Finset

open scoped Nat Matrix

namespace LGT.OneLink

/-- The dimension `d(λ)` of the representation `λ` of the symmetric group `S_{|λ|}`, equation
`dim_l` of arXiv:2008.00773:
`|λ|! ∏_{i<j} (λ_i - λ_j + j - i) / ∏_i (λ_i + N - i)!`, the index `i` starting from `1`. -/
noncomputable def dimSym {N : ℕ} (lam : Fin N → ℕ) : ℝ :=
  (∑ i, lam i)! * (∏ i, ∏ j ∈ Ioi i, ((lam i : ℝ) - lam j + (j : ℕ) - (i : ℕ))) /
    ∏ i : Fin N, ((lam i + (N - 1 - i))! : ℝ)

/-- `Q_N(r, q) = Σ_{λ ⊢ r} d(λ) d(λ + q^N)`, equation `QSUN` of arXiv:2008.00773. -/
noncomputable def coeffQ (N r q : ℕ) : ℝ :=
  open Classical in
  ∑ lam ∈ (piAntidiag (univ : Finset (Fin N)) r).filter Antitone,
    dimSym lam * dimSym fun i ↦ lam i + q

theorem dimSym_eq {N : ℕ} (lam : Fin N → ℕ) :
    dimSym lam = (∑ i, lam i)! * detA N fun i ↦ lam i.rev := by
  have h1 : ∏ i : Fin N, ((lam i + (N - 1 - i))! : ℝ) =
      ∏ i : Fin N, ((lam i.rev + i)! : ℝ) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun i _ ↦ ?_
    have : N - 1 - (i.rev : ℕ) = i := by rw [Fin.val_rev]; omega
    rw [Fin.revPerm_apply, this]
  have h2 : ∏ i : Fin N, ∏ j ∈ Ioi i, ((lam i : ℝ) - lam j + (j : ℕ) - (i : ℕ)) =
      ∏ i : Fin N, ∏ j ∈ Ioi i, (((lam j.rev + j : ℕ) : ℝ) - ((lam i.rev + i : ℕ) : ℝ)) := by
    rw [prod_sigma', prod_sigma']
    refine prod_nbij' (fun p ↦ ⟨p.2.rev, p.1.rev⟩) (fun p ↦ ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h; simpa using h
    · rintro ⟨i, j⟩ h; simpa using h
    · rintro ⟨i, j⟩ _; simp
    · rintro ⟨i, j⟩ _; simp
    · rintro ⟨i, j⟩ _
      have hi := i.2
      have hj := j.2
      simp only [Fin.rev_rev, Fin.val_rev, Nat.cast_add, Nat.cast_sub (Nat.succ_le_of_lt hi),
        Nat.cast_sub (Nat.succ_le_of_lt hj)]
      push_cast
      ring
  rw [dimSym, h1, h2, detA_eq, Matrix.det_vandermonde, prod_inv_distrib]
  ring

/-- `det 1 / (l_i + q - j)!`, as a function of `l = κ + (0, 1, …, N - 1)`. -/
private noncomputable def detL (N q : ℕ) (l : Fin N → ℕ) : ℝ :=
  (Matrix.of fun i j : Fin N ↦ rfac (l i + q - j)).det

private theorem detA_eq_detL (N q : ℕ) (k : Fin N → ℕ) :
    detA N (fun i ↦ k i + q) = detL N q fun i ↦ k i + i := by
  rw [detA, detL]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  push_cast
  ring

private theorem detL_comp (N q : ℕ) (l : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    detL N q (l ∘ σ) = (Equiv.Perm.sign σ : ℤ) * detL N q l := by
  rw [detL, detL, ← Matrix.det_permute]
  rfl

/-- A sum over injective sequences, sorted. -/
private theorem sum_injective_eq {N : ℕ} (R : ℕ) (F : (Fin N → ℕ) → ℝ)
    (hF : ∀ l, ¬ Function.Injective l → F l = 0)
    [DecidablePred (StrictMono (α := Fin N) (β := ℕ))] :
    ∑ l ∈ piAntidiag (univ : Finset (Fin N)) R, F l =
      ∑ l ∈ (piAntidiag (univ : Finset (Fin N)) R).filter StrictMono,
        ∑ σ : Equiv.Perm (Fin N), F (l ∘ σ) := by
  classical
  rw [← sum_filter_of_ne (p := Function.Injective) fun l _ h ↦ by_contra fun h' ↦ h (hF l h'),
    ← sum_product']
  refine sum_nbij' (fun l ↦ (l ∘ Tuple.sort l, (Tuple.sort l)⁻¹)) (fun p ↦ p.1 ∘ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hl
    simp only [mem_product, mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
    refine ⟨?_, (Tuple.monotone_sort l).strictMono_of_injective
      (hl.2.comp (Tuple.sort l).injective)⟩
    rw [← hl.1]
    exact Equiv.sum_comp (Tuple.sort l) l
  · rintro ⟨l, σ⟩ hl
    simp only [mem_product, mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hl ⊢
    refine ⟨?_, hl.2.injective.comp σ.injective⟩
    rw [← hl.1]
    exact Equiv.sum_comp σ l
  · intro l _
    ext i
    simp
  · rintro ⟨l, σ⟩ hl
    simp only [mem_product, mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hl
    have h1 : (l ∘ σ) ∘ Tuple.sort (l ∘ σ) = (l ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin N)) := by
      refine Tuple.unique_monotone (Tuple.monotone_sort _) ?_
      have : (l ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin N)) = l := by ext i; simp
      rw [this]
      exact hl.2.monotone
    have h2 : Tuple.sort (l ∘ σ) = σ⁻¹ := by
      ext1 i
      exact (hl.2.injective.comp σ.injective) (congrFun h1 i)
    simp only [h2, inv_inv, Prod.mk.injEq, and_true]
    ext i
    simp
  · intro l _
    congr 1
    ext i
    simp

/-- The Cauchy–Binet form of the sum over compositions. -/
private theorem sum_composition_eq (N r q : ℕ) :
    open Classical in
    ∑ k ∈ piAntidiag (univ : Finset (Fin N)) r,
        (∏ i, ((k i)! : ℝ)⁻¹) * detA N (fun i ↦ k i + q) =
      ∑ k ∈ (piAntidiag (univ : Finset (Fin N)) r).filter Monotone,
        detA N k * detA N fun i ↦ k i + q := by
  classical
  let e : ℕ := ∑ i : Fin N, (i : ℕ)
  let F : (Fin N → ℕ) → ℝ := fun l ↦ (∏ i, rfac ((l i : ℤ) - (i : ℕ))) * detL N q l
  have hF (l : Fin N → ℕ) (hl : ¬ Function.Injective l) : F l = 0 := by
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, l i = l j ∧ i ≠ j := by
      simpa [Function.Injective] using hl
    have : detL N q l = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext a; simp [hij])
    simp only [F, this, mul_zero]
  have hge (l : Fin N → ℕ) (hl : F l ≠ 0) (i : Fin N) : (i : ℕ) ≤ l i := by
    by_contra h
    apply hl
    have : rfac ((l i : ℤ) - (i : ℕ)) = 0 := rfac_of_neg (by omega)
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) this) _
  have h1 : ∑ k ∈ piAntidiag (univ : Finset (Fin N)) r,
        (∏ i, ((k i)! : ℝ)⁻¹) * detA N (fun i ↦ k i + q) =
      ∑ l ∈ piAntidiag (univ : Finset (Fin N)) (r + e), F l := by
    refine sum_bij_ne_zero (fun k _ _ i ↦ k i + i) ?_ ?_ ?_ ?_
    · intro k hk _
      simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hk ⊢
      rw [sum_add_distrib, hk]
    · intro k _ _ k' _ _ h
      ext i
      simpa using congrFun h i
    · intro l hl hl0
      have hg := hge l hl0
      refine ⟨fun i ↦ l i - i, ?_, ?_, ?_⟩
      · simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hl ⊢
        have : ∑ i : Fin N, (l i - (i : ℕ)) + e = r + e := by
          rw [← hl, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hg i)
        omega
      · intro h
        apply hl0
        rw [detA_eq_detL] at h
        have h3 : (fun i : Fin N ↦ l i - (i : ℕ) + i) = l :=
          funext fun i ↦ Nat.sub_add_cancel (hg i)
        rw [h3] at h
        rw [← h]
        simp only [F]
        congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        rw [← Nat.cast_sub (hg i), rfac_natCast]
      · exact funext fun i ↦ Nat.sub_add_cancel (hg i)
    · intro k _ _
      rw [detA_eq_detL]
      simp only [F]
      congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      push_cast
      rw [add_sub_cancel_right, rfac_natCast]
  rw [h1, sum_injective_eq _ F hF]
  have h2 (l : Fin N → ℕ) : ∑ σ : Equiv.Perm (Fin N), F (l ∘ σ) = detL N 0 l * detL N q l := by
    simp only [F, detL_comp]
    have h3 : detL N 0 l = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, rfac ((l (σ i) : ℤ) + (0 : ℕ) - (i : ℕ)) := Matrix.det_apply' _
    rw [h3, sum_mul]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [Function.comp_apply, Nat.cast_zero, add_zero]
    ring
  simp_rw [h2]
  symm
  refine sum_nbij' (fun k i ↦ k i + i) (fun l i ↦ l i - i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hk ⊢
    refine ⟨by rw [sum_add_distrib, hk.1], fun i j hij ↦ ?_⟩
    have := hk.2 hij.le
    have h3 : (i : ℕ) < j := hij
    dsimp only
    omega
  · intro l hl
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hl ⊢
    have hle (i : Fin N) : (i : ℕ) ≤ l i := by
      obtain ⟨i, hi⟩ := i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h3 := ih (by omega)
        have h4 : l ⟨i, by omega⟩ < l ⟨i + 1, hi⟩ := hl.2 (by simp [Fin.lt_def])
        dsimp only at h3 ⊢
        omega
    constructor
    · have : ∑ i : Fin N, (l i - (i : ℕ)) + e = r + e := by
        rw [← hl.1, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      omega
    · have key (n : ℕ) (i j : Fin N) (h : (j : ℕ) = i + n) : l i + n ≤ l j := by
        induction n generalizing j with
        | zero => obtain rfl : j = i := Fin.ext (by simpa using h); simp
        | succ n ih =>
          have h3 := ih ⟨i + n, by omega⟩ rfl
          have h4 : l ⟨i + n, by omega⟩ < l j := hl.2 (by simp [Fin.lt_def]; omega)
          omega
      intro i j hij
      have h3 : (i : ℕ) ≤ j := hij
      have h4 := key (j - i) i j (by omega)
      dsimp only
      omega
  · intro k _
    simp
  · intro l hl
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hl
    ext i
    have hle (i : Fin N) : (i : ℕ) ≤ l i := by
      obtain ⟨i, hi⟩ := i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h3 := ih (by omega)
        have h4 : l ⟨i, by omega⟩ < l ⟨i + 1, hi⟩ := hl.2 (by simp [Fin.lt_def])
        dsimp only at h3 ⊢
        omega
    exact Nat.sub_add_cancel (hle i)
  · intro k _
    rw [detA_eq_detL, ← detA_eq_detL N 0]
    rfl

/-- **Equation `QSUN_small` of arXiv:2008.00773**:
`Σ_{λ ⊢ r} d(λ) d(λ + q^N) = (r + q N)! A_N(q) B_N(r, q)`, with `B_N(r, q)` given by equation
`BNrs`. It holds for every `r`, not only for `r ≤ N`. -/
theorem coeffQ_eq (N r q : ℕ) :
    coeffQ N r q = (r + q * N)! * coeffA N q * coeffB N r q := by
  classical
  have h1 : coeffQ N r q = r ! * (r + q * N)! *
      ∑ k ∈ (piAntidiag (univ : Finset (Fin N)) r).filter Monotone,
        detA N k * detA N fun i ↦ k i + q := by
    rw [coeffQ, mul_sum]
    refine sum_nbij' (fun lam i ↦ lam i.rev) (fun k i ↦ k i.rev) ?_ ?_ ?_ ?_ ?_
    · intro lam h
      simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h ⊢
      exact ⟨by rw [← h.1]; exact Equiv.sum_comp Fin.revPerm lam,
        fun i j hij ↦ h.2 (Fin.rev_le_rev.mpr hij)⟩
    · intro lam h
      simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h ⊢
      exact ⟨by rw [← h.1]; exact Equiv.sum_comp Fin.revPerm lam,
        fun i j hij ↦ h.2 (Fin.rev_le_rev.mpr hij)⟩
    · intro lam _; simp
    · intro lam _; simp
    · intro lam h
      simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h
      rw [dimSym_eq, dimSym_eq, sum_add_distrib, h.1]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [mul_comm N q]
      ring
  rw [h1, ← sum_composition_eq, coeffB, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h2 := coeffA_ne_zero N q
  rw [prod_inv_distrib]
  field_simp

end LGT.OneLink
