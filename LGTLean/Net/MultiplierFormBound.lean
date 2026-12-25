/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RelativeFormBound

/-!
# Weights on the matrix elements of a bounded operator

Let `T` be an operator with `‖T‖ ≤ c` on the finite linear combinations of an orthonormal basis,
and let every basis vector `b_k` have a label `lab k`. Let `T'` have the matrix elements of `T`
multiplied by weights `s (lab j) (lab k)` that depend on the labels only. If `T` connects every
label with at most `r` labels, and `|s μ ν - 1| ≤ q μ`, `|s μ ν - 1| ≤ q ν` for connected labels,
then

`|⟨x, T' x⟩ - ⟨x, T x⟩| ≤ c r ∑_k q (lab k) |x_k|²`

(`ManyBody.abs_re_basisInner_multiplier_sub_le`). For operators with one matrix element in each row
and each column this is `ManyBody.norm_basisInner_monomial_le`.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M ν : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {T T' : Module.End ℂ M} [DecidableEq ν]

variable (b) in
/-- The part of the vector `x` on the basis vectors with the label `μ`. -/
def labelPart (lab : κ → ν) (x : M) (μ : ν) : M :=
  ∑ k ∈ (b.repr x).support with lab k = μ, b.repr x k • b k

variable {lab : κ → ν}

theorem sum_labelPart (x : M) :
    ∑ μ ∈ (b.repr x).support.image lab, labelPart b lab x μ = x := by
  simp only [labelPart]
  rw [Finset.sum_fiberwise_of_maps_to fun k hk ↦ Finset.mem_image_of_mem lab hk]
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]

theorem basisInner_labelPart (S : Module.End ℂ M) (x : M) (μ μ' : ν) :
    basisInner b (labelPart b lab x μ) (S (labelPart b lab x μ')) =
      ∑ j ∈ (b.repr x).support with lab j = μ, ∑ k ∈ (b.repr x).support with lab k = μ',
        star (b.repr x j) * (b.repr x k * b.repr (S (b k)) j) := by
  simp only [labelPart, map_sum, LinearMap.sum_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    basisInner_basis_left, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [starRingEnd_apply]
  ring

theorem re_basisInner_labelPart_self (x : M) (μ : ν) :
    (basisInner b (labelPart b lab x μ) (labelPart b lab x μ)).re =
      ∑ k ∈ (b.repr x).support with lab k = μ, ‖b.repr x k‖ ^ 2 := by
  classical
  have h := basisInner_labelPart (b := b) (lab := lab) 1 x μ μ
  rw [one_apply_eq_self] at h
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [one_apply_eq_self, b.repr_self, Finsupp.single_eq_same, mul_one, mul_comm]
    change (b.repr x j * (starRingEnd ℂ) (b.repr x j)).re = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro k _ hk
    rw [one_apply_eq_self, b.repr_self, Finsupp.single_eq_of_ne hk.symm]
    simp
  · exact fun h ↦ absurd hj h

omit [DecidableEq ν] in
/-- **The form of an operator changes little under weights close to one.** -/
theorem abs_re_basisInner_multiplier_sub_le {c : ℝ} (hc : 0 ≤ c) (hT : IsL2Bounded b T c)
    {s : ν → ν → ℝ} (hs : ∀ k j, b.repr (T' (b k)) j = s (lab j) (lab k) * b.repr (T (b k)) j)
    {R : ν → ν → Prop} [DecidableRel R] (hR : ∀ μ μ', R μ μ' → R μ' μ)
    (hTR : ∀ k j, b.repr (T (b k)) j ≠ 0 → R (lab j) (lab k)) {r : ℕ}
    (hr : ∀ (A : Finset ν) (μ : ν), (A.filter fun μ' ↦ R μ μ').card ≤ r) {q : ν → ℝ}
    (hq0 : ∀ μ, 0 ≤ q μ) (hq : ∀ μ μ', R μ μ' → |s μ μ' - 1| ≤ q μ)
    (hq' : ∀ μ μ', R μ μ' → |s μ μ' - 1| ≤ q μ') (x : M) :
    |(basisInner b x (T' x)).re - (basisInner b x (T x)).re| ≤
      c * r * (b.repr x).sum fun k z ↦ q (lab k) * ‖z‖ ^ 2 := by
  classical
  set A := (b.repr x).support.image lab with hA
  set p := labelPart b lab x with hp
  set n : ν → ℝ := fun μ ↦ ‖toL2 b (p μ)‖ with hn
  have hexp : ∀ S : Module.End ℂ M, basisInner b x (S x) =
      ∑ μ ∈ A, ∑ μ' ∈ A, basisInner b (p μ) (S (p μ')) := fun S ↦ by
    conv_lhs => rw [← sum_labelPart (b := b) (lab := lab) x]
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm
  have hmul : ∀ μ μ', basisInner b (p μ) (T' (p μ')) =
      s μ μ' * basisInner b (p μ) (T (p μ')) := fun μ μ' ↦ by
    rw [hp, basisInner_labelPart, basisInner_labelPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hs, (Finset.mem_filter.1 hj).2, (Finset.mem_filter.1 hk).2]
    ring
  have hzero : ∀ μ μ', ¬R μ μ' → basisInner b (p μ) (T (p μ')) = 0 := fun μ μ' h ↦ by
    rw [hp, basisInner_labelPart]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases h0 : b.repr (T (b k)) j = 0
    · rw [h0, mul_zero, mul_zero]
    · exact absurd (by
        have := hTR k j h0
        rwa [(Finset.mem_filter.1 hj).2, (Finset.mem_filter.1 hk).2] at this) h
  have hterm : ∀ μ μ', |((s μ μ' - 1 : ℝ) * basisInner b (p μ) (T (p μ')) : ℂ).re| ≤
      if R μ μ' then c / 2 * (q μ * n μ ^ 2 + q μ' * n μ' ^ 2) else 0 := fun μ μ' ↦ by
    split_ifs with h
    · rw [Complex.re_ofReal_mul, abs_mul]
      have h1 : |(basisInner b (p μ) (T (p μ'))).re| ≤ n μ * (c * n μ') :=
        (abs_re_basisInner_le _ _).trans (mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _))
      have h2 : 0 ≤ n μ := norm_nonneg _
      have h3 : 0 ≤ n μ' := norm_nonneg _
      have h4 : |s μ μ' - 1| * (n μ * (c * n μ')) ≤
          |s μ μ' - 1| * (c / 2 * (n μ ^ 2 + n μ' ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [mul_nonneg hc (sq_nonneg (n μ - n μ'))]
      refine ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans h4).trans ?_
      have h5 := mul_le_mul_of_nonneg_right (hq _ _ h) (sq_nonneg (n μ))
      have h6 := mul_le_mul_of_nonneg_right (hq' _ _ h) (sq_nonneg (n μ'))
      have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) (by positivity : 0 ≤ c / 2)
      linarith
    · rw [hzero _ _ h]; simp
  have hnsq : ∀ μ, n μ ^ 2 = ∑ k ∈ (b.repr x).support with lab k = μ, ‖b.repr x k‖ ^ 2 := fun μ ↦ by
    rw [hn, ← re_basisInner_self, hp, re_basisInner_labelPart_self]
  have hsum : ∑ μ ∈ A, q μ * n μ ^ 2 = (b.repr x).sum fun k z ↦ q (lab k) * ‖z‖ ^ 2 := by
    rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to
      (fun k hk ↦ Finset.mem_image_of_mem lab hk : ∀ k ∈ (b.repr x).support, lab k ∈ A)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hnsq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2]
  have hcount : ∀ μ, ∑ μ' ∈ A, (if R μ μ' then c / 2 * (q μ * n μ ^ 2) else 0) ≤
      r * (c / 2 * (q μ * n μ ^ 2)) := fun μ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hr A μ) ?_
    have := hq0 μ
    positivity
  have hdiff : (basisInner b x (T' x)).re - (basisInner b x (T x)).re =
      ∑ μ ∈ A, ∑ μ' ∈ A, ((s μ μ' - 1 : ℝ) * basisInner b (p μ) (T (p μ')) : ℂ).re := by
    rw [hexp T', hexp T, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [hmul, ← Complex.sub_re]
    congr 1
    push_cast; ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun μ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ' _ ↦ hterm μ μ')).trans ?_)
  have hsplit : ∑ μ ∈ A, ∑ μ' ∈ A,
      (if R μ μ' then c / 2 * (q μ * n μ ^ 2 + q μ' * n μ' ^ 2) else 0) =
      ∑ μ ∈ A, ∑ μ' ∈ A, (if R μ μ' then c / 2 * (q μ * n μ ^ 2) else 0) +
        ∑ μ ∈ A, ∑ μ' ∈ A, (if R μ μ' then c / 2 * (q μ * n μ ^ 2) else 0) := by
    conv_rhs => rw [add_comm]; arg 1; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun μ' _ ↦ ?_
    by_cases h : R μ μ'
    · rw [ite_eq_left h, ite_eq_left (hR _ _ h), ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hR _ _ h'), ite_eq_right h, add_zero]
  rw [hsplit]
  have h1 := Finset.sum_le_sum fun μ (_ : μ ∈ A) ↦ hcount μ
  have h2 : ∑ μ ∈ A, (r : ℝ) * (c / 2 * (q μ * n μ ^ 2)) = c * r / 2 * ∑ μ ∈ A, q μ * n μ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2, hsum] at h1
  linarith

end ManyBody

end
