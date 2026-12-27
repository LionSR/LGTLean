/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The links and plaquettes of the hypercubic torus in plane waves

The incidence matrix of the links and plaquettes, without signs, has in plane waves with the
momentum `k` the matrix `B(k)` with one row for each direction `κ` of a link and one column for each
pair of directions `q = {μ, ν}` of a plaquette: `1 + e^{i k_ν}` for `κ = μ`, `1 + e^{i k_μ}` for
`κ = ν`, and zero otherwise (`LGT.linkWave`). So the plane waves of the numbers of common links of
two plaquettes are the elements of `B(k)ᵀ B(-k)` (`LGT.sum_addChar_mul_card_inter_links`).
-/

open Finset

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]

/-- **The incidence matrix of links and plaquettes at the momentum `k`**, without signs. -/
def linkWave (k : Fin D → ℂ) (κ : Fin D) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) : ℂ :=
  (if κ = q.val.1 then 1 + Complex.exp (Complex.I * k q.val.2) else 0) +
    if κ = q.val.2 then 1 + Complex.exp (Complex.I * k q.val.1) else 0

/-- The plaquettes that contain a given link, in plane waves. -/
theorem sum_addChar_mem_links {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (q : {μν : Fin D × Fin D // μν.1 < μν.2}) (e : (Fin D → ZMod L) × Fin D) :
    ∑ z, (if e ∈ (hypercubicSquares L D (z, q)).2.links then χ (-z) else 0) =
      χ (-e.1) * linkWave k e.2 q := by
  obtain ⟨w, κ⟩ := e
  have hne := q.property.ne
  have h1 : ∀ ρ : Fin D, ∑ z : Fin D → ZMod L,
      (if w = z ∨ w = z + Pi.single ρ 1 then χ (-z) else 0) =
        χ (-w) * (1 + Complex.exp (Complex.I * k ρ)) := fun ρ ↦ by
    have h2 : (univ.filter fun z : Fin D → ZMod L ↦ w = z ∨ w = z + Pi.single ρ 1) =
        {w, w - Pi.single ρ 1} := by
      ext z
      rw [mem_filter, mem_insert, mem_singleton, eq_comm (a := w), eq_sub_iff_add_eq,
        eq_comm (a := w) (b := z + _)]
      simp
    rw [← sum_filter, h2, sum_pair fun h ↦ ?_, neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul, hk]
    · ring
    have h3 := congrFun (sub_eq_self.1 h.symm) ρ
    rw [Pi.single_eq_same, Pi.zero_apply] at h3
    exact one_ne_zero h3
  simp only [mem_links_hypercubicSquares_iff, linkWave]
  by_cases h2 : κ = q.val.1
  · have h3 : κ ≠ q.val.2 := fun h ↦ hne (h2.symm.trans h)
    simp only [h2, true_and, hne, false_and, or_false, ite_true, ite_false, add_zero]
    exact h1 _
  · by_cases h3 : κ = q.val.2
    · simp only [h3, true_and, hne.symm, false_and, false_or, ite_true, ite_false, zero_add]
      exact h1 _
    · simp [h2, h3]

/-- **The numbers of common links of two plaquettes, in plane waves.** -/
theorem sum_addChar_mul_card_inter_links {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (q q' : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    ∑ z, χ (-z) * (((hypercubicSquares L D (0, q')).2.links ∩
        (hypercubicSquares L D (z, q)).2.links).card : ℂ) =
      ∑ κ, linkWave k κ q * linkWave (-k) κ q' := by
  have h1 : ∀ z, χ (-z) * (((hypercubicSquares L D (0, q')).2.links ∩
      (hypercubicSquares L D (z, q)).2.links).card : ℂ) =
        ∑ e ∈ (hypercubicSquares L D (0, q')).2.links,
          if e ∈ (hypercubicSquares L D (z, q)).2.links then χ (-z) else 0 := fun z ↦ by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [sum_addChar_mem_links hk]
  have h2 : ∀ μ, χ (-Pi.single μ 1) = Complex.exp (Complex.I * (-k) μ) := fun μ ↦ by
    rw [AddChar.map_neg_eq_inv, hk, ← Complex.exp_neg, Pi.neg_apply, mul_neg]
  rw [sum_links_hypercubicSquares]
  simp only [zero_add, neg_zero, AddChar.map_zero_eq_one, one_mul, h2]
  have h3 : ∀ κ, linkWave k κ q * linkWave (-k) κ q' =
      (if κ = q'.val.1 then linkWave k κ q * (1 + Complex.exp (Complex.I * (-k) q'.val.2)) else 0) +
        if κ = q'.val.2 then linkWave k κ q * (1 + Complex.exp (Complex.I * (-k) q'.val.1))
          else 0 := fun κ ↦ by
    rw [linkWave.eq_1 (-k), mul_add, mul_ite, mul_ite, mul_zero]
  simp_rw [h3]
  rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)]
  ring

omit [NeZero L] [Fact (1 < L)] in
theorem linkWave_neg_ofReal (k : Fin D → ℝ) (κ : Fin D)
    (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    linkWave (-fun μ ↦ (k μ : ℂ)) κ q = starRingEnd ℂ (linkWave (fun μ ↦ (k μ : ℂ)) κ q) := by
  have h1 : ∀ μ, 1 + Complex.exp (Complex.I * (-fun μ ↦ (k μ : ℂ)) μ) =
      starRingEnd ℂ (1 + Complex.exp (Complex.I * k μ)) := fun μ ↦ by
    rw [map_add, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Pi.neg_apply, mul_neg, neg_mul]
  simp only [linkWave, h1, map_add, apply_ite (starRingEnd ℂ), map_zero, map_one]

/-- The elements of the incidence matrix at a real momentum. -/
theorem norm_linkWave_le (k : Fin D → ℝ) (κ : Fin D) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    ‖linkWave (fun μ ↦ (k μ : ℂ)) κ q‖ ≤ if κ = q.val.1 ∨ κ = q.val.2 then 2 else 0 := by
  have h2 : ∀ μ, ‖1 + Complex.exp (Complex.I * k μ)‖ ≤ 2 := fun μ ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  rw [linkWave]
  by_cases h3 : κ = q.val.1
  · have h4 : κ ≠ q.val.2 := fun h ↦ q.property.ne (h3.symm.trans h)
    rw [ite_eq_left h3, ite_eq_right h4, ite_eq_left (Or.inl h3), add_zero]
    exact h2 _
  · rw [ite_eq_right h3, zero_add]
    by_cases h4 : κ = q.val.2
    · rw [ite_eq_left h4, ite_eq_left (Or.inr h4)]
      exact h2 _
    · rw [ite_eq_right h4, ite_eq_right (by tauto), norm_zero]

private theorem sum_directions_eq_two {R : Type*} [Semiring R]
    (q : {μν : Fin D × Fin D // μν.1 < μν.2}) (x : R) :
    ∑ κ, (if κ = q.val.1 ∨ κ = q.val.2 then x else 0) = 2 * x := by
  have h1 : (univ.filter fun κ ↦ κ = q.val.1 ∨ κ = q.val.2) = {q.val.1, q.val.2} := by
    ext κ
    simp
  rw [← sum_filter, h1, sum_pair q.property.ne, two_mul]

/-- **The norm of the incidence matrix at a real momentum** is at most `√(8 (D - 1))`. -/
theorem sum_norm_sum_linkWave_sq_le (k : Fin D → ℝ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ) :
    ∑ κ, ‖∑ q, linkWave (fun μ ↦ (k μ : ℂ)) κ q * v q‖ ^ 2 ≤
      8 * ((D - 1 : ℕ) : ℝ) * ∑ q, ‖v q‖ ^ 2 := by
  have h1 : ∀ κ, ‖∑ q, linkWave (fun μ ↦ (k μ : ℂ)) κ q * v q‖ ^ 2 ≤ 4 * ((D - 1 : ℕ) : ℝ) *
      ∑ q, if κ = q.val.1 ∨ κ = q.val.2 then ‖v q‖ ^ 2 else 0 := fun κ ↦ by
    have h2 : ‖∑ q, linkWave (fun μ ↦ (k μ : ℂ)) κ q * v q‖ ≤
        ∑ q ∈ univ.filter fun q : {μν : Fin D × Fin D // μν.1 < μν.2} ↦
          κ = q.val.1 ∨ κ = q.val.2, 2 * ‖v q‖ := by
      rw [sum_filter]
      refine (norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (norm_linkWave_le k κ q) (norm_nonneg _)).trans
        (le_of_eq ?_)
      rw [ite_mul, zero_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (sq_sum_le_card_mul_sum_sq.trans
      (le_of_eq ?_))
    rw [card_directions_containing, ← sum_filter]
    simp_rw [mul_pow]
    rw [← mul_sum]
    ring
  refine (sum_le_sum fun κ _ ↦ h1 κ).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp_rw [sum_directions_eq_two]
  rw [← mul_sum]
  ring

theorem linkWave_zero (κ : Fin D) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    linkWave (0 : Fin D → ℂ) κ q = if κ = q.val.1 ∨ κ = q.val.2 then 2 else 0 := by
  have h2 : (1 : ℂ) + 1 = 2 := by norm_num
  simp only [linkWave, Pi.zero_apply, mul_zero, Complex.exp_zero, h2]
  by_cases h3 : κ = q.val.1
  · have h4 : κ ≠ q.val.2 := fun h ↦ q.property.ne (h3.symm.trans h)
    simp [h3, q.property.ne]
  · by_cases h4 : κ = q.val.2
    · simp [h4, q.property.ne']
    · simp [h3, h4]

/-- At the momentum zero the constant vector is an eigenvector of `Bᵀ B` with the largest possible
eigenvalue `8 (D - 1)`. -/
theorem sum_linkWave_zero (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    ∑ q', ∑ κ, linkWave 0 κ q * linkWave (-0) κ q' = 8 * ((D - 1 : ℕ) : ℂ) := by
  rw [neg_zero, sum_comm]
  simp_rw [linkWave_zero, ← mul_sum]
  have h2 : ∀ κ : Fin D, ∑ q' : {μν : Fin D × Fin D // μν.1 < μν.2},
      (if κ = q'.val.1 ∨ κ = q'.val.2 then (2 : ℂ) else 0) = 2 * ((D - 1 : ℕ) : ℂ) := fun κ ↦ by
    rw [← sum_filter, sum_const, card_directions_containing, nsmul_eq_mul, mul_comm]
  simp_rw [h2]
  rw [← sum_mul]
  rw [sum_directions_eq_two]
  ring

end LGT

end
