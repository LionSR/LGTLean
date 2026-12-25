/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutoffProjection
import LGTLean.Net.Leakage.Window

/-!
# Eigenvalues of two operators with comparable quadratic forms

Let `H` and `H'` be operators on finite linear combinations of an orthonormal basis `b`.

* If `⟨x, H x⟩ ≤ a ⟨x, H' x⟩ + c ‖x‖²` on a subspace `L' ≤ L` with `a ≥ 0`, then the min–max values
  satisfy `μ_k(H, L) ≤ a μ_k(H', L') + c` (`ManyBody.minMaxValueOn_le_mul_add`).
* If `H = D + ∑ T_a` with `D` diagonal and `‖T_a‖ ≤ c_a`, `v = ∑ c_a`, and the forms of `H` and `H'`
  differ by at most `ε ⟨x, D x⟩`, then they differ by at most `ε (⟨x, H x⟩ + v ‖x‖²)`
  (`ManyBody.IsDiagonalAddTerms.abs_sub_le_of_diagonal`).
* A monomial operator `A b_k = a_k b_{σ k}`, with `σ` injective where `a_k ≠ 0` and
  `|a_k| ≤ q_k`, `|a_k| ≤ q_{σ k}`, has the form bound `|⟨x, A x⟩| ≤ ∑_k q_k |x_k|²`
  (`ManyBody.norm_basisInner_monomial_le`): Schur's test for one matrix element in each row and
  each column.

The operators `H'` need not differ from `H` by a bounded operator of small norm: a small change of
the coefficients of `T_a` at small `D` and a change of order one at large `D` is allowed.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H H' : Module.End ℂ M} {L L' : Submodule ℂ M}

/-- **Comparison of min–max values by quadratic forms.** -/
theorem minMaxValueOn_le_mul_add (hL : L' ≤ L) {a c : ℝ} (ha : 0 ≤ a) {k : ℕ}
    (h : ∀ x ∈ L', (basisInner b x (H x)).re ≤
      a * (basisInner b x (H' x)).re + c * (basisInner b x x).re)
    (hb : BddBelow (minMaxBoundsOn b H L k)) (hne : (minMaxBoundsOn b H' L' k).Nonempty) :
    minMaxValueOn b H L k ≤ a * minMaxValueOn b H' L' k + c := by
  have h1 : ∀ e ∈ minMaxBoundsOn b H' L' k, minMaxValueOn b H L k ≤ a * e + c := by
    rintro e ⟨W, hWL, hW, hWe⟩
    refine csInf_le hb ⟨W, hWL.trans hL, hW, fun x hx ↦ (h x (hWL hx)).trans ?_⟩
    have := mul_le_mul_of_nonneg_left (hWe x hx) ha
    linarith
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨e, he⟩ := hne
    simpa using h1 e he
  · have h2 : (minMaxValueOn b H L k - c) / a ≤ minMaxValueOn b H' L' k :=
      le_csInf hne fun e he ↦ by
        rw [div_le_iff₀ ha]
        linarith [h1 e he]
    rw [div_le_iff₀ ha] at h2
    linarith

/-- **The form bound of a monomial operator** with coefficients bounded by a function `q` of the
initial and of the final basis vector. -/
theorem norm_basisInner_monomial_le {A : Module.End ℂ M} {a : κ → ℂ} {σ : κ → κ}
    (hA : ∀ k, A (b k) = a k • b (σ k)) (hσ : Set.InjOn σ {k | a k ≠ 0}) {q : κ → ℝ}
    (h1 : ∀ k, ‖a k‖ ≤ q k) (h2 : ∀ k, ‖a k‖ ≤ q (σ k)) (x : M) :
    ‖basisInner b x (A x)‖ ≤ (b.repr x).sum fun k z ↦ q k * ‖z‖ ^ 2 := by
  classical
  set s := (b.repr x).support with hs
  have hq : ∀ k, 0 ≤ q k := fun k ↦ (norm_nonneg _).trans (h1 k)
  have hx : A x = ∑ k ∈ s, b.repr x k • a k • b (σ k) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hA]
  have hin : basisInner b x (A x) = ∑ k ∈ s, b.repr x k * (a k * star (b.repr x (σ k))) := by
    rw [hx, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, basisInner_basis_right, smul_eq_mul, smul_eq_mul]
  have h0 : Set.InjOn σ ↑(s.filter fun k ↦ a k ≠ 0 ∧ σ k ∈ s) := hσ.mono fun k hk ↦
    (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2.1
  have h3 : ∑ k ∈ s, ‖a k‖ * ‖b.repr x (σ k)‖ ^ 2 ≤ ∑ k ∈ s, q k * ‖b.repr x k‖ ^ 2 := by
    rw [← Finset.sum_filter_of_ne (p := fun k ↦ a k ≠ 0 ∧ σ k ∈ s) fun k _ hk ↦
      ⟨fun h0 ↦ hk (by rw [h0]; simp), Finsupp.mem_support_iff.2 fun h0 ↦ hk (by rw [h0]; simp)⟩]
    calc _ ≤ ∑ k ∈ s.filter fun k ↦ a k ≠ 0 ∧ σ k ∈ s, q (σ k) * ‖b.repr x (σ k)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h2 k) (sq_nonneg _)
      _ = ∑ j ∈ (s.filter fun k ↦ a k ≠ 0 ∧ σ k ∈ s).image σ, q j * ‖b.repr x j‖ ^ 2 :=
          (Finset.sum_image (f := fun j ↦ q j * ‖b.repr x j‖ ^ 2) h0).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          exact (Finset.mem_filter.1 hk).2.2) fun k _ _ ↦ mul_nonneg (hq k) (sq_nonneg _)
  have h4 : ∑ k ∈ s, ‖a k‖ * ‖b.repr x k‖ ^ 2 ≤ ∑ k ∈ s, q k * ‖b.repr x k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h1 k) (sq_nonneg _)
  have h5 : ‖basisInner b x (A x)‖ ≤
      ∑ k ∈ s, (‖a k‖ * ‖b.repr x k‖ ^ 2 + ‖a k‖ * ‖b.repr x (σ k)‖ ^ 2) / 2 := by
    rw [hin]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    nlinarith [mul_nonneg (norm_nonneg (a k)) (sq_nonneg (‖b.repr x k‖ - ‖b.repr x (σ k)‖))]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h5
  rw [Finsupp.sum]
  linarith

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  (h : IsDiagonalAddTerms b H ω T c)

include h

/-- **The diagonal energy is bounded by the energy**:
`∑_k ω_k |x_k|² ≤ ⟨x, H x⟩ + (∑_a c_a) ‖x‖²`. -/
theorem sum_diagonal_le (x : M) :
    ((b.repr x).sum fun k z ↦ ω k * ‖z‖ ^ 2) ≤
      (basisInner b x (H x)).re + (∑ a, c a) * (basisInner b x x).re := by
  have h1 := basisInner_apply_of_eigenbasis b (T := diagonalEnd b fun k ↦ (ω k : ℂ)) (ev := ω)
    (diagonalEnd_basis _) x
  have h2 : (basisInner b x (H x)).re =
      ((b.repr x).sum fun k z ↦ ω k * ‖z‖ ^ 2) + ∑ a, (basisInner b x (T a x)).re := by
    rw [h.eq_add, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Complex.add_re, h1,
      Complex.ofReal_re, Complex.re_sum, Finsupp.sum]
  have h3 : ∀ a, -(c a * (basisInner b x x).re) ≤ (basisInner b x (T a x)).re := fun a ↦ by
    have h4 := (abs_le.1 (abs_re_basisInner_le (b := b) x (T a x))).1
    have h5 := mul_le_mul_of_nonneg_left (h.bounded a x) (norm_nonneg (toL2 b x))
    rw [re_basisInner_self]
    linarith
  have h4 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h3 a
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h4
  linarith

/-- **A perturbation bounded by the diagonal energy** is bounded by the energy. -/
theorem abs_sub_le_of_diagonal {ε : ℝ} (hε : 0 ≤ ε) {x : M}
    (hx : |(basisInner b x (H' x)).re - (basisInner b x (H x)).re| ≤
      ε * (b.repr x).sum fun k z ↦ ω k * ‖z‖ ^ 2) :
    |(basisInner b x (H' x)).re - (basisInner b x (H x)).re| ≤
      ε * ((basisInner b x (H x)).re + (∑ a, c a) * (basisInner b x x).re) :=
  hx.trans (mul_le_mul_of_nonneg_left (h.sum_diagonal_le x) hε)

section Relative

variable {ε : ℝ} (hε : 0 ≤ ε)
  (hx : ∀ x ∈ L', |(basisInner b x (H' x)).re - (basisInner b x (H x)).re| ≤
    ε * (b.repr x).sum fun k z ↦ ω k * ‖z‖ ^ 2)

include hε hx

/-- **The eigenvalues of the perturbed operator from below**: if the forms of `H` and `H'` differ on
`L' ≤ L` by at most `ε < 1` times the diagonal energy, then
`μ_k(H, L) ≤ (μ_k(H', L') + ε v) / (1 - ε)` with `v = ∑ c_a`. -/
theorem minMaxValueOn_le_div (hε1 : ε < 1) (hL : L' ≤ L) {k : ℕ}
    (hb : BddBelow (minMaxBoundsOn b H L k)) (hne : (minMaxBoundsOn b H' L' k).Nonempty) :
    minMaxValueOn b H L k ≤ (minMaxValueOn b H' L' k + ε * ∑ a, c a) / (1 - ε) := by
  have h0 : 0 < 1 - ε := by linarith
  have h1 := minMaxValueOn_le_mul_add (b := b) (H := H) (H' := H') hL (inv_nonneg.2 h0.le)
    (c := (1 - ε)⁻¹ * (ε * ∑ a, c a)) (fun x hxL ↦ ?_) hb hne
  · rw [div_eq_inv_mul, mul_add]; exact h1
  · have h2 := (abs_le.1 (h.abs_sub_le_of_diagonal hε (hx x hxL))).1
    rw [mul_assoc, ← mul_add, ← div_eq_inv_mul, le_div_iff₀ h0]
    linarith

/-- **The eigenvalues of the perturbed operator from above**, on the same space:
`μ_k(H', L') ≤ (1 + ε) μ_k(H, L') + ε v`. -/
theorem minMaxValueOn_le_mul {k : ℕ}
    (hb : BddBelow (minMaxBoundsOn b H' L' k)) (hne : (minMaxBoundsOn b H L' k).Nonempty) :
    minMaxValueOn b H' L' k ≤ (1 + ε) * minMaxValueOn b H L' k + ε * ∑ a, c a := by
  refine minMaxValueOn_le_mul_add le_rfl (by linarith) (fun x hxL ↦ ?_) hb hne
  have h2 := (abs_le.1 (h.abs_sub_le_of_diagonal hε (hx x hxL))).2
  linarith

end Relative

end IsDiagonalAddTerms

end ManyBody

end
