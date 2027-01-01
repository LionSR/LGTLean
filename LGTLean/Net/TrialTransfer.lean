/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxProjection
import LGTLean.Net.SymmetricBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Comparing the ground energies of two operators by trial states

Let `J_i`, `i ∈ I`, be finitely many maps from a space `M` to a space `M'` with
`Σ_i ⟨J_i x, J_i x⟩ = ⟨x, x⟩`. If the energies of the trial states `J_i x` satisfy
`Σ_i ⟨J_i x, H' J_i x⟩ ≤ ⟨x, H x⟩ + C ⟨x, x⟩`, the lowest min–max value of `H'` is at most that of
`H` plus `C` (`ManyBody.minMaxValueOn_zero_le_add_of_sum_isometry`). No ground state is needed: the
two values are infima.

The other lemmas are the inner product of product vectors
(`ManyBody.basisInner_tensorProduct_tmul`, `ManyBody.basisInner_piTensorProduct_tprod`) and the
bounds on the quadratic form of a diagonal operator.

The file mentions no gauge theory and belongs in QICLean.
-/

open scoped TensorProduct

noncomputable section

namespace ManyBody

/-! ### The inner product of product vectors -/

/-- The inner product of the tensor product of two bases is the product of the inner products. -/
theorem basisInner_tensorProduct_tmul {κ κ' N N' : Type*} [AddCommGroup N]
    [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] (b : Module.Basis κ ℂ N)
    (b' : Module.Basis κ' ℂ N') (u v : N) (u' v' : N') :
    basisInner (b.tensorProduct b') (u ⊗ₜ u') (v ⊗ₜ v') =
      basisInner b u v * basisInner b' u' v' := by
  classical
  rw [basisInner_eq_sum _ (s := (b.repr u).support ×ˢ (b'.repr u').support),
    basisInner_eq_sum b subset_rfl, basisInner_eq_sum b' subset_rfl, Finset.sum_mul_sum,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, star_mul']
    ring
  · rintro ⟨i, j⟩ h
    rw [Finsupp.mem_support_iff, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at h
    rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩

/-- The inner product of a finite tensor product of bases is the product of the inner products. -/
theorem basisInner_piTensorProduct_tprod {S : Type*} [Fintype S] {κ N : S → Type*}
    [∀ s, AddCommGroup (N s)] [∀ s, Module ℂ (N s)] (b : ∀ s, Module.Basis (κ s) ℂ (N s))
    (u v : ∀ s, N s) :
    basisInner (Basis.piTensorProduct b) (PiTensorProduct.tprod ℂ u) (PiTensorProduct.tprod ℂ v) =
      ∏ s, basisInner (b s) (u s) (v s) := by
  classical
  rw [basisInner_eq_sum _ (s := Fintype.piFinset fun s ↦ ((b s).repr (u s)).support),
    Finset.prod_congr rfl fun s _ ↦ basisInner_eq_sum (b s) subset_rfl (v s),
    Finset.prod_univ_sum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Basis.piTensorProduct_repr_tprod_apply, star_prod, Finset.prod_mul_distrib]
  · intro p h
    rw [Finsupp.mem_support_iff, Basis.piTensorProduct_repr_tprod_apply,
      Finset.prod_ne_zero_iff] at h
    exact Fintype.mem_piFinset.2 fun s ↦ Finsupp.mem_support_iff.2 (h s (Finset.mem_univ s))

variable {κ κ' M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {b : Module.Basis κ ℂ M} {b' : Module.Basis κ' ℂ M'}

/-! ### The quadratic form of a diagonal operator -/

/-- The quadratic form of a diagonal operator is at least its least eigenvalue. -/
theorem mul_le_re_basisInner_of_eigenbasis {A : Module.End ℂ M} {ev : κ → ℝ}
    (hA : ∀ k, A (b k) = (ev k : ℂ) • b k) {c : ℝ} (hc : ∀ k, c ≤ ev k) (x : M) :
    c * (basisInner b x x).re ≤ (basisInner b x (A x)).re := by
  rw [basisInner_apply_of_eigenbasis b hA, basisInner_self_eq_sum, Complex.ofReal_re,
    Complex.ofReal_re, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k) (by positivity)

/-- The quadratic form of a diagonal operator is at most its largest eigenvalue. -/
theorem re_basisInner_le_mul_of_eigenbasis {A : Module.End ℂ M} {ev : κ → ℝ}
    (hA : ∀ k, A (b k) = (ev k : ℂ) • b k) {c : ℝ} (hc : ∀ k, ev k ≤ c) (x : M) :
    (basisInner b x (A x)).re ≤ c * (basisInner b x x).re := by
  rw [basisInner_apply_of_eigenbasis b hA, basisInner_self_eq_sum, Complex.ofReal_re,
    Complex.ofReal_re, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k) (by positivity)

/-! ### Trial states -/

/-- **Transfer of the ground energy by trial states.** If `Σ_i ⟨J_i x, J_i x⟩ = ⟨x, x⟩`, the maps
`J_i` send `L` to `L'`, and the energies of the states `J_i x` add up to at most
`⟨x, H x⟩ + C ⟨x, x⟩` for `x ∈ L`, then the lowest min–max value of `H'` on `L'` is at most `C` more
than that of `H` on `L`. -/
theorem minMaxValueOn_zero_le_add_of_sum_isometry {I : Type*} [Fintype I] {J : I → M →ₗ[ℂ] M'}
    {H : Module.End ℂ M} {H' : Module.End ℂ M'} {L : Submodule ℂ M} {L' : Submodule ℂ M'}
    (hJ : ∀ x, ∑ i, basisInner b' (J i x) (J i x) = basisInner b x x)
    (hL : ∀ i, ∀ x ∈ L, J i x ∈ L') {c C : ℝ}
    (hc : ∀ y ∈ L', c * (basisInner b' y y).re ≤ (basisInner b' y (H' y)).re)
    (hC : ∀ x ∈ L, ∑ i, (basisInner b' (J i x) (H' (J i x))).re ≤
      (basisInner b x (H x)).re + C * (basisInner b x x).re)
    (hne : (minMaxBoundsOn b H L 0).Nonempty) :
    minMaxValueOn b' H' L' 0 ≤ minMaxValueOn b H L 0 + C := by
  refine le_of_forall_gt_imp_ge_of_dense fun e he ↦ ?_
  obtain ⟨x, hx, h0, hxe⟩ := exists_re_basisInner_le_of_lt (e := e - C) hne (by linarith)
  have hpos := re_basisInner_self_pos (b := b) h0
  refine le_of_mul_le_mul_right ?_ hpos
  have h1 : minMaxValueOn b' H' L' 0 * (basisInner b x x).re ≤
      ∑ i, (basisInner b' (J i x) (H' (J i x))).re := by
    rw [← hJ x, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ minMaxValueOn_zero_mul_le hc (hL i x hx)
  have h2 := hC x hx
  linarith

end ManyBody

end
