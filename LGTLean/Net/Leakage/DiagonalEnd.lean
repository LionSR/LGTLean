/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Generator

/-!
# Operators diagonal in a basis

Let `b` be a basis, indexed by `κ`, of a vector space `M` with the norm in which `b` is orthonormal.
A function `f` on `κ`, bounded or not, defines the operator `ManyBody.diagonalEnd b f` that
multiplies the coefficients in the basis `b` by `f`. This file contains its products, sums and
commutators, and the bound of its norm by `sup |f|`.
-/

open LGT

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

variable (b) in
/-- The operator that multiplies the coefficients in the basis `b` by the function `f`. -/
def diagonalEnd (f : κ → ℂ) : Module.End ℂ M := b.constr ℂ fun k ↦ f k • b k

/-- The basis vector `b k` is an eigenvector of `diagonalEnd b f` with the eigenvalue `f k`. -/
theorem diagonalEnd_basis (f : κ → ℂ) (k : κ) : diagonalEnd b f (b k) = f k • b k :=
  b.constr_basis ℂ _ k

/-- The coefficient of `diagonalEnd b f x` at `j` is `f j` times that of `x`. -/
theorem repr_diagonalEnd (f : κ → ℂ) (x : M) (j : κ) :
    b.repr (diagonalEnd b f x) j = f j * b.repr x j := by
  classical
  induction b.mem_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [diagonalEnd_basis, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, Finsupp.add_apply, hy, hz, mul_add]
  | smul a y _ hy => simp only [map_smul, Finsupp.smul_apply, hy, smul_eq_mul]; ring

/-- Two operators with the same matrix elements in the basis `b` are equal. -/
theorem end_ext {A B : Module.End ℂ M} (h : ∀ k j, b.repr (A (b k)) j = b.repr (B (b k)) j) :
    A = B :=
  b.ext fun k ↦ b.repr.injective (Finsupp.ext (h k))

theorem repr_mul_diagonalEnd (T : Module.End ℂ M) (f : κ → ℂ) (k j : κ) :
    b.repr ((T * diagonalEnd b f) (b k)) j = b.repr (T (b k)) j * f k := by
  rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm]

theorem repr_diagonalEnd_mul (T : Module.End ℂ M) (f : κ → ℂ) (k j : κ) :
    b.repr ((diagonalEnd b f * T) (b k)) j = f j * b.repr (T (b k)) j := by
  rw [mul_apply_eq_comp, repr_diagonalEnd]

/-- The matrix element of `[diagonalEnd b f, T]` from `k` to `j` is `(f j - f k)` times that of `T`.
-/
theorem repr_lie_diagonalEnd (T : Module.End ℂ M) (f : κ → ℂ) (k j : κ) :
    b.repr (⁅diagonalEnd b f, T⁆ (b k)) j = (f j - f k) * b.repr (T (b k)) j := by
  rw [Ring.lie_def, LinearMap.sub_apply, map_sub, Finsupp.sub_apply, repr_diagonalEnd_mul,
    repr_mul_diagonalEnd]
  ring

theorem diagonalEnd_sum {ι : Type*} (s : Finset ι) (f : ι → κ → ℂ) :
    diagonalEnd b (fun k ↦ ∑ i ∈ s, f i k) = ∑ i ∈ s, diagonalEnd b (f i) := b.ext fun k ↦ by
  rw [diagonalEnd_basis, LinearMap.sum_apply, Finset.sum_smul]
  simp only [diagonalEnd_basis]

/-- The product of two diagonal operators is the diagonal operator of the product of the functions.
-/
theorem diagonalEnd_mul_diagonalEnd (f g : κ → ℂ) :
    diagonalEnd b f * diagonalEnd b g = diagonalEnd b fun k ↦ f k * g k := b.ext fun k ↦ by
  rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, diagonalEnd_basis, diagonalEnd_basis,
    smul_smul, mul_comm]

/-- Operators that are diagonal in the same basis commute. -/
theorem commute_diagonalEnd (f g : κ → ℂ) : Commute (diagonalEnd b f) (diagonalEnd b g) := by
  rw [Commute, SemiconjBy, diagonalEnd_mul_diagonalEnd, diagonalEnd_mul_diagonalEnd]
  simp only [mul_comm]

/-- If `F` and `G` are diagonal in the basis `b`, then `[F, T G] = [F, T] G`. -/
theorem lie_diagonalEnd_mul (f g : κ → ℂ) (T : Module.End ℂ M) :
    ⁅diagonalEnd b f, T * diagonalEnd b g⁆ = ⁅diagonalEnd b f, T⁆ * diagonalEnd b g := by
  rw [Ring.lie_def, Ring.lie_def, mul_assoc T, (commute_diagonalEnd g f).eq]
  noncomm_ring

/-- If `|f k| ≤ |g k|` for all `k`, then the image of every `x` under the diagonal operator of `f`
has at most the norm of its image under that of `g`. -/
theorem norm_toL2_diagonalEnd_mono {f g : κ → ℂ} (h : ∀ k, ‖f k‖ ≤ ‖g k‖) (x : M) :
    ‖toL2 b (diagonalEnd b f x)‖ ≤ ‖toL2 b (diagonalEnd b g x)‖ := by
  classical
  have hs : ∀ f : κ → ℂ, (b.repr (diagonalEnd b f x)).support ⊆ (b.repr x).support := by
    intro f j hj
    rw [Finsupp.mem_support_iff, repr_diagonalEnd] at hj
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hj)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_toL2_sq _ _ (hs f), norm_toL2_sq _ _ (hs g)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [repr_diagonalEnd, repr_diagonalEnd, norm_mul, norm_mul]
  have := h j
  gcongr

/-- If `|f k| ≤ C` for all `k`, then the diagonal operator of `f` has norm at most `C`, for `C ≥ 0`.
-/
theorem isL2Bounded_diagonalEnd {f : κ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    IsL2Bounded b (diagonalEnd b f) C :=
  isL2Bounded_of_basis (σ := id) (diagonalEnd_basis f) Function.injective_id.injOn hC h

/-- If `A` and `B` have norm at most `C ≥ 0` and `C'`, then `A B` has norm at most `C C'`. -/
theorem IsL2Bounded.mul {A B : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded b A C) (hC : 0 ≤ C)
    (hB : IsL2Bounded b B C') : IsL2Bounded b (A * B) (C * C') := fun x ↦
  (hA (B x)).trans ((mul_le_mul_of_nonneg_left (hB x) hC).trans_eq (mul_assoc _ _ _).symm)

end ManyBody
