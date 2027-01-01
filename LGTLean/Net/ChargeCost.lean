/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.MinMaxProjection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basic

/-!
# The energy of a multiplet of operators

Let `H` be an operator on a complex vector space `M` with an orthonormal basis and let `E₀` be a
lower bound of its form. Let `u_{ab}` be operators with adjoints `v_{ba}` and
`Σ_b v_{ba} u_{a'b} = δ_{aa'}`, which commute with `H - α Σ_c F_c²` and transform under the
operators `F_c` with matrices `t_c`, `[F_c, u_{ab}] = -Σ_x (t_c)_{ax} u_{xb}`. The states
`w_b = Σ_a u_{ab} Y_a` have energy at least `E₀`, and this is an inequality for the family `Y`
(`ManyBody.re_matrixForm_nonneg_of_multiplet`):

`0 ≤ ⟨Y, (α⁻¹ (H - E₀) + K - 2 S) Y⟩`, `S = Σ_c t_cᵀ ⊗ F_c`, if `Σ_c t_c² ≤ K`.

Let now `G_c` be symmetric operators which commute with `h` and with `Q = Σ_c G_c²`, and let
`0 ≤ ⟨Y, (h - 2 S) Y⟩` for `S = Σ_c s_c ⊗ G_c`. For a state `y` with `Q y = q y` the matrix `S` has
large eigenvalues on the span of the families with entries in the algebra of the `G_c`:

* if the inequality holds for `s_c` and for `-s_cᵀ`, `tr (s_c s_d) = δ_{cd}/2` and
  `Σ_c s_c² ≤ K`, then `2 √(K q) ‖y‖² ≤ (1 + 2 |n| K) ⟨y, h y⟩`
  (`ManyBody.two_mul_sqrt_mul_le_of_matrixForm`);
* if `S² = Q/4 + S/2`, as for the group `SU(2)`, and `q = j (j + 1)` with `j > 0`, then
  `(j + 1) ‖y‖² ≤ ⟨y, h y⟩` (`ManyBody.add_one_mul_le_of_matrixForm`).

*Proof of the second part.* Test the inequality on the columns of `S + L`, applied to `y`, and sum
over the columns. The result is a trace of a polynomial in `S`; the trace of `S²` is `Q/2`, the
traces of `S` for `s_c` and `-s_cᵀ` cancel, and `S ≥ -L` for `L = √(K q)` bounds the trace of `S³`.
For `SU(2)` one takes `L = j/2`, and `S (S + j/2) = (j + 1)/2 (S + j/2)` on these states.

The file mentions no gauge theory; it belongs in QICLean once `ManyBody.basisInner` is there.

## Main definitions

* `ManyBody.matrixForm` — the form `Σ_{a,a'} ⟨Y_a, A_{aa'} Y_{a'}⟩` of a matrix of operators.
* `ManyBody.scalarMatrix`, `ManyBody.chargeMatrix` — `t ⊗ 1` and `Σ_c t_c ⊗ G_c`.
-/

open Matrix Module
open scoped ComplexOrder MatrixOrder

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)
  {n : Type*} [Fintype n]

/-- The form `Σ_{a,a'} ⟨Y_a, A_{aa'} Y_{a'}⟩` of a matrix of operators on a family of states. -/
def matrixForm (Y : n → M) : Matrix n n (Module.End ℂ M) →ₗ[ℂ] ℂ where
  toFun A := ∑ a, ∑ a', basisInner b (Y a) (A a a' (Y a'))
  map_add' A B := by
    simp only [Matrix.add_apply, LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, LinearMap.smul_apply, map_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem matrixForm_apply (Y : n → M) (A : Matrix n n (Module.End ℂ M)) :
    matrixForm b Y A = ∑ a, ∑ a', basisInner b (Y a) (A a a' (Y a')) :=
  rfl

variable {b}

/-- The form of `B A B` for a symmetric matrix `B` of operators. -/
theorem matrixForm_mul_mul {B : Matrix n n (Module.End ℂ M)}
    (hB : ∀ a a', IsAdjoint b (B a a') (B a' a)) (A : Matrix n n (Module.End ℂ M)) (Y : n → M) :
    matrixForm b Y (B * A * B) = matrixForm b (fun a ↦ ∑ a', B a a' (Y a')) A := by
  have h1 : ∀ a a', basisInner b (∑ x, B a x (Y x)) (A a a' (∑ x, B a' x (Y x))) =
      ∑ x, ∑ x', basisInner b (Y x) ((B x a * A a a' * B a' x') (Y x')) := fun a a' ↦ by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hB, map_sum, map_sum, map_sum]
    rfl
  simp only [matrixForm_apply, h1]
  simp only [Matrix.mul_apply, Finset.sum_mul, LinearMap.sum_apply, map_sum]
  calc _ = ∑ x, ∑ x', ∑ a, ∑ a', basisInner b (Y x) ((B x a * A a a' * B a' x') (Y x')) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ x', ∑ a', basisInner b (Y x) ((B x a * A a a' * B a' x') (Y x')) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ a', ∑ x', basisInner b (Y x) ((B x a * A a a' * B a' x') (Y x')) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ a', ∑ x', basisInner b (Y x) ((B x a * A a a' * B a' x') (Y x')) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The forms of `A` on the columns of `B`, applied to a state, add up to the trace of `B A B`. -/
theorem sum_matrixForm_columns {B : Matrix n n (Module.End ℂ M)}
    (hB : ∀ a a', IsAdjoint b (B a a') (B a' a)) (A : Matrix n n (Module.End ℂ M)) (y : M) :
    ∑ s, matrixForm b (fun a ↦ B a s y) A = basisInner b y ((B * A * B).trace y) := by
  simp only [matrixForm_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ hB _ _ _ _

variable [DecidableEq n]

/-- The matrix `t ⊗ 1` of operators. -/
def scalarMatrix (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Matrix n n ℂ →ₐ[ℂ] Matrix n n (Module.End ℂ M) :=
  (Algebra.ofId ℂ (Module.End ℂ M)).mapMatrix

theorem scalarMatrix_apply (t : Matrix n n ℂ) (a a' : n) :
    scalarMatrix M t a a' = t a a' • (1 : Module.End ℂ M) := by
  change algebraMap ℂ (Module.End ℂ M) (t a a') = _
  rw [Algebra.algebraMap_eq_smul_one]

theorem commute_scalarMatrix (t : Matrix n n ℂ) (g : Module.End ℂ M) :
    Commute (scalarMatrix M t) (Matrix.scalar n g) := by
  refine Matrix.ext fun a a' ↦ ?_
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, scalarMatrix_apply,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scalarMatrix_mul_scalar_apply (t : Matrix n n ℂ) (g : Module.End ℂ M) (a a' : n) :
    (scalarMatrix M t * Matrix.scalar n g) a a' = t a a' • g := by
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, scalarMatrix_apply, smul_mul_assoc, one_mul]

theorem trace_scalarMatrix_mul_scalar (t : Matrix n n ℂ) (g : Module.End ℂ M) :
    (scalarMatrix M t * Matrix.scalar n g).trace = t.trace • g := by
  simp only [Matrix.trace, Matrix.diag, scalarMatrix_mul_scalar_apply, Finset.sum_smul]

omit [DecidableEq n] in
theorem trace_mul_scalar [DecidableEq n] (A : Matrix n n (Module.End ℂ M)) (g : Module.End ℂ M) :
    (A * Matrix.scalar n g).trace = A.trace * g := by
  simp only [Matrix.trace, Matrix.diag, Matrix.scalar_apply, Matrix.mul_diagonal, Finset.sum_mul]

theorem trace_scalar_mul (A : Matrix n n (Module.End ℂ M)) (g : Module.End ℂ M) :
    (Matrix.scalar n g * A).trace = g * A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.scalar_apply, Matrix.diagonal_mul, Finset.mul_sum]

/-- A positive semidefinite matrix has a nonnegative form. -/
theorem re_matrixForm_scalarMatrix_nonneg {t : Matrix n n ℂ} (ht : t.PosSemidef) (Y : n → M) :
    0 ≤ (matrixForm b Y (scalarMatrix M t)).re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have h : matrixForm b Y (scalarMatrix M (Bᴴ * B)) =
      ∑ k, basisInner b (∑ a, B k a • Y a) (∑ a, B k a • Y a) := by
    simp only [matrixForm_apply, scalarMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, map_sum, LinearMap.sum_apply,
      map_smulₛₗ, smul_eq_mul, Finset.sum_mul, starRingEnd_apply, Finset.mul_sum]
    calc _ = ∑ a, ∑ k, ∑ a', star (B k a) * B k a' * basisInner b (Y a) (Y a') :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ a', star (B k a) * B k a' * basisInner b (Y a) (Y a') := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
  rw [h, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ ↦ re_basisInner_self_nonneg _

variable {ι : Type*} [Fintype ι]

/-- The matrix `Σ_c t_c ⊗ G_c` of operators. -/
def chargeMatrix (t : ι → Matrix n n ℂ) (g : ι → Module.End ℂ M) :
    Matrix n n (Module.End ℂ M) :=
  ∑ c, scalarMatrix M (t c) * Matrix.scalar n (g c)

theorem chargeMatrix_apply (t : ι → Matrix n n ℂ) (g : ι → Module.End ℂ M) (a a' : n) :
    chargeMatrix t g a a' = ∑ c, t c a a' • g c := by
  rw [chargeMatrix, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ ↦ scalarMatrix_mul_scalar_apply _ _ _ _

theorem trace_chargeMatrix (t : ι → Matrix n n ℂ) (g : ι → Module.End ℂ M) :
    (chargeMatrix t g).trace = ∑ c, (t c).trace • g c := by
  rw [chargeMatrix, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun c _ ↦ trace_scalarMatrix_mul_scalar _ _

theorem chargeMatrix_mul_self (t : ι → Matrix n n ℂ) (g : ι → Module.End ℂ M) :
    chargeMatrix t g * chargeMatrix t g =
      ∑ c, ∑ d, scalarMatrix M (t c * t d) * Matrix.scalar n (g c * g d) := by
  rw [chargeMatrix, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (Matrix.scalar n (g c)),
    ← (commute_scalarMatrix (t d) (g c)).eq, mul_assoc]

/-- `tr S² = Σ_c G_c² / 2` for matrices with `tr (t_c t_d) = δ_{cd}/2`. -/
theorem trace_chargeMatrix_mul_self [DecidableEq ι] {t : ι → Matrix n n ℂ}
    (ht : ∀ c d, (t c * t d).trace = if c = d then 1 / 2 else 0) (g : ι → Module.End ℂ M) :
    (chargeMatrix t g * chargeMatrix t g).trace = (1 / 2 : ℂ) • ∑ c, g c * g c := by
  simp only [chargeMatrix_mul_self, Matrix.trace_sum, trace_scalarMatrix_mul_scalar, ht, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]

theorem isAdjoint_chargeMatrix {t : ι → Matrix n n ℂ} (ht : ∀ c, (t c).IsHermitian)
    {g : ι → Module.End ℂ M} (hg : ∀ c, IsAdjoint b (g c) (g c)) (a a' : n) :
    IsAdjoint b (chargeMatrix t g a a') (chargeMatrix t g a' a) := by
  rw [chargeMatrix_apply, chargeMatrix_apply]
  refine .sum _ fun c _ ↦ ?_
  have h := (hg c).smul (t c a a')
  rwa [(ht c).apply] at h

theorem commute_chargeMatrix {t : ι → Matrix n n ℂ} {g : ι → Module.End ℂ M}
    {h : Module.End ℂ M} (hg : ∀ c, Commute h (g c)) :
    Commute (Matrix.scalar n h) (chargeMatrix t g) :=
  Commute.sum_right _ _ _ fun c _ ↦
    (commute_scalarMatrix (t c) h).symm.mul_right ((hg c).map (Matrix.scalar n))

omit [Fintype n] [DecidableEq n] in
theorem isAdjoint_add_smul_one {B : Matrix n n (Module.End ℂ M)} [DecidableEq n]
    (hB : ∀ a a', IsAdjoint b (B a a') (B a' a)) (r : ℝ) (a a' : n) :
    IsAdjoint b ((B + (r : ℂ) • (1 : Matrix n n (Module.End ℂ M))) a a')
      ((B + (r : ℂ) • (1 : Matrix n n (Module.End ℂ M))) a' a) := by
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  refine (hB a a').add ?_
  by_cases h : a = a'
  · subst h
    rw [Matrix.one_apply_eq]
    have := (IsAdjoint.one (b := b)).smul (r : ℂ)
    rwa [Complex.star_def, Complex.conj_ofReal] at this
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), smul_zero]
    exact .zero

/-! ### The inequality of a multiplet -/

/-- **The energy of a multiplet.** The states `Σ_a u_{ab} Y_a` have energy at least `E₀`. -/
theorem re_matrixForm_nonneg_of_multiplet {H : Module.End ℂ M} {E₀ : ℝ}
    (hE : ∀ x, E₀ * (basisInner b x x).re ≤ (basisInner b x (H x)).re)
    {u v : Matrix n n (Module.End ℂ M)} (hv : ∀ a k, IsAdjoint b (u a k) (v k a))
    (huv : ∀ a a', ∑ k, v k a * u a' k = if a = a' then 1 else 0)
    {t : ι → Matrix n n ℂ} {F : ι → Module.End ℂ M}
    (hF : ∀ c a k, F c * u a k - u a k * F c = -∑ x, t c a x • u x k) {α : ℝ} (hα : 0 < α)
    (hH : ∀ a k, Commute (H - (α : ℂ) • ∑ c, F c * F c) (u a k)) {K : ℝ}
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c).PosSemidef) (Y : n → M) :
    0 ≤ (matrixForm b Y (Matrix.scalar n (((α⁻¹ : ℝ) : ℂ) • (H - (E₀ : ℂ) • 1) + (K : ℂ) • 1) -
      (2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ) F)).re := by
  set C := ∑ c, F c * F c with hC
  -- the electric energy of the multiplet
  have h1 : ∀ a a', ∑ k, v k a * (C * u a' k) = (if a = a' then C else 0) -
      (2 : ℂ) • ∑ c, t c a' a • F c + (∑ c, t c * t c) a' a • (1 : Module.End ℂ M) := by
    intro a a'
    have h2 : ∀ c k, F c * F c * u a' k = u a' k * (F c * F c) -
        (2 : ℂ) • ∑ x, t c a' x • (u x k * F c) + ∑ x, (t c * t c) a' x • u x k := by
      intro c k
      have e1 : ∀ y, F c * u y k = u y k * F c - ∑ x, t c y x • u x k := fun y ↦ by
        rw [sub_eq_add_neg, ← hF c y k]
        abel
      have e2 : F c * ∑ x, t c a' x • u x k = ∑ x, t c a' x • (u x k * F c) -
          ∑ x, (t c * t c) a' x • u x k := by
        simp only [Finset.mul_sum, mul_smul_comm, e1, smul_sub, Finset.sum_sub_distrib,
          Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [sub_right_inj]
        exact Finset.sum_comm
      rw [mul_assoc, e1, mul_sub, ← mul_assoc, e1, sub_mul, e2, Finset.sum_mul, two_smul]
      simp only [smul_mul_assoc, mul_assoc]
      abel
    have h3 : ∀ (X : Module.End ℂ M) (x : n), ∑ k, v k a * (u x k * X) =
        if a = x then X else 0 := fun X x ↦ by
      simp only [← mul_assoc, ← Finset.sum_mul, huv, ite_mul, one_mul, zero_mul]
    have h3' : ∀ x : n, ∑ k, v k a * u x k = if a = x then 1 else 0 := huv a
    calc ∑ k, v k a * (C * u a' k)
        = ∑ c, (∑ k, v k a * (u a' k * (F c * F c)) -
            (2 : ℂ) • ∑ x, t c a' x • ∑ k, v k a * (u x k * F c) +
              ∑ x, (t c * t c) a' x • ∑ k, v k a * u x k) := by
          simp only [hC, Finset.sum_mul, Finset.mul_sum, h2, mul_add, mul_sub, mul_smul_comm,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
          rw [Finset.sum_comm]
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          simp only [h3, h3', smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.sum_apply, Finset.sum_smul,
            Finset.smul_sum]
          congr 2
          split_ifs <;> simp [hC]
  -- the energy of the multiplet
  have h4 : ∀ a a', ∑ k, v k a * ((H - (E₀ : ℂ) • 1) * u a' k) =
      (Matrix.scalar n (H - (E₀ : ℂ) • 1) - (α : ℂ) • ((2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ) F) +
        (α : ℂ) • scalarMatrix M (∑ c, t c * t c)ᵀ) a a' := by
    intro a a'
    have h5 : ∀ k, (H - (E₀ : ℂ) • 1) * u a' k = u a' k * (H - (E₀ : ℂ) • 1 - (α : ℂ) • C) +
        (α : ℂ) • (C * u a' k) := fun k ↦ by
      have h6 := (hH a' k).eq
      rw [sub_mul, mul_sub, smul_mul_assoc] at h6
      rw [sub_mul, mul_sub, mul_sub, ← sub_eq_iff_eq_add, sub_right_comm, h6, smul_mul_assoc,
        one_mul, mul_smul_comm, mul_smul_comm, mul_one]
      abel
    simp only [h5, mul_add, mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum, h1]
    simp only [← mul_assoc, ← Finset.sum_mul, huv]
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, chargeMatrix_apply, scalarMatrix_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    simp only [Matrix.transpose_apply]
    split_ifs
    · rw [one_mul, smul_add, smul_sub]
      abel
    · rw [zero_mul, smul_add, smul_sub, smul_zero]
      abel
  have h7 : 0 ≤ (matrixForm b Y (Matrix.scalar n (H - (E₀ : ℂ) • 1) -
      (α : ℂ) • ((2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ) F) +
        (α : ℂ) • scalarMatrix M (∑ c, t c * t c)ᵀ)).re := by
    have h8 : matrixForm b Y (Matrix.scalar n (H - (E₀ : ℂ) • 1) -
        (α : ℂ) • ((2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ) F) +
          (α : ℂ) • scalarMatrix M (∑ c, t c * t c)ᵀ) =
        ∑ k, basisInner b (∑ a, u a k (Y a)) ((H - (E₀ : ℂ) • 1) (∑ a, u a k (Y a))) := by
      simp only [matrixForm_apply, ← h4, map_sum, LinearMap.sum_apply]
      calc _ = ∑ a, ∑ k, ∑ a', basisInner b (Y a)
              ((v k a * ((H - (E₀ : ℂ) • 1) * u a' k)) (Y a')) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦
              ((hv a k) _ _).symm
    rw [h8, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have h9 := hE (∑ a, u a k (Y a))
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  have h10 := re_matrixForm_scalarMatrix_nonneg (b := b) hK.transpose Y
  have h11 : Matrix.scalar n (((α⁻¹ : ℝ) : ℂ) • (H - (E₀ : ℂ) • 1) + (K : ℂ) • 1) -
      (2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ) F =
      ((α⁻¹ : ℝ) : ℂ) • (Matrix.scalar n (H - (E₀ : ℂ) • 1) -
        (α : ℂ) • ((2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ) F) +
          (α : ℂ) • scalarMatrix M (∑ c, t c * t c)ᵀ) +
        scalarMatrix M ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c)ᵀ := by
    have h12 : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hα.ne', Complex.ofReal_one]
    have h13 : ∀ (r : ℂ) (x : Module.End ℂ M),
        Matrix.scalar n (r • x) = r • Matrix.scalar n x := fun r x ↦ by
      rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_smul]
      rfl
    rw [map_add, h13, h13, map_one, smul_add, smul_sub, smul_smul _ _ ((2 : ℂ) • _),
      smul_smul _ _ (scalarMatrix M _), h12, one_smul, one_smul, Matrix.transpose_sub,
      map_sub (scalarMatrix M), Matrix.transpose_smul, Matrix.transpose_one,
      map_smul (scalarMatrix M), map_one]
    abel
  rw [h11, map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg (inv_nonneg.2 hα.le) h7) h10

/-! ### The energy of a charge -/

variable {G : ι → Module.End ℂ M} (hG : ∀ c, IsAdjoint b (G c) (G c))
  (hGQ : ∀ c, Commute (G c) (∑ d, G d * G d)) {h : Module.End ℂ M} (hh : ∀ c, Commute h (G c))
  {q : ℝ} {y : M} (hy : (∑ c, G c * G c) y = (q : ℂ) • y)

include hG in
/-- `Σ_c t_c ⊗ G_c ≥ -√(K q)` on families with `Σ_c G_c² = q`. -/
theorem neg_sqrt_mul_le_matrixForm {t : ι → Matrix n n ℂ}
    (ht : ∀ c, (t c).IsHermitian) {K : ℝ} (hK0 : 0 < K) (hq : 0 < q)
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c).PosSemidef) {Y : n → M}
    (hY : ∀ a, (∑ c, G c * G c) (Y a) = (q : ℂ) • Y a) :
    0 ≤ (matrixForm b Y (chargeMatrix t G + ((√(K * q) : ℝ) : ℂ) • 1)).re := by
  set L := √(K * q) with hL
  have hL0 : 0 < L := Real.sqrt_pos.2 (mul_pos hK0 hq)
  have hL2 : L * L = K * q := Real.mul_self_sqrt (mul_pos hK0 hq).le
  set τ := L / K with hτ
  have hτ0 : 0 < τ := div_pos hL0 hK0
  have hτ2 : τ * τ * K = q := by
    rw [hτ]
    field_simp
    rw [sq, hL2]
  let Z : ι → Matrix n n (Module.End ℂ M) := fun c ↦
    Matrix.scalar n (G c) + (τ : ℂ) • scalarMatrix M (t c)
  have hZ : ∀ c a a', IsAdjoint b (Z c a a') (Z c a' a) := fun c a a' ↦ by
    simp only [Z, Matrix.add_apply, Matrix.smul_apply, scalarMatrix_apply]
    refine .add ?_ ?_
    · rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases haa : a = a'
      · subst haa
        simpa using hG c
      · rw [ite_eq_right haa, ite_eq_right (Ne.symm haa)]
        exact .zero
    · have h1 := ((IsAdjoint.one (b := b)).smul (t c a a')).smul (τ : ℂ)
      rwa [(ht c).apply, Complex.star_def, Complex.conj_ofReal] at h1
  have h1 : 0 ≤ (matrixForm b Y (∑ c, Z c * Z c)).re := by
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    have h2 := matrixForm_mul_mul (hZ c) 1 Y
    rw [mul_one] at h2
    rw [h2, matrixForm_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun a' _ ha ↦ by
      rw [Matrix.one_apply_ne (Ne.symm ha), LinearMap.zero_apply, map_zero]) (by simp),
      Matrix.one_apply_eq]
    exact re_basisInner_self_nonneg _
  have h3 : ∑ c, Z c * Z c = Matrix.scalar n (∑ c, G c * G c) +
      ((2 * τ : ℝ) : ℂ) • chargeMatrix t G +
        ((τ * τ : ℝ) : ℂ) • scalarMatrix M (∑ c, t c * t c) := by
    have h4 : ∀ c, Z c * Z c = Matrix.scalar n (G c * G c) +
        ((2 * τ : ℝ) : ℂ) • (scalarMatrix M (t c) * Matrix.scalar n (G c)) +
          ((τ * τ : ℝ) : ℂ) • scalarMatrix M (t c * t c) := fun c ↦ by
      have h5 := (commute_scalarMatrix (t c) (G c)).eq
      simp only [Z]
      rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, ← h5,
        map_mul, map_mul]
      push_cast
      module
    simp only [h4, Finset.sum_add_distrib, chargeMatrix, Finset.smul_sum, map_sum]
  have h6 : matrixForm b Y (Matrix.scalar n (∑ c, G c * G c)) = (q : ℂ) * matrixForm b Y 1 := by
    rw [matrixForm_apply, matrixForm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun a' _ ha ↦ by
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne' _ ha, LinearMap.zero_apply, map_zero])
        (by simp), Finset.sum_eq_single a (fun a' _ ha ↦ by
      rw [Matrix.one_apply_ne (Ne.symm ha), LinearMap.zero_apply, map_zero]) (by simp),
      Matrix.one_apply_eq, Matrix.scalar_apply, Matrix.diagonal_apply_eq, hY, map_smul,
      one_apply_eq_self, smul_eq_mul]
  have h7 := re_matrixForm_scalarMatrix_nonneg (b := b) hK Y
  rw [map_sub, map_smul, map_one, map_sub, map_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h7
  rw [h3, map_add, map_add, h6, map_smul, map_smul, Complex.add_re, Complex.add_re, smul_eq_mul,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
  rw [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  have h8 : τ * L = q := by
    rw [hτ, div_mul_eq_mul_div, hL2, mul_div_cancel_left₀ _ hK0.ne']
  have h9 := mul_le_mul_of_nonneg_left (sub_nonneg.1 h7) (mul_pos hτ0 hτ0).le
  rw [← mul_assoc, hτ2] at h9
  refine nonneg_of_mul_nonneg_right (a := 2 * τ) ?_ (by positivity)
  rw [mul_add, ← mul_assoc, show 2 * τ * L = 2 * q by rw [mul_assoc, h8]]
  linarith



include hG hGQ hh hy in
/-- **The energy of a charge, with a trace.** Half of `two_mul_sqrt_mul_le_of_matrixForm`. -/
theorem sqrt_mul_le_of_matrixForm_add_trace [DecidableEq ι] {t : ι → Matrix n n ℂ}
    (ht : ∀ c, (t c).IsHermitian)
    (htr : ∀ c d, (t c * t d).trace = if c = d then 1 / 2 else 0) {K : ℝ} (hK0 : 0 < K)
    (hq : 0 < q) (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c).PosSemidef)
    (hS : ∀ Y : n → M, 0 ≤ (matrixForm b Y (Matrix.scalar n h - (2 : ℂ) • chargeMatrix t G)).re) :
    √(K * q) * q * (basisInner b y y).re ≤
      (q / 2 + Fintype.card n * (K * q)) * (basisInner b y (h y)).re +
        2 * √(K * q) * (basisInner b y (h ((∑ c, (t c).trace • G c) y))).re -
          2 * (K * q) * (basisInner b y ((∑ c, (t c).trace • G c) y)).re := by
  set L := √(K * q) with hL
  have hL2 : L * L = K * q := Real.mul_self_sqrt (mul_pos hK0 hq).le
  set S := chargeMatrix t G with hSdef
  set τ := ∑ c, (t c).trace • G c with hτ
  have hSτ : S.trace = τ := trace_chargeMatrix t G
  have hS2 : (S * S).trace y = ((q / 2 : ℝ) : ℂ) • y := by
    rw [hSdef, trace_chargeMatrix_mul_self htr, LinearMap.smul_apply, hy, smul_smul]
    congr 1
    push_cast
    ring
  have hSadj : ∀ a a', IsAdjoint b (S a a') (S a' a) := isAdjoint_chargeMatrix ht hG
  -- the test families are the columns of `S + L`
  set B := S + (L : ℂ) • (1 : Matrix n n (Module.End ℂ M)) with hB
  have hBadj : ∀ a a', IsAdjoint b (B a a') (B a' a) := isAdjoint_add_smul_one hSadj L
  have h1 : 0 ≤ (basisInner b y ((B * (Matrix.scalar n h - (2 : ℂ) • S) * B).trace y)).re := by
    rw [← sum_matrixForm_columns hBadj, Complex.re_sum]
    exact Finset.sum_nonneg fun s _ ↦ hS _
  -- the lower bound of `S` on the columns of `S`
  have h2 : 0 ≤ (basisInner b y ((S * B * S).trace y)).re := by
    rw [← sum_matrixForm_columns hSadj, Complex.re_sum]
    refine Finset.sum_nonneg fun s _ ↦ neg_sqrt_mul_le_matrixForm hG ht hK0 hq hK fun a ↦ ?_
    have h3 : Commute (∑ c, G c * G c) (S a s) := by
      rw [hSdef, chargeMatrix_apply]
      exact .sum_right _ _ _ fun c _ ↦ (hGQ c).symm.smul_right _
    rw [← mul_apply_eq_comp, h3.eq, mul_apply_eq_comp, hy, map_smul]
  have h4 : B * (Matrix.scalar n h - (2 : ℂ) • S) * B =
      Matrix.scalar n h * (S * S + ((2 * L : ℝ) : ℂ) • S + ((L * L : ℝ) : ℂ) • 1) -
        (2 : ℂ) • (S * B * S + (L : ℂ) • (S * S) + ((L * L : ℝ) : ℂ) • S) := by
    have h5 : B * Matrix.scalar n h = Matrix.scalar n h * B := by
      rw [hB, add_mul, mul_add, (commute_chargeMatrix (t := t) hh).eq, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
    have h6 : B * B = S * S + ((2 * L : ℝ) : ℂ) • S + ((L * L : ℝ) : ℂ) • 1 := by
      rw [hB, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
        mul_one, one_mul, mul_one]
      push_cast
      module
    have h7 : B * S * B = S * B * S + (L : ℂ) • (S * S) + ((L * L : ℝ) : ℂ) • S := by
      rw [hB]
      simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_add,
        smul_smul]
      push_cast
      abel
    rw [mul_sub, sub_mul, h5, mul_assoc, h6, mul_smul_comm, smul_mul_assoc, h7]
  have h8 : ((B * (Matrix.scalar n h - (2 : ℂ) • S) * B).trace) y =
      ((q / 2 + Fintype.card n * (L * L) : ℝ) : ℂ) • h y + ((2 * L : ℝ) : ℂ) • h (τ y) -
        (2 : ℂ) • ((S * B * S).trace y + ((L * (q / 2) : ℝ) : ℂ) • y +
          ((L * L : ℝ) : ℂ) • τ y) := by
    rw [h4]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, trace_scalar_mul, hSτ,
      Matrix.trace_one, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, hS2, map_add, map_smul]
    have h9 : ((Fintype.card n : Module.End ℂ M)) y = (Fintype.card n : ℂ) • y := by
      rw [← map_natCast (algebraMap ℂ (Module.End ℂ M)), Module.algebraMap_end_apply]
    rw [h9, map_smul]
    push_cast
    module
  rw [h8] at h1
  simp only [map_sub, map_add, map_smul, Complex.sub_re, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h1
  rw [← Complex.ofReal_ofNat, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hL2] at h1
  linarith

include hG hGQ hh hy in
/-- **The energy of a charge.** If `0 ≤ ⟨Y, (h - 2 S) Y⟩` for `S = Σ_c t_c ⊗ G_c` and for
`S = -Σ_c t_cᵀ ⊗ G_c`, then `2 √(K q) ‖y‖² ≤ (1 + 2 |n| K) ⟨y, h y⟩` on the states `y` with
`Σ_c G_c² y = q y`. -/
theorem two_mul_sqrt_mul_le_of_matrixForm [DecidableEq ι] {t : ι → Matrix n n ℂ}
    (ht : ∀ c, (t c).IsHermitian)
    (htr : ∀ c d, (t c * t d).trace = if c = d then 1 / 2 else 0) {K : ℝ} (hK0 : 0 < K)
    (hq : 0 < q) (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c).PosSemidef)
    (hS : ∀ Y : n → M, 0 ≤ (matrixForm b Y (Matrix.scalar n h - (2 : ℂ) • chargeMatrix t G)).re)
    (hS' : ∀ Y : n → M, 0 ≤ (matrixForm b Y (Matrix.scalar n h -
      (2 : ℂ) • chargeMatrix (fun c ↦ -(t c)ᵀ) G)).re) :
    2 * √(K * q) * (basisInner b y y).re ≤
      (1 + 2 * Fintype.card n * K) * (basisInner b y (h y)).re := by
  have h1 := sqrt_mul_le_of_matrixForm_add_trace hG hGQ hh hy ht htr hK0 hq hK hS
  have h2 := sqrt_mul_le_of_matrixForm_add_trace hG hGQ hh hy (t := fun c ↦ -(t c)ᵀ)
    (fun c ↦ (ht c).transpose.neg) (fun c d ↦ by
      rw [neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm,
        htr]) hK0 hq (by
      have h3 := hK.transpose
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_sum] at h3
      simpa only [neg_mul_neg, ← Matrix.transpose_mul] using h3) hS'
  simp only [Matrix.trace_neg, Matrix.trace_transpose, neg_smul, Finset.sum_neg_distrib,
    LinearMap.neg_apply, map_neg, Complex.neg_re] at h2
  refine le_of_mul_le_mul_left ?_ hq
  linarith

include hG hh hy in
/-- **The energy of a spin.** If `0 ≤ ⟨Y, (h - 2 S) Y⟩` for a symmetric `S = Σ_c t_c ⊗ G_c` with
`S² = Q/4 + S/2` and trace zero, then `(j + 1) ‖y‖² ≤ ⟨y, h y⟩` on the states `y` with
`Q y = j (j + 1) y`, `j > 0`. -/
theorem add_one_mul_le_of_matrixForm {t : ι → Matrix n n ℂ} (ht : ∀ c, (t c).IsHermitian)
    (htr : ∀ c, (t c).trace = 0) (hn : Fintype.card n = 2)
    (hsq : chargeMatrix t G * chargeMatrix t G =
      (1 / 4 : ℂ) • Matrix.scalar n (∑ c, G c * G c) + (1 / 2 : ℂ) • chargeMatrix t G)
    {j : ℝ} (hj : 0 < j) (hq : q = j * (j + 1))
    (hS : ∀ Y : n → M, 0 ≤ (matrixForm b Y (Matrix.scalar n h - (2 : ℂ) • chargeMatrix t G)).re) :
    (j + 1) * (basisInner b y y).re ≤ (basisInner b y (h y)).re := by
  set S := chargeMatrix t G with hSdef
  set Q := ∑ c, G c * G c with hQ
  have hSτ : S.trace = 0 := by
    rw [hSdef, trace_chargeMatrix]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [htr, zero_smul]
  have hSadj : ∀ a a', IsAdjoint b (S a a') (S a' a) := isAdjoint_chargeMatrix ht hG
  set B := S + ((j / 2 : ℝ) : ℂ) • (1 : Matrix n n (Module.End ℂ M)) with hB
  have hBadj : ∀ a a', IsAdjoint b (B a a') (B a' a) := isAdjoint_add_smul_one hSadj _
  have h1 : 0 ≤ (basisInner b y ((B * (Matrix.scalar n h - (2 : ℂ) • S) * B).trace y)).re := by
    rw [← sum_matrixForm_columns hBadj, Complex.re_sum]
    exact Finset.sum_nonneg fun s _ ↦ hS _
  have h5 : B * Matrix.scalar n h = Matrix.scalar n h * B := by
    rw [hB, add_mul, mul_add, (commute_chargeMatrix (t := t) hh).eq, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
  have hq1 : ∀ x : Module.End ℂ M, (x * (Q - (q : ℂ) • 1)) y = 0 := fun x ↦ by
    rw [mul_apply_eq_comp, LinearMap.sub_apply, hy, LinearMap.smul_apply, one_apply_eq_self,
      sub_self, map_zero]
  have hsc : ∀ (r : ℂ) (x : Module.End ℂ M),
      Matrix.scalar n (r • x) = r • Matrix.scalar n x := fun r x ↦ by
    rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_smul]
    rfl
  have h6 : S * B = (((j + 1) / 2 : ℝ) : ℂ) • B +
      (1 / 4 : ℂ) • Matrix.scalar n (Q - (q : ℂ) • 1) := by
    rw [hB, mul_add, hsq, mul_smul_comm, mul_one, map_sub, hsc, map_one, hq]
    push_cast
    module
  have h7 : (B * B).trace y = ((j * (2 * j + 1) / 2 : ℝ) : ℂ) • y := by
    have h8 : B * B = (1 / 4 : ℂ) • Matrix.scalar n Q + ((j + 1 / 2 : ℝ) : ℂ) • S +
        ((j / 2 * (j / 2) : ℝ) : ℂ) • 1 := by
      rw [hB, add_mul, mul_add, mul_add, hsq, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
        mul_one, one_mul, mul_one]
      push_cast
      module
    have h9 : (Matrix.scalar n Q).trace = (2 : ℂ) • Q := by
      rw [Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, hn,
        two_smul, two_smul]
    have h10 : (1 : Matrix n n (Module.End ℂ M)).trace = (2 : ℂ) • 1 := by
      rw [Matrix.trace_one, hn, two_smul]
      norm_num
    rw [h8, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, h9, h10, hSτ, smul_zero, add_zero, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hy, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, hq]
    push_cast
    module
  have h11 : (B * (Matrix.scalar n h - (2 : ℂ) • S) * B).trace y =
      ((j * (2 * j + 1) / 2 : ℝ) : ℂ) • h y -
        (((j + 1) * (j * (2 * j + 1) / 2) : ℝ) : ℂ) • y := by
    have h12 : B * (S * B) = (((j + 1) / 2 : ℝ) : ℂ) • (B * B) +
        (1 / 4 : ℂ) • (B * Matrix.scalar n (Q - (q : ℂ) • 1)) := by
      rw [h6, mul_add, mul_smul_comm, mul_smul_comm]
    rw [mul_sub, sub_mul, h5, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_assoc B S B, h12,
      Matrix.trace_sub, trace_scalar_mul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_mul_scalar,
      LinearMap.sub_apply, mul_apply_eq_comp, h7, map_smul, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hq1, h7]
    push_cast
    module
  rw [h11, map_sub, map_smul, map_smul, Complex.sub_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
  refine le_of_mul_le_mul_left (a := j * (2 * j + 1) / 2) ?_ (by positivity)
  linarith

end ManyBody
