/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.RectangularTraceNormContraction
import QICLean.Analysis.TraceNorm.RectangularTraceNormTruncation
import QICLean.Channel.Choi.TraceNormNet

/-!
# The Fourier algebra norm of a function on a finite group

For a function `F` on a finite group `Γ` let `M_F` be the matrix with entries
`M_F(g, x) = F(x g⁻¹)`. The Fourier algebra norm of `F` is `‖F‖_A = |Γ|⁻¹ ‖M_F‖₁`, with `‖·‖₁` the
trace norm. In terms of the irreducible representations `D^J` of `Γ` it is the sum
`Σ_J d_J ‖F̂(J)‖₁` over the Fourier coefficients, for an abelian group the sum of the moduli of the
coefficients of the characters; this formula is not needed and not proved here. The norm has the
three properties of the sum of the Fourier coefficients on an abelian group.

* It is submultiplicative, `‖F F'‖_A ≤ ‖F‖_A ‖F'‖_A`.
* It is invariant under left and right translations.
* It is additive on isotypic components: if orthogonal projections `Q_J` with sum `1` commute with
  `M_F`, then `‖M_F‖₁ = Σ_J ‖M_F Q_J‖₁`.

A matrix element of a unitary representation has norm at most `1`.

The algebra is that of P. Eymard, *L'algèbre de Fourier d'un groupe localement compact*, Bull.
Soc. Math. France 92 (1964) 181, for a finite group. The file mentions no gauge theory and belongs
in QICLean; it is stated here while its interface is unsettled, and moves there together with
`LGTLean/Reduction/ProductGroundGap.lean`.

## Main definitions

* `ManyBody.translationMatrix` — the matrix `M_F`.
* `ManyBody.fourierNorm` — the norm `|Γ|⁻¹ ‖M_F‖₁`.

## Main results

* `ManyBody.fourierNorm_mul_le` — the norm is submultiplicative.
* `ManyBody.fourierNorm_mul_left`, `ManyBody.fourierNorm_mul_right` — invariance under translations.
* `ManyBody.fourierNorm_le_of_eq_sum` — the bound for a sum `F(x g⁻¹) = Σ_k a(g, k) b(x, k)`.
* `ManyBody.fourierNorm_eq_sum` — additivity over projections that commute with the translations.
* `Matrix.rectangularTraceNorm_eq_sum_mul` — additivity of the trace norm over projections that
  commute with the matrix.
-/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace Matrix

open scoped MatrixOrder in
/-- **The trace norm is additive over commuting projections**: if the orthogonal projections `Q_i`
have sum `1` and commute with `M`, then `‖M‖₁ = Σ_i ‖M Q_i‖₁`, because the absolute value of
`M Q_i` is `|M| Q_i`. -/
theorem rectangularTraceNorm_eq_sum_mul {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {M : Matrix n n ℂ} {Q : ι → Matrix n n ℂ} (hQ : ∀ i, (Q i).IsHermitian)
    (hQQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ i, Q i = 1) (hc : ∀ i, Commute M (Q i)) :
    rectangularTraceNorm M = ∑ i, rectangularTraceNorm (M * Q i) := by
  have key : ∀ i, CFC.abs (M * Q i) = CFC.abs M * Q i := fun i ↦ by
    have hs : star (Q i) = Q i := hQ i
    have hc' : Commute (star M) (Q i) := by
      have h := (hc i).star_star
      rwa [hs] at h
    have habs : Commute (CFC.abs M) (Q i) := by
      rw [CFC.abs, CFC.sqrt]
      exact (hc'.mul_left (hc i)).cfcₙ_nnreal _
    have h0 : (0 : Matrix n n ℂ) ≤ CFC.abs M * Q i := by
      have h1 : CFC.abs M * Q i = Q i * CFC.abs M * star (Q i) := by
        rw [hs, ← habs.eq, mul_assoc, hQQ]
      rw [h1]
      exact star_right_conjugate_nonneg (CFC.abs_nonneg M) (Q i)
    rw [CFC.abs]
    refine CFC.sqrt_unique ?_ h0
    rw [star_mul, hs]
    calc CFC.abs M * Q i * (CFC.abs M * Q i) = CFC.abs M * CFC.abs M * Q i := by
          rw [mul_assoc, ← mul_assoc (Q i), ← habs.eq, mul_assoc (CFC.abs M) (Q i) (Q i), hQQ,
            mul_assoc]
      _ = star M * M * Q i := by rw [CFC.abs_mul_abs]
      _ = Q i * star M * (M * Q i) := by
          rw [← hc'.eq, mul_assoc (star M) (Q i), ← mul_assoc (Q i) M, ← (hc i).eq,
            mul_assoc M (Q i) (Q i), hQQ, mul_assoc]
  simp_rw [rectangularTraceNorm_eq_re_trace_abs, key]
  rw [← Complex.re_sum, ← trace_sum, ← mul_sum, hsum, mul_one]

end Matrix

namespace ManyBody

variable {Γ : Type*} [Group Γ]

/-- The matrix `M_F(g, x) = F(x g⁻¹)` of a function `F` on a group. -/
def translationMatrix (F : Γ → ℂ) : Matrix Γ Γ ℂ :=
  .of fun g x ↦ F (x * g⁻¹)

@[simp]
theorem translationMatrix_apply (F : Γ → ℂ) (g x : Γ) : translationMatrix F g x = F (x * g⁻¹) :=
  rfl

variable [Fintype Γ] [DecidableEq Γ]

/-- **The Fourier algebra norm** `|Γ|⁻¹ ‖M_F‖₁` of a function on a finite group. -/
def fourierNorm (F : Γ → ℂ) : ℝ :=
  (Fintype.card Γ : ℝ)⁻¹ * rectangularTraceNorm (translationMatrix F)

theorem fourierNorm_nonneg (F : Γ → ℂ) : 0 ≤ fourierNorm F :=
  mul_nonneg (by positivity) (rectangularTraceNorm_nonneg _)

theorem fourierNorm_smul (c : ℂ) (F : Γ → ℂ) : fourierNorm (c • F) = ‖c‖ * fourierNorm F := by
  rw [fourierNorm, show translationMatrix (c • F) = c • translationMatrix F from rfl,
    rectangularTraceNorm_smul, fourierNorm]
  ring

@[simp]
theorem fourierNorm_zero : fourierNorm (0 : Γ → ℂ) = 0 := by
  simpa using fourierNorm_smul 0 (0 : Γ → ℂ)

theorem fourierNorm_neg (F : Γ → ℂ) : fourierNorm (-F) = fourierNorm F := by
  simpa using fourierNorm_smul (-1) F

theorem fourierNorm_add_le (F F' : Γ → ℂ) :
    fourierNorm (F + F') ≤ fourierNorm F + fourierNorm F' := by
  rw [fourierNorm, fourierNorm, fourierNorm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rectangularTraceNorm_add_le _ _) (by positivity)

theorem fourierNorm_sub_le (F F' : Γ → ℂ) :
    fourierNorm (F - F') ≤ fourierNorm F + fourierNorm F' := by
  rw [sub_eq_add_neg, ← fourierNorm_neg F']
  exact fourierNorm_add_le _ _

theorem fourierNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → Γ → ℂ) :
    fourierNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, fourierNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (fourierNorm_add_le _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq Γ] in
theorem sum_translate_inv (f : Γ → ℝ) (g : Γ) : ∑ x, f (x * g⁻¹) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.mulRight g⁻¹) f

/-- The norm is at most the sum of the moduli of the values. -/
theorem fourierNorm_le_sum_norm (F : Γ → ℂ) : fourierNorm F ≤ ∑ x, ‖F x‖ := by
  have h := rectangularTraceNorm_le_sum_norm_apply (translationMatrix F)
  simp only [translationMatrix_apply, sum_translate_inv fun x ↦ ‖F x‖, sum_const, card_univ,
    nsmul_eq_mul] at h
  rw [fourierNorm, inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact h

/-- A value is at most the order of the group times the norm. -/
theorem norm_apply_le_fourierNorm (F : Γ → ℂ) (x : Γ) :
    ‖F x‖ ≤ Fintype.card Γ * fourierNorm F := by
  have h := norm_apply_le_rectangularTraceNorm (translationMatrix F) 1 x
  rw [fourierNorm, mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
  simpa using h

theorem fourierNorm_eq_zero {F : Γ → ℂ} (h : fourierNorm F = 0) : F = 0 :=
  funext fun x ↦ by
    have h1 := norm_apply_le_fourierNorm F x
    rw [h, mul_zero] at h1
    simpa using h1

theorem continuous_fourierNorm : Continuous (fourierNorm (Γ := Γ)) := by
  refine continuous_iff_continuousAt.mpr fun F ↦ ?_
  have h : ∀ F', dist (fourierNorm F') (fourierNorm F) ≤ ∑ x, ‖F' x - F x‖ := fun F' ↦ by
    rw [Real.dist_eq, abs_sub_le_iff]
    have h1 := fourierNorm_add_le (F' - F) F
    have h2 := fourierNorm_add_le (F - F') F'
    rw [sub_add_cancel] at h1 h2
    rw [← neg_sub, fourierNorm_neg] at h2
    have h3 := fourierNorm_le_sum_norm (F' - F)
    simp only [Pi.sub_apply] at h3
    constructor <;> linarith
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) h ?_)
  have h2 : Continuous fun F' : Γ → ℂ ↦ ∑ x, ‖F' x - F x‖ := by fun_prop
  simpa using h2.tendsto F

/-- The norm is invariant under left translations. -/
theorem fourierNorm_mul_left (F : Γ → ℂ) (h : Γ) :
    fourierNorm (fun x ↦ F (h * x)) = fourierNorm F := by
  rw [fourierNorm, fourierNorm, ← rectangularTraceNorm_reindex (Equiv.refl Γ)
    (Equiv.mulLeft h).symm (translationMatrix F)]
  congr 2
  ext g x
  simp [mul_assoc]

/-- The norm is invariant under right translations. -/
theorem fourierNorm_mul_right (F : Γ → ℂ) (h : Γ) :
    fourierNorm (fun x ↦ F (x * h)) = fourierNorm F := by
  rw [fourierNorm, fourierNorm, ← rectangularTraceNorm_reindex (Equiv.mulLeft h)
    (Equiv.refl Γ) (translationMatrix F)]
  congr 2
  ext g x
  simp [mul_assoc]

/-- **The norm is submultiplicative.** The matrix of `F F'` is, up to the factor `|Γ|`, the partial
trace of a reindexing of the Kronecker product of the matrices of `F` and `F'`. -/
theorem fourierNorm_mul_le (F F' : Γ → ℂ) :
    fourierNorm (F * F') ≤ fourierNorm F * fourierNorm F' := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p ↦ (p.1⁻¹ * p.2, p.1)
      invFun := fun p ↦ (p.2, p.2 * p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have h1 : partialTraceLeft (reindex e e (translationMatrix F ⊗ₖ translationMatrix F')) =
      (Fintype.card Γ : ℂ) • translationMatrix (F * F') := by
    ext g x
    rw [partialTraceLeft_apply]
    simp [e, mul_assoc]
  have h2 := rectangularTraceNorm_partialTraceLeft_le
    (reindex e e (translationMatrix F ⊗ₖ translationMatrix F'))
  rw [h1, rectangularTraceNorm_smul, rectangularTraceNorm_reindex, rectangularTraceNorm_kronecker,
    Complex.norm_natCast] at h2
  have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [fourierNorm, fourierNorm, fourierNorm]
  calc _ = (Fintype.card Γ : ℝ)⁻¹ * (Fintype.card Γ : ℝ)⁻¹ *
        (Fintype.card Γ * rectangularTraceNorm (translationMatrix (F * F'))) := by field_simp
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * (Fintype.card Γ : ℝ)⁻¹ * (rectangularTraceNorm
        (translationMatrix F) * rectangularTraceNorm (translationMatrix F')) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

open scoped Matrix.Norms.Frobenius in
/-- **The norm of a sum of products**: if `F(x g⁻¹) = Σ_k a(g, k) b(x, k)`, with
`Σ_k |a(g, k)|² ≤ α²` and `Σ_k |b(x, k)|² ≤ β²`, then the norm of `F` is at most `α β`. -/
theorem fourierNorm_le_of_eq_sum {k : Type*} [Fintype k] {F : Γ → ℂ} {a b : Γ → k → ℂ} {α β : ℝ}
    (hF : ∀ g x, F (x * g⁻¹) = ∑ i, a g i * b x i) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ g, ∑ i, ‖a g i‖ ^ 2 ≤ α ^ 2) (hb : ∀ x, ∑ i, ‖b x i‖ ^ 2 ≤ β ^ 2) :
    fourierNorm F ≤ α * β := by
  have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have h1 : translationMatrix F = Matrix.of a * (Matrix.of b)ᵀ := by
    ext g x
    simp [mul_apply, hF]
  have h2 : ∀ (c : Γ → k → ℂ) (γ : ℝ), 0 ≤ γ → (∀ g, ∑ i, ‖c g i‖ ^ 2 ≤ γ ^ 2) →
      ‖Matrix.of c‖ ≤ √(Fintype.card Γ) * γ := fun c γ hγ h ↦ by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hγ, ← Real.sqrt_mul hc.le]
    refine Real.sqrt_le_sqrt ?_
    have h3 := sum_le_sum fun g (_ : g ∈ univ) ↦ h g
    simp only [sum_const, card_univ, nsmul_eq_mul] at h3
    simpa using h3
  rw [fourierNorm, inv_mul_le_iff₀ hc, h1]
  refine (rectangularTraceNorm_mul_transpose_le _ _).trans ((mul_le_mul (h2 a α hα ha)
    (h2 b β hβ hb) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  calc _ = √(Fintype.card Γ) * √(Fintype.card Γ) * (α * β) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hc.le]

omit [DecidableEq Γ] in
/-- An operator on functions that commutes with right translations acts on the matrix of a function
by multiplication on the right. -/
theorem translationMatrix_mulVec {B : Matrix Γ Γ ℂ} (hr : ∀ x y b, B (x * b) (y * b) = B x y)
    (F : Γ → ℂ) : translationMatrix (B *ᵥ F) = translationMatrix F * Bᵀ := by
  ext g x
  rw [translationMatrix_apply, mulVec, dotProduct, mul_apply,
    ← Equiv.sum_comp (Equiv.mulRight g⁻¹)]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Equiv.coe_mulRight, hr, transpose_apply, translationMatrix_apply, mul_comm]

omit [DecidableEq Γ] in
/-- An operator that commutes with left translations commutes with the matrix of every
function. -/
theorem commute_translationMatrix {B : Matrix Γ Γ ℂ} (hl : ∀ x y a, B (a * x) (a * y) = B x y)
    (F : Γ → ℂ) : Commute (translationMatrix F) Bᵀ := by
  ext g x
  let e : Γ ≃ Γ :=
    { toFun := fun w ↦ x * w⁻¹ * g
      invFun := fun w ↦ g * w⁻¹ * x
      left_inv := fun w ↦ by group
      right_inv := fun w ↦ by group }
  rw [mul_apply, mul_apply, ← Equiv.sum_comp e]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [transpose_apply, translationMatrix_apply, e, Equiv.coe_fn_mk]
  have h1 := hl x (x * w⁻¹ * g) (w * x⁻¹)
  rw [show w * x⁻¹ * x = w by group, show w * x⁻¹ * (x * w⁻¹ * g) = g by group] at h1
  rw [h1, mul_inv_cancel_right, mul_comm]

/-- **The norm is additive over projections that commute with the translations**: if the orthogonal
projections `B_i` on the functions on `Γ` have sum `1` and commute with the left and the right
translations, then `‖F‖_A = Σ_i ‖B_i F‖_A`. -/
theorem fourierNorm_eq_sum {ι : Type*} [Fintype ι] {B : ι → Matrix Γ Γ ℂ}
    (hB : ∀ i, (B i).IsHermitian) (hBB : ∀ i, B i * B i = B i) (hsum : ∑ i, B i = 1)
    (hl : ∀ i x y a, B i (a * x) (a * y) = B i x y)
    (hr : ∀ i x y b, B i (x * b) (y * b) = B i x y) (F : Γ → ℂ) :
    fourierNorm F = ∑ i, fourierNorm (B i *ᵥ F) := by
  simp_rw [fourierNorm, translationMatrix_mulVec (hr _), ← mul_sum]
  congr 1
  refine rectangularTraceNorm_eq_sum_mul (fun i ↦ (hB i).transpose) (fun i ↦ ?_) ?_
    fun i ↦ commute_translationMatrix (hl i) F
  · rw [← transpose_mul, hBB]
  · rw [← transpose_sum, hsum, transpose_one]

/-- The constant function `1` has norm at most `1`. -/
theorem fourierNorm_one_le : fourierNorm (1 : Γ → ℂ) ≤ 1 := by
  have h := fourierNorm_le_of_eq_sum (k := Unit) (F := (1 : Γ → ℂ)) (a := 1) (b := 1)
    (α := 1) (β := 1) (by simp) zero_le_one zero_le_one (by simp) (by simp)
  simpa using h

end ManyBody

end
