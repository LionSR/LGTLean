/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Blocks
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The direct rotation between two projections

Let `p` and `p₀` be projections of a unital C*-algebra, for instance orthogonal projections of a
Hilbert space of any dimension, with `‖p - p₀‖ < 1`. The product of the two reflections
`w = (2 p₀ - 1) (2 p - 1)` is a unitary with `‖w - 1‖ = 2 ‖p - p₀‖ < 2`, so that its spectrum
avoids the negative real axis, and the direct rotation from `p` to `p₀` is the principal square
root `u = w^{1/2}`. This file proves:

* `u = exp S` for the generator `S = (i / 2) arg w`, which is antihermitian and
  block-off-diagonal with respect to `p₀` and to `p`;
* `‖S‖ = arcsin ‖p - p₀‖ < π / 2`;
* `u p u* = p₀`;
* `S` is the only antihermitian element that is block-off-diagonal with respect to `p₀`, has
  norm less than `π / 2` and satisfies `exp S p exp (-S) = p₀`; its existence forces
  `‖p - p₀‖ < 1`.

The proof replaces the simultaneous reduction of two projections to blocks of size one and two,
used in the source, by the injectivity of the exponential on antihermitian elements of norm less
than `π` (`argSelfAdjoint_expUnitary` in Mathlib). The reflections `r₀ = 2 p₀ - 1`,
`r = 2 p - 1` satisfy `r₀ w r₀ = r r₀ = w*`, hence `r₀ S r₀ = -S`, and `u r = r u*` gives
`u r u* = u² r = w r = r₀`. For the uniqueness, `r₀ S' r₀ = -S'` and `exp S' r exp (-S') = r₀`
give `w = r₀ r = exp (2 S')`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, section `sec:crot`: the direct rotation `U` (line 531), `lemma:d>1` (line
537), `cor:d>1` (line 574), `lemma:S` (line 597). There the space is finite-dimensional, and the
exact value `arcsin ‖p - p₀‖` of the norm of the generator is not stated.

## Main definitions

* `ManyBody.DirectRotation.generator` — `S = (i / 2) arg ((2 p₀ - 1) (2 p - 1))`.
* `ManyBody.DirectRotation.rotation` — `u = exp S`.

## Main results

* `ManyBody.DirectRotation.rotation_eq_cfc` — `u` is the principal square root of `w`.
* `ManyBody.DirectRotation.norm_generator` — `‖S‖ = arcsin ‖p - p₀‖`.
* `ManyBody.DirectRotation.isOffDiag_generator`,
  `ManyBody.DirectRotation.isOffDiag_generator_right` — `S` is block-off-diagonal.
* `ManyBody.DirectRotation.rotation_mul_mul_star` — `u p u* = p₀`.
* `ManyBody.DirectRotation.eq_generator` — uniqueness of `S`.
* `ManyBody.DirectRotation.norm_sub_eq_sin` — `‖p - p₀‖ = sin ‖S'‖` for every such `S'`.
-/

open NormedSpace
open Complex (I arg slitPlane norm_I conj_I I_mul_I I_ne_zero log_re log_im continuousOn_arg
  cpow_def_of_ne_zero)

namespace ManyBody.DirectRotation

variable {A : Type*} [CStarAlgebra A] {p p₀ S T : A}

/-! ### Exponentials of antihermitian elements -/

/-- The self-adjoint element `-i S` of an antihermitian `S`. -/
private def skewToSelfAdjoint (hS : star S = -S) : selfAdjoint A :=
  ⟨(-I) • S, by
    rw [selfAdjoint.mem_iff, star_smul, hS, smul_neg, ← neg_smul, star_neg, Complex.star_def,
      conj_I, neg_neg]⟩

private theorem expUnitary_skew (hS : star S = -S) :
    (selfAdjoint.expUnitary (skewToSelfAdjoint hS) : A) = exp S := by
  rw [selfAdjoint.expUnitary_coe]
  congr 1
  change I • ((-I) • S) = S
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

private theorem norm_skew (hS : star S = -S) : ‖skewToSelfAdjoint hS‖ = ‖S‖ := by
  change ‖(-I) • S‖ = ‖S‖
  rw [norm_smul, norm_neg, norm_I, one_mul]

/-- The exponential of an antihermitian element is unitary. -/
theorem exp_mem_unitary (hS : star S = -S) : exp S ∈ unitary A :=
  expUnitary_skew hS ▸ (selfAdjoint.expUnitary _).property

theorem star_exp (hS : star S = -S) : star (exp S) = exp (-S) := by
  rw [NormedSpace.star_exp, hS]

/-- `e^S e^{-S} = 1` in a Banach algebra. -/
theorem exp_mul_exp_neg (S : A) : exp S * exp (-S) = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute (Commute.refl S).neg_right, add_neg_cancel, exp_zero]

theorem exp_neg_mul_exp (S : A) : exp (-S) * exp S = 1 := by
  simpa using exp_mul_exp_neg (-S)

/-- `e^S e^S = e^{2 S}`. -/
theorem exp_mul_self (S : A) : exp S * exp S = exp ((2 : ℂ) • S) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute (Commute.refl S), two_smul]

/-- **The exponential is injective on antihermitian elements of norm less than `π`.** -/
theorem exp_injective_of_skew (hS : star S = -S) (hT : star T = -T) (hS' : ‖S‖ < Real.pi)
    (hT' : ‖T‖ < Real.pi) (h : exp S = exp T) : S = T := by
  have h1 : selfAdjoint.expUnitary (skewToSelfAdjoint hS) =
      selfAdjoint.expUnitary (skewToSelfAdjoint hT) :=
    Subtype.ext (by rw [expUnitary_skew, expUnitary_skew, h])
  have h2 := congrArg Unitary.argSelfAdjoint h1
  rw [argSelfAdjoint_expUnitary (by rwa [norm_skew]),
    argSelfAdjoint_expUnitary (by rwa [norm_skew])] at h2
  have h3 : (-I) • S = (-I) • T := congrArg Subtype.val h2
  exact smul_right_injective A (neg_ne_zero.mpr I_ne_zero) h3

/-- `‖e^S - 1‖² = 2 (1 - cos ‖S‖)` for antihermitian `S` with `‖S‖ ≤ π`. -/
theorem norm_exp_sub_one_sq (hS : star S = -S) (h : ‖S‖ ≤ Real.pi) :
    ‖exp S - 1‖ ^ 2 = 2 * (1 - Real.cos ‖S‖) := by
  have := selfAdjoint.norm_sq_expUnitary_sub_one (x := skewToSelfAdjoint hS) (by rwa [norm_skew])
  rwa [expUnitary_skew, norm_skew] at this

/-- Conjugation by an involution `r` commutes with the exponential. -/
theorem exp_conj_involution {r : A} (hr : r * r = 1) (S : A) :
    exp (r * S * r) = r * exp S * r := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact exp_units_conj (⟨r, r, hr, hr⟩ : Aˣ) S

/-! ### The product of the two reflections -/

theorem star_reflection (hp : IsStarProjection p) : star (2 * p - 1) = 2 * p - 1 := by
  rw [two_mul, star_sub, star_add, star_one, hp.isSelfAdjoint.star_eq]

theorem reflection_mul_self (hp : IsStarProjection p) : (2 * p - 1) * (2 * p - 1) = 1 := by
  have := (Unitary.mem_iff.mp hp.two_mul_sub_one_mem_unitary).1
  rwa [star_reflection hp] at this

/-- The product of the two reflections `(2 p₀ - 1) (2 p - 1)`. Source: arXiv:1105.0675, line
532. -/
def doubleReflection (p₀ p : A) : A :=
  (2 * p₀ - 1) * (2 * p - 1)

theorem doubleReflection_mem_unitary (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p) :
    doubleReflection p₀ p ∈ unitary A :=
  mul_mem hp₀.two_mul_sub_one_mem_unitary hp.two_mul_sub_one_mem_unitary

theorem star_doubleReflection (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p) :
    star (doubleReflection p₀ p) = (2 * p - 1) * (2 * p₀ - 1) := by
  rw [doubleReflection, star_mul, star_reflection hp, star_reflection hp₀]

/-- `‖w - 1‖ = 2 ‖p - p₀‖`. -/
theorem norm_doubleReflection_sub_one (hp₀ : IsStarProjection p₀) (p : A) :
    ‖doubleReflection p₀ p - 1‖ = 2 * ‖p - p₀‖ := by
  have h : doubleReflection p₀ p - 1 = (2 * p₀ - 1) * ((2 : ℂ) • (p - p₀)) := by
    have h1 : 2 * (p - p₀) = (2 * p - 1) - (2 * p₀ - 1) := by noncomm_ring
    rw [two_smul, ← two_mul, h1, mul_sub, reflection_mul_self hp₀, doubleReflection]
  rw [h, CStarRing.norm_mem_unitary_mul _ hp₀.two_mul_sub_one_mem_unitary, norm_smul,
    Complex.norm_ofNat]

/-! ### The generator and the rotation -/

/-- **The generator of the direct rotation** from `p` to `p₀`: half the principal logarithm of
the product of the two reflections. Source: arXiv:1105.0675, `lemma:S`, line 597. -/
noncomputable def generator (p₀ p : A) : A :=
  (I / 2) • cfc (fun z : ℂ ↦ (arg z : ℂ)) (doubleReflection p₀ p)

/-- **The direct rotation** from `p` to `p₀`. Source: arXiv:1105.0675, lines 526–535. -/
noncomputable def rotation (p₀ p : A) : A :=
  exp (generator p₀ p)

/-- `S` is antihermitian. -/
theorem star_generator (p₀ p : A) : star (generator p₀ p) = -generator p₀ p := by
  have h : star (I / 2) = -(I / 2) := by
    rw [Complex.star_def, map_div₀, conj_I, map_ofNat, neg_div]
  rw [generator, star_smul, h, neg_smul]
  congr 2
  exact IsSelfAdjoint.cfc_arg (doubleReflection p₀ p)

theorem rotation_mem_unitary (p₀ p : A) : rotation p₀ p ∈ unitary A :=
  exp_mem_unitary (star_generator p₀ p)

theorem star_rotation (p₀ p : A) : star (rotation p₀ p) = exp (-generator p₀ p) :=
  star_exp (star_generator p₀ p)

section Close

variable (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p) (h : ‖p - p₀‖ < 1)
include hp₀ hp h

omit hp in
private theorem norm_sub_one_lt : ‖doubleReflection p₀ p - 1‖ < 2 := by
  rw [norm_doubleReflection_sub_one hp₀]
  linarith

/-- `e^{2 S} = (2 p₀ - 1) (2 p - 1)`. -/
theorem exp_two_smul_generator : exp ((2 : ℂ) • generator p₀ p) = doubleReflection p₀ p := by
  have h1 := expUnitary_argSelfAdjoint
    (u := ⟨_, doubleReflection_mem_unitary hp₀ hp⟩) (norm_sub_one_lt hp₀ h)
  have h2 := congrArg Subtype.val h1
  rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe] at h2
  rw [generator, smul_smul, mul_div_cancel₀ I two_ne_zero]
  exact h2

/-- **The square of the direct rotation is the product of the two reflections.** -/
theorem rotation_mul_self : rotation p₀ p * rotation p₀ p = doubleReflection p₀ p := by
  rw [rotation, exp_mul_self, exp_two_smul_generator hp₀ hp h]

/-- **The norm of the generator**, `‖S‖ = arcsin ‖p - p₀‖`: the largest angle between the two
subspaces. The source has `‖S‖ < π / 2` (arXiv:1105.0675, `cor:d>1`, line 574). -/
theorem norm_generator : ‖generator p₀ p‖ = Real.arcsin ‖p - p₀‖ := by
  have h1 := Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint
    (u := ⟨_, doubleReflection_mem_unitary hp₀ hp⟩) (norm_sub_one_lt hp₀ h)
  have h2 := Unitary.norm_argSelfAdjoint_le_pi
    (⟨_, doubleReflection_mem_unitary hp₀ hp⟩ : unitary A)
  have h3 : ‖generator p₀ p‖ =
      ‖Unitary.argSelfAdjoint (⟨_, doubleReflection_mem_unitary hp₀ hp⟩ : unitary A)‖ / 2 := by
    change _ = ‖cfc (fun z : ℂ ↦ (arg z : ℂ)) (doubleReflection p₀ p)‖ / 2
    rw [generator, norm_smul, norm_div, norm_I, Complex.norm_ofNat]
    ring
  set a := ‖Unitary.argSelfAdjoint (⟨_, doubleReflection_mem_unitary hp₀ hp⟩ : unitary A)‖
  have h4 : a = 2 * ‖generator p₀ p‖ := by linarith
  change _ = ‖doubleReflection p₀ p - 1‖ ^ 2 at h1
  rw [norm_doubleReflection_sub_one hp₀, h4, Real.cos_two_mul, Real.cos_sq'] at h1
  have hn := norm_nonneg (generator p₀ p)
  have h5 : Real.sin ‖generator p₀ p‖ = ‖p - p₀‖ := by
    refine (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hn ?_) (norm_nonneg _)).mp ?_
    · linarith [Real.pi_pos]
    · linarith
  rw [← h5, Real.arcsin_sin] <;> linarith [Real.pi_pos]

theorem norm_generator_lt : ‖generator p₀ p‖ < Real.pi / 2 := by
  rw [norm_generator hp₀ hp h]
  exact Real.arcsin_lt_pi_div_two.mpr h

private theorem conj_generator {r : A} (hr : r ∈ unitary A) (hrr : r * r = 1)
    (hw : r * doubleReflection p₀ p * r = star (doubleReflection p₀ p)) :
    r * generator p₀ p * r = -generator p₀ p := by
  have hs : star r = r := by
    have := congrArg (star r * ·) hrr
    simpa only [← mul_assoc, (Unitary.mem_iff.mp hr).1, one_mul, mul_one] using this.symm
  have hS := star_generator p₀ p
  have hlt : ‖(2 : ℂ) • generator p₀ p‖ < Real.pi := by
    rw [norm_smul, Complex.norm_ofNat]
    linarith [norm_generator_lt hp₀ hp h]
  have h2S : star ((2 : ℂ) • generator p₀ p) = -((2 : ℂ) • generator p₀ p) := by
    rw [star_smul, hS, star_ofNat, smul_neg]
  have h1 : r * ((2 : ℂ) • generator p₀ p) * r = -((2 : ℂ) • generator p₀ p) := by
    refine exp_injective_of_skew ?_ (by rw [star_neg, h2S]) ?_ (by rwa [norm_neg]) ?_
    · rw [star_mul, star_mul, hs, h2S, neg_mul, mul_neg, mul_assoc]
    · rwa [CStarRing.norm_mul_mem_unitary _ hr, CStarRing.norm_mem_unitary_mul _ hr]
    · rw [exp_conj_involution hrr, exp_two_smul_generator hp₀ hp h, hw, ← star_exp h2S,
        exp_two_smul_generator hp₀ hp h]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg] at h1
  exact smul_right_injective A two_ne_zero h1

/-- **`S` is block-off-diagonal with respect to `p₀`.** Source: arXiv:1105.0675, `cor:d>1`, line
574. -/
theorem isOffDiag_generator : IsOffDiag p₀ (generator p₀ p) := by
  rw [isOffDiag_iff_reflection hp₀.isIdempotentElem]
  refine conj_generator hp₀ hp h hp₀.two_mul_sub_one_mem_unitary (reflection_mul_self hp₀) ?_
  rw [star_doubleReflection hp₀ hp, doubleReflection, ← mul_assoc, reflection_mul_self hp₀,
    one_mul]

/-- **`S` is block-off-diagonal with respect to `p`.** Source: arXiv:1105.0675, `cor:d>1`, line
574. -/
theorem isOffDiag_generator_right : IsOffDiag p (generator p₀ p) := by
  rw [isOffDiag_iff_reflection hp.isIdempotentElem]
  refine conj_generator hp₀ hp h hp.two_mul_sub_one_mem_unitary (reflection_mul_self hp) ?_
  rw [star_doubleReflection hp₀ hp, doubleReflection, mul_assoc, mul_assoc,
    reflection_mul_self hp, mul_one]

end Close

/-! ### Conjugation by the exponential of a block-off-diagonal element -/

/-- For `S` block-off-diagonal with respect to `q`, `e^S (2 q - 1) = (2 q - 1) e^{-S}`. -/
theorem exp_mul_reflection {q : A} (hq : IsStarProjection q) (hS : IsOffDiag q S) :
    exp S * (2 * q - 1) = (2 * q - 1) * exp (-S) := by
  have h := (isOffDiag_iff_reflection hq.isIdempotentElem).mp hS
  rw [← h, exp_conj_involution (reflection_mul_self hq), ← mul_assoc, ← mul_assoc,
    reflection_mul_self hq, one_mul]

private theorem eq_of_reflection_eq {a b : A} (h : 2 * a - 1 = 2 * b - 1) : a = b := by
  have h1 : (2 : ℂ) • a = (2 : ℂ) • b := by
    rw [two_smul, two_smul, ← two_mul, ← two_mul]
    exact sub_left_injective h
  exact smul_right_injective A two_ne_zero h1

private theorem conj_reflection (S p : A) :
    exp S * (2 * p - 1) * exp (-S) = 2 * (exp S * p * exp (-S)) - 1 := by
  have h : exp S * (2 * p - 1) * exp (-S) =
      2 * (exp S * p * exp (-S)) - exp S * exp (-S) := by noncomm_ring
  rw [h, exp_mul_exp_neg]

/-- **The direct rotation maps `p` to `p₀`**, `u p u* = p₀`. Source: arXiv:1105.0675,
`lemma:d>1`, line 537. -/
theorem exp_generator_conj (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : ‖p - p₀‖ < 1) : exp (generator p₀ p) * p * exp (-generator p₀ p) = p₀ := by
  apply eq_of_reflection_eq
  rw [← conj_reflection, mul_assoc, ← exp_mul_reflection hp (isOffDiag_generator_right hp₀ hp h),
    ← mul_assoc, exp_mul_self, exp_two_smul_generator hp₀ hp h, doubleReflection, mul_assoc,
    reflection_mul_self hp, mul_one]

theorem rotation_mul_mul_star (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : ‖p - p₀‖ < 1) : rotation p₀ p * p * star (rotation p₀ p) = p₀ := by
  rw [star_rotation]
  exact exp_generator_conj hp₀ hp h

/-- If `S` is block-off-diagonal with respect to `p₀` and `e^S p e^{-S} = p₀`, then
`(2 p₀ - 1) (2 p - 1) = e^{2 S}`. -/
theorem doubleReflection_eq_exp (hp₀ : IsStarProjection p₀) (hS : IsOffDiag p₀ S)
    (hc : exp S * p * exp (-S) = p₀) : doubleReflection p₀ p = exp ((2 : ℂ) • S) := by
  have h1 := conj_reflection S p
  rw [hc] at h1
  have h2 : 2 * p - 1 = exp (-S) * (2 * p₀ - 1) * exp S := by
    rw [← h1, mul_assoc, mul_assoc, mul_assoc, exp_neg_mul_exp, mul_one, ← mul_assoc,
      exp_neg_mul_exp, one_mul]
  have h3 := exp_mul_reflection hp₀ hS.neg
  rw [neg_neg] at h3
  rw [doubleReflection, h2, h3, mul_assoc, exp_mul_self, ← mul_assoc, reflection_mul_self hp₀,
    one_mul]

/-- **The distance of the projections in terms of the generator**, `‖p - p₀‖ = sin ‖S‖`, for
every antihermitian block-off-diagonal `S` with `‖S‖ ≤ π / 2` and `e^S p e^{-S} = p₀`. -/
theorem norm_sub_eq_sin (hp₀ : IsStarProjection p₀) (hS : star S = -S) (hO : IsOffDiag p₀ S)
    (hc : exp S * p * exp (-S) = p₀) (hn : ‖S‖ ≤ Real.pi / 2) : ‖p - p₀‖ = Real.sin ‖S‖ := by
  have h2 : ‖(2 : ℂ) • S‖ = 2 * ‖S‖ := by rw [norm_smul, Complex.norm_ofNat]
  have h1 := norm_exp_sub_one_sq (S := (2 : ℂ) • S)
    (by rw [star_smul, hS, star_ofNat, smul_neg]) (by rw [h2]; linarith)
  rw [← doubleReflection_eq_exp hp₀ hO hc, norm_doubleReflection_sub_one hp₀, h2,
    Real.cos_two_mul, Real.cos_sq'] at h1
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (norm_nonneg _) ?_)).mp ?_
  · linarith [Real.pi_pos]
  · linarith

/-- **Uniqueness of the generator**: an antihermitian `S` with `‖S‖ < π / 2` that is
block-off-diagonal with respect to `p₀` and satisfies `e^S p e^{-S} = p₀` is the generator of the
direct rotation; the hypothesis `‖p - p₀‖ < 1` is not needed, and follows by
`ManyBody.DirectRotation.norm_sub_eq_sin`. Source: arXiv:1105.0675, `lemma:S`, line 597. -/
theorem eq_generator (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p) (hS : star S = -S)
    (hO : IsOffDiag p₀ S) (hc : exp S * p * exp (-S) = p₀) (hn : ‖S‖ < Real.pi / 2) :
    S = generator p₀ p := by
  have h : ‖p - p₀‖ < 1 := by
    rw [norm_sub_eq_sin hp₀ hS hO hc hn.le, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [norm_nonneg S, Real.pi_pos]) le_rfl hn
  have hG := norm_generator_lt hp₀ hp h
  have h2 : ∀ T : A, ‖(2 : ℂ) • T‖ = 2 * ‖T‖ := fun T ↦ by rw [norm_smul, Complex.norm_ofNat]
  have h3 := exp_injective_of_skew (S := (2 : ℂ) • S) (T := (2 : ℂ) • generator p₀ p)
    (by rw [star_smul, hS, star_ofNat, smul_neg])
    (by rw [star_smul, star_generator, star_ofNat, smul_neg])
    (by rw [h2]; linarith) (by rw [h2]; linarith)
    (by rw [exp_two_smul_generator hp₀ hp h, doubleReflection_eq_exp hp₀ hO hc])
  exact smul_right_injective A two_ne_zero h3

/-- The existence and the uniqueness of the generator in one statement. Source: arXiv:1105.0675,
`lemma:S`, line 597, there in finite dimension. -/
theorem existsUnique_generator (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : ‖p - p₀‖ < 1) :
    ∃! S : A, star S = -S ∧ IsOffDiag p₀ S ∧ exp S * p * exp (-S) = p₀ ∧ ‖S‖ < Real.pi / 2 :=
  ⟨generator p₀ p, ⟨star_generator p₀ p, isOffDiag_generator hp₀ hp h, exp_generator_conj hp₀ hp h,
    norm_generator_lt hp₀ hp h⟩, fun _ hS ↦ eq_generator hp₀ hp hS.1 hS.2.1 hS.2.2.1 hS.2.2.2⟩

/-- **The direct rotation is the principal square root** of the product of the two reflections:
`u = w^{1/2}` in the continuous functional calculus of the unitary `w`. Source: arXiv:1105.0675,
lines 526–535. -/
theorem rotation_eq_cfc (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : ‖p - p₀‖ < 1) :
    rotation p₀ p = cfc (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) (doubleReflection p₀ p) := by
  have hu := doubleReflection_mem_unitary hp₀ hp
  have hs : spectrum ℂ (doubleReflection p₀ p) ⊆ slitPlane :=
    (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two hu).mpr (norm_sub_one_lt hp₀ h)
  have hn : IsStarNormal (doubleReflection p₀ p) := ⟨by
    rw [Commute, SemiconjBy, (Unitary.mem_iff.mp hu).1, (Unitary.mem_iff.mp hu).2]⟩
  have hc : ContinuousOn arg (spectrum ℂ (doubleReflection p₀ p)) := continuousOn_arg.mono hs
  rw [rotation, generator, ← cfc_const_mul (I / 2) _ _ (by fun_prop),
    ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp' _ _ _ (by fun_prop) (by fun_prop)]
  refine cfc_congr fun z hz ↦ ?_
  have hz1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hu hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
  have hl : Complex.log z = I * arg z :=
    Complex.ext (by simp [log_re, hz1]) (by simp [log_im])
  change exp (I / 2 * (arg z : ℂ)) = z ^ (1 / 2 : ℂ)
  rw [cpow_def_of_ne_zero hz0, hl, ← Complex.exp_eq_exp_ℂ]
  congr 1
  ring

end ManyBody.DirectRotation
