/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Parity

/-!
# The Wilson integral in Villain gauge theory

Let `D` be the signed boundary matrix from faces to links. The link
angles have period one, so the angles in Garban and Sepúlveda,
arXiv:2107.04021v2, lines 406–434, are `2π` times ours. Each face
angle is a signed sum of the link angles. The matrix `A` specifies
the Fourier weights `exp (−π kᵀ A k)` on integer face fields.
For `A = (2πβ)⁻¹ I`, Poisson summation gives the Villain weight of
the source up to a constant independent of the angles.

Inserting a Wilson character with current `J` selects precisely
the face fields with boundary `−J`. We keep all integer fields and
allow an arbitrary finite boundary matrix. This includes periodic
lattices, where a conserved current need not be a boundary.
-/

open Matrix MeasureTheory UnitAddTorus ManyBody.IntegerGaussian
open scoped Real ComplexConjugate

noncomputable section

namespace LGT.Villain

variable {E F : Type*} [Fintype E] [Fintype F] (D : Matrix E F ℤ)
    {A : Matrix F F ℝ}

/-- The face holonomies in turns. The column of `D` gives the
orientation of each link in the face. See arXiv:2107.04021v2,
lines 406–419. -/
def curl : C(UnitAddTorus E, UnitAddTorus F) where
  toFun x p := ∑ e, D e p • x e
  continuous_toFun := by fun_prop

private theorem toCircle_sum {ι : Type*} (s : Finset ι) (x : ι → UnitAddCircle) :
    ((AddCircle.toCircle (∑ i ∈ s, x i)) : ℂ) = ∏ i ∈ s, ((AddCircle.toCircle (x i)) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddCircle.toCircle_add, Circle.coe_mul, ih]

/-- The character of the curvature is the link character of the boundary. -/
theorem mFourier_curl (k : F → ℤ) (x : UnitAddTorus E) :
    mFourier k (curl D x) = mFourier (D *ᵥ k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, curl, AddCircle.fourier_apply,
    Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, toCircle_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_comm (D e p), mul_zsmul]

/-- The unnormalized Wilson integral. The current is paired with
the link angles with a plus sign as in arXiv:2107.04021v2, lines 427–434. -/
def wilsonIntegral (A : Matrix F F ℝ) (J : E → ℤ) : ℂ :=
  ∫ x, (wrapped A (curl D x) : ℂ) * mFourier J x ∂torusMeasure E

theorem integrable_wilson (A : Matrix F F ℝ) (J : E → ℤ) :
    Integrable (fun x ↦ (wrapped A (curl D x) : ℂ) * mFourier J x) (torusMeasure E) :=
  (((wrapped_continuous _).comp (curl D).continuous).ofReal.mul
    (mFourier J).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The density of the gauge field has an absolutely convergent
expansion in the characters of the boundaries. -/
theorem wrapped_curl (hA : A.PosDef) (x : UnitAddTorus E) :
    (wrapped A (curl D x) : ℂ) = ∑' k, (wt A k : ℂ) * mFourier (D *ᵥ k) x := by
  rw [← wrapped_real hA, amplitude_apply (Complex.summable_ofReal.mpr (summable_wt hA))]
  simp_rw [mFourier_curl]

private theorem pairing_curl (hA : A.PosDef) (J : E → ℤ) :
    wilsonIntegral D A J =
      pairing (mFourier (-J)) ((amplitude (fun k ↦ (wt A k : ℂ))).comp (curl D)) := by
  rw [wilsonIntegral, pairing_apply]
  simp only [ContinuousMap.comp_apply, wrapped_real hA, mFourier_neg, starRingEnd_self_apply]

/-- Character expansion of the integral in arXiv:2107.04021v2,
lines 406–434. The condition on the boundary results from integration
over every link. A face field with nonzero boundary can contribute
only when the Wilson character supplies the opposite current. -/
theorem wilsonIntegral_eq_sum (hA : A.PosDef) (J : E → ℤ) :
    wilsonIntegral D A J =
      ↑(∑' k : {k : F → ℤ | D *ᵥ k = -J}, wt A k.val) := by
  classical
  let T := ContinuousMap.compCLM ℂ ℂ (curl D)
  have he (k : F → ℤ) : T (mFourier k) = mFourier (D *ᵥ k) :=
    ContinuousMap.ext (mFourier_curl D k)
  rw [pairing_curl D hA]
  change pairing (mFourier (-J)) (T (amplitude (fun k ↦ (wt A k : ℂ)))) = _
  have hs := summable_amplitude (Complex.summable_ofReal.mpr (summable_wt hA))
  have hT : Summable fun k ↦ T ((wt A k : ℂ) • mFourier k) := hs.map T T.continuous
  rw [amplitude, T.map_tsum hs, (pairing _).map_tsum hT,
    _root_.tsum_subtype {k | D *ᵥ k = -J} (wt A), Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, he, map_smul, smul_eq_mul, pairing_char]
  by_cases hk : D *ᵥ k = -J
  · rw [Set.indicator_of_mem hk, ite_eq_left hk.symm, mul_one]
  · rw [Set.indicator_of_notMem hk, ite_eq_right (Ne.symm hk), mul_zero, Complex.ofReal_zero]

/-- The real extension of the boundary on integer face fields. -/
def realBoundary : Matrix E F ℝ := D.map (Int.cast : ℤ → ℝ)

omit [Fintype E] in
theorem realBoundary_embed (k : F → ℤ) :
    realBoundary D *ᵥ embed k = embed (D *ᵥ k) := by
  ext e
  simp [mulVec, dotProduct, realBoundary, embed]

omit [Fintype F] in
theorem curl_reduce (x : E → ℝ) :
    curl D (reduce x) = reduce ((realBoundary D)ᵀ *ᵥ x) := by
  ext p
  change (∑ e, D e p • (x e : UnitAddCircle)) =
    ((∑ e, (D e p : ℝ) * x e : ℝ) : UnitAddCircle)
  simp_rw [← zsmul_eq_mul, ← AddCircle.coe_zsmul]
  exact (QuotientAddGroup.mk_sum _ _).symm

/-- The Villain density as a sum over integer windings,
arXiv:2107.04021v2, lines 406–419. With angles in turns and
`A⁻¹ = (2πβ) I` the exponent is `−β/2` times the sum of the
squared face angles in radians with their windings. The determinant
factor cancels in a normalized expectation. -/
theorem wrapped_curl_reduce [DecidableEq F] (hA : A.PosDef) (x : E → ℝ) :
    wrapped A (curl D (reduce x)) = (√A.det)⁻¹ *
      ∑' k, offset A⁻¹ (-((realBoundary D)ᵀ *ᵥ x)) k := by
  rw [curl_reduce, wrapped, amplitude_wrapped hA, Complex.ofReal_re]

end LGT.Villain
