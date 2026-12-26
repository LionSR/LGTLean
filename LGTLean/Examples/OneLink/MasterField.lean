/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# The master field of a unitary one-matrix model

arXiv:1705.06542, Section "Master field of GWW model": "it is natural to conjecture that the `N × N`
matrix `M_0^{-1} M_1` can be thought of as a 'master field' of GWW model", with
`⟨Tr U^k⟩ = Tr (M_0^{-1} M_1)^k` for `N ≫ 1` (Eq. (master-wind)) "checked numerically". Here
`(M_k)_{ij}` is the integral of `conj(z^i) z^k z^j`, `i, j < N`, against the weight `μ` of the model
on the circle; for the weight `exp(x Re z)` these are the Bessel functions of the source, up to a
transposition. For every finite measure `μ` that is positive on open sets and every `N`:

* `⟨Tr f(U)⟩ = Tr M_0^{-1} M_f` for the average over the eigenvalues
  (`LGT.OneLink.traceAverage_eq`), Eq. (exact-tr) of the source for `f = z^k`;
* `|⟨Tr U^k⟩ - Tr X^k| ≤ k - 1`, `X = M_0^{-1} M_1`
  (`LGT.OneLink.norm_traceAverage_pow_sub_le`), and more generally the bound `length - 1` for every
  word in `U`, `U†` and the same word in `X` and its adjoint `M_0^{-1} M_{-1}` for the inner
  product of `L²(μ)` (`LGT.OneLink.norm_traceAverage_sub_le`, `LGT.OneLink.compress_adjoint`).

So the relation holds after division by `N` in the limit `N → ∞`, for the Gross–Witten–Wadia model
at every coupling (`LGT.OneLink.tendsto_gww_master_field`). The source states it in this limit;
exponentially small quantities are not reproduced, as numerical values show. Inverse powers of `X`
are not covered: for the constant weight `X` is singular (`LGT.OneLink.det_compress_haar`).

The average is that over the eigenvalues with the density `∏_{i<j} |z_i - z_j|²`; its equality with
the Haar integral over `U(N)`, Weyl's integration formula, is not formalized here.

## The proof

`M_0^{-1} M_f` is multiplication by `f` followed by the projection to the polynomials of degree less
than `N` in `L²(μ)`. For a letter `u = z^{±1}` the defect
`M_0^{-1} M_{f u} - (M_0^{-1} M_f)(M_0^{-1} M_u)` is a contraction which vanishes on all monomials
but one, so its products with contractions have a trace of modulus at most one
(`LGT.OneLink.norm_trace_le_one`). The argument is of a standard kind for orthogonal polynomials on
the circle.

The module mentions no gauge theory; it moves to QICLean when its interface is settled.
-/

open Finset Matrix MeasureTheory

open scoped Nat ComplexConjugate

namespace LGT.OneLink

variable {N : ℕ} (μ : Measure Circle)

/-- `(M_f)_{ij} = ∫ conj(z^i) f(z) z^j dμ`, `i, j < N`. -/
noncomputable def circleMat (N : ℕ) (f : Circle → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j ↦ ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * (f z * (z : ℂ) ^ (j : ℕ)) ∂μ

/-- The polynomial with the coefficients `v`, on the circle. -/
def circlePoly (v : Fin N → ℂ) (z : Circle) : ℂ := ∑ j, v j * (z : ℂ) ^ (j : ℕ)

/-- `M_1⁻¹ M_f`: multiplication by `f` compressed to the polynomials of degree less than `N`. -/
noncomputable def compress (N : ℕ) (f : Circle → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (circleMat μ N fun _ ↦ 1)⁻¹ * circleMat μ N f

@[fun_prop]
theorem continuous_circlePoly (v : Fin N → ℂ) : Continuous (circlePoly v) := by
  unfold circlePoly; fun_prop

section

variable [IsFiniteMeasure μ]

theorem integrable_circle {f : Circle → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_circle_real {f : Circle → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem circleMat_mulVec {f : Circle → ℂ} (hf : Continuous f) (v : Fin N → ℂ) (i : Fin N) :
    (circleMat μ N f *ᵥ v) i = ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * (f z * circlePoly v z) ∂μ := by
  simp only [mulVec, dotProduct, circleMat, of_apply]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_circle μ (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [circlePoly, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The orthogonality to the monomials gives the orthogonality to every polynomial. -/
theorem integral_conj_circlePoly {h : Circle → ℂ} (hh : Continuous h)
    (h0 : ∀ i : Fin N, ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * h z ∂μ = 0) (r : Fin N → ℂ) :
    ∫ z, conj (circlePoly r z) * h z ∂μ = 0 := by
  have e : ∀ z : Circle, conj (circlePoly r z) * h z =
      ∑ i, conj (r i) * (conj ((z : ℂ) ^ (i : ℕ)) * h z) := fun z ↦ by
    simp only [circlePoly, map_sum, map_mul, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ integrable_circle μ (by fun_prop)]
  exact sum_eq_zero fun i _ ↦ by rw [integral_const_mul, h0 i, mul_zero]

/-- **Bessel's inequality**: the norm of the projection to the polynomials. -/
theorem integral_norm_sq_le {h : Circle → ℂ} (hh : Continuous h) (w : Fin N → ℂ)
    (h0 : ∀ i : Fin N, ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * (h z - circlePoly w z) ∂μ = 0) :
    ∫ z, ‖circlePoly w z‖ ^ 2 ∂μ + ∫ z, ‖h z - circlePoly w z‖ ^ 2 ∂μ = ∫ z, ‖h z‖ ^ 2 ∂μ := by
  have h1 := integral_conj_circlePoly μ (h := fun z ↦ h z - circlePoly w z) (by fun_prop) h0 w
  have h2 : ∫ z, (conj (circlePoly w z) * (h z - circlePoly w z)).re ∂μ = 0 := by
    have := integral_re (𝕜 := ℂ) (integrable_circle μ
      (f := fun z ↦ conj (circlePoly w z) * (h z - circlePoly w z)) (by fun_prop))
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, h1, Complex.zero_re]
  have e : ∀ z, ‖h z‖ ^ 2 = ‖circlePoly w z‖ ^ 2 + ‖h z - circlePoly w z‖ ^ 2 +
      2 * (conj (circlePoly w z) * (h z - circlePoly w z)).re := fun z ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [e]
  rw [integral_add (integrable_circle_real μ (by fun_prop))
    (integrable_circle_real μ (by fun_prop)), integral_add (integrable_circle_real μ (by fun_prop))
    (integrable_circle_real μ (by fun_prop)), integral_const_mul, h2]
  ring

end

section Positive

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

private theorem infinite_circle : Infinite Circle := by
  have : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
    (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
  exact Circle.argEquiv.infinite_iff.2 this

theorem integral_norm_sq_pos {v : Fin N → ℂ} (hv : v ≠ 0) :
    0 < ∫ z, ‖circlePoly v z‖ ^ 2 ∂μ := by
  have hc : Continuous fun z ↦ ‖circlePoly v z‖ ^ 2 := by fun_prop
  have := infinite_circle
  obtain ⟨z, hz⟩ : ∃ z : Circle, circlePoly v z ≠ 0 := by
    by_contra hall
    push Not at hall
    -- a polynomial with infinitely many roots
    let P : Polynomial ℂ := ∑ j : Fin N, Polynomial.monomial (j : ℕ) (v j)
    have hP : P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot P ?_
      refine Set.Infinite.mono (s := Set.range fun z : Circle ↦ (z : ℂ)) ?_
        (Set.infinite_range_of_injective (α := Circle) Circle.coe_injective)
      rintro _ ⟨z, rfl⟩
      have := hall z
      simpa [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, circlePoly] using this
    refine hv (funext fun j ↦ ?_)
    have h1 := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff (j : ℕ)) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Polynomial.coeff_zero] at h1
    rw [sum_eq_single j (fun b _ hb ↦ ite_eq_right fun h ↦ hb (Fin.ext h)) (by simp)] at h1
    simpa using h1
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun _ ↦ by positivity) (x := z) (by positivity)

theorem circleMat_one_det_ne_zero : (circleMat μ N fun _ ↦ 1).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  have h1 : ∀ i : Fin N, ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * circlePoly v z ∂μ = 0 := fun i ↦ by
    have := congrFun h0 i
    rw [circleMat_mulVec μ continuous_const] at this
    simpa using this
  have h2 := integral_conj_circlePoly μ (by fun_prop) h1 v
  have h3 : ∫ z, conj (circlePoly v z) * circlePoly v z ∂μ =
      ((∫ z, ‖circlePoly v z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h3] at h2
  exact (integral_norm_sq_pos μ hv).ne' (by exact_mod_cast h2)

private theorem unit_mat : IsUnit (circleMat μ N fun _ ↦ 1).det :=
  isUnit_iff_ne_zero.2 (circleMat_one_det_ne_zero μ)

/-- The polynomial `M_1⁻¹ M_f v` is the projection of `f v`. -/
theorem compress_spec {f : Circle → ℂ} (hf : Continuous f) (v : Fin N → ℂ) (i : Fin N) :
    ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * (f z * circlePoly v z -
      circlePoly (compress μ N f *ᵥ v) z) ∂μ = 0 := by
  have h1 : circleMat μ N (fun _ ↦ 1) *ᵥ (compress μ N f *ᵥ v) = circleMat μ N f *ᵥ v := by
    rw [mulVec_mulVec, compress, mul_nonsing_inv_cancel_left _ _ (unit_mat μ)]
  have h2 := congrFun h1 i
  rw [circleMat_mulVec μ continuous_const, circleMat_mulVec μ hf] at h2
  simp only [mul_sub]
  rw [integral_sub (integrable_circle μ (by fun_prop)) (integrable_circle μ (by fun_prop)), ← h2]
  simp

/-- The characterization of the projection. -/
theorem eq_compress_mulVec {f : Circle → ℂ} (hf : Continuous f) (v w : Fin N → ℂ)
    (h : ∀ i : Fin N, ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * (f z * circlePoly v z - circlePoly w z) ∂μ
      = 0) : compress μ N f *ᵥ v = w := by
  have h1 : circleMat μ N f *ᵥ v = circleMat μ N (fun _ ↦ 1) *ᵥ w := by
    funext i
    have h2 := h i
    simp only [mul_sub] at h2
    rw [integral_sub (integrable_circle μ (by fun_prop)) (integrable_circle μ (by fun_prop)),
      sub_eq_zero] at h2
    rw [circleMat_mulVec μ hf, circleMat_mulVec μ continuous_const, h2]
    simp
  rw [compress, ← mulVec_mulVec, h1, mulVec_mulVec, nonsing_inv_mul _ (unit_mat μ), one_mulVec]

/-- Contractions for the norm of `L²(μ)` on polynomials. -/
def IsContr (T : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ v, ∫ z, ‖circlePoly (T *ᵥ v) z‖ ^ 2 ∂μ ≤ ∫ z, ‖circlePoly v z‖ ^ 2 ∂μ

omit [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
theorem IsContr.mul {S T : Matrix (Fin N) (Fin N) ℂ} (hS : IsContr μ S) (hT : IsContr μ T) :
    IsContr μ (S * T) := fun v ↦ by
  rw [← mulVec_mulVec]; exact (hS _).trans (hT v)

omit [μ.IsOpenPosMeasure] in
private theorem integral_mul_le {f h : Circle → ℂ} (hf : Continuous f) (hh : Continuous h)
    (hf1 : ∀ z, ‖f z‖ ≤ 1) : ∫ z, ‖f z * h z‖ ^ 2 ∂μ ≤ ∫ z, ‖h z‖ ^ 2 ∂μ := by
  refine integral_mono (integrable_circle_real μ (by fun_prop))
    (integrable_circle_real μ (by fun_prop)) fun z ↦ ?_
  simp only
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf1 z)) 2

theorem isContr_compress {f : Circle → ℂ} (hf : Continuous f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    IsContr μ (compress μ N f) := fun v ↦ by
  have h1 := integral_norm_sq_le μ (h := fun z ↦ f z * circlePoly v z) (by fun_prop) _
    (compress_spec μ hf v)
  have h2 := integral_mul_le μ hf (continuous_circlePoly v) hf1
  have h3 : 0 ≤ ∫ z, ‖f z * circlePoly v z - circlePoly (compress μ N f *ᵥ v) z‖ ^ 2 ∂μ :=
    integral_nonneg fun z ↦ by positivity
  linarith

/-- The defect of multiplicativity is a contraction. -/
theorem isContr_defect {f u : Circle → ℂ} (hf : Continuous f) (hu : Continuous u)
    (hf1 : ∀ z, ‖f z‖ ≤ 1) (hu1 : ∀ z, ‖u z‖ ≤ 1) :
    IsContr μ (compress μ N (fun z ↦ f z * u z) - compress μ N f * compress μ N u) := fun v ↦ by
  set p := compress μ N u *ᵥ v with hp
  set k : Circle → ℂ := fun z ↦ u z * circlePoly v z - circlePoly p z with hk
  have hkc : Continuous k := by fun_prop
  set w := (compress μ N (fun z ↦ f z * u z) - compress μ N f * compress μ N u) *ᵥ v with hw
  have hwe : ∀ z, circlePoly w z = circlePoly (compress μ N (fun z ↦ f z * u z) *ᵥ v) z -
      circlePoly (compress μ N f *ᵥ p) z := fun z ↦ by
    rw [hw, sub_mulVec, ← mulVec_mulVec]
    simp only [circlePoly, Pi.sub_apply, sub_mul, sum_sub_distrib, hp]
  have h0 : ∀ i : Fin N, ∫ z, conj ((z : ℂ) ^ (i : ℕ)) * (f z * k z - circlePoly w z) ∂μ = 0 := by
    intro i
    have a1 := compress_spec μ (f := fun z ↦ f z * u z) (by fun_prop) v i
    have a2 := compress_spec μ hf p i
    have e : ∀ z : Circle, conj ((z : ℂ) ^ (i : ℕ)) * (f z * k z - circlePoly w z) =
        conj ((z : ℂ) ^ (i : ℕ)) * (f z * u z * circlePoly v z -
          circlePoly (compress μ N (fun z ↦ f z * u z) *ᵥ v) z) -
        conj ((z : ℂ) ^ (i : ℕ)) * (f z * circlePoly p z -
          circlePoly (compress μ N f *ᵥ p) z) := fun z ↦ by rw [hwe]; simp only [hk]; ring
    simp only [e]
    rw [integral_sub (integrable_circle μ (by fun_prop)) (integrable_circle μ (by fun_prop)), a1,
      a2, sub_zero]
  have h1 := integral_norm_sq_le μ (h := fun z ↦ f z * k z) (by fun_prop) w h0
  have h2 := integral_mul_le μ hf hkc hf1
  have h3 := integral_norm_sq_le μ (h := fun z ↦ u z * circlePoly v z) (by fun_prop) p
    (compress_spec μ hu v)
  have h4 := integral_mul_le μ hu (continuous_circlePoly v) hu1
  have h5 : 0 ≤ ∫ z, ‖f z * k z - circlePoly w z‖ ^ 2 ∂μ := integral_nonneg fun z ↦ by positivity
  have h6 : 0 ≤ ∫ z, ‖circlePoly p z‖ ^ 2 ∂μ := integral_nonneg fun z ↦ by positivity
  linarith

/-- **A contraction with one nonzero column has a trace of modulus at most one.** -/
theorem norm_trace_le_one {T : Matrix (Fin N) (Fin N) ℂ} (hT : IsContr μ T) (j₀ : Fin N)
    (h0 : ∀ i j, j ≠ j₀ → T i j = 0) : ‖T.trace‖ ≤ 1 := by
  have h1 : T.trace = T j₀ j₀ :=
    sum_eq_single j₀ (fun j _ hj ↦ h0 j j hj) (by simp)
  rw [h1]
  let w : Fin N → ℂ := fun i ↦ T i j₀
  by_cases hw : w = 0
  · have : T j₀ j₀ = 0 := congrFun hw j₀
    rw [this, norm_zero]; exact zero_le_one
  have h2 : T *ᵥ w = T j₀ j₀ • w := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single j₀ (fun j _ hj ↦ by rw [h0 i j hj, zero_mul]) (by simp), mul_comm]
  have h3 := hT w
  have h4 : ∀ z, ‖circlePoly (T j₀ j₀ • w) z‖ ^ 2 = ‖T j₀ j₀‖ ^ 2 * ‖circlePoly w z‖ ^ 2 :=
    fun z ↦ by
      rw [← mul_pow, ← norm_mul]
      simp only [circlePoly, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  simp only [h2, h4] at h3
  rw [integral_const_mul] at h3
  have h5 := integral_norm_sq_pos μ hw
  have h6 : ‖T j₀ j₀‖ ^ 2 ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h6

/-! ### Words in the master field and its adjoint -/

/-- `z ^ e` on the circle. -/
noncomputable def czpow (e : ℤ) (z : Circle) : ℂ := ((z ^ e : Circle) : ℂ)

omit [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
@[fun_prop]
theorem continuous_czpow (e : ℤ) : Continuous (czpow e) := by
  exact continuous_subtype_val.comp (continuous_zpow e)

theorem norm_czpow (e : ℤ) (z : Circle) : ‖czpow e z‖ = 1 := Circle.norm_coe _

theorem czpow_add (e e' : ℤ) (z : Circle) : czpow (e + e') z = czpow e z * czpow e' z := by
  rw [czpow, czpow, czpow, _root_.zpow_add, Circle.coe_mul]

/-- The letters: `z` for `true` and `z⁻¹ = conj z` for `false`. -/
def letter (b : Bool) : ℤ := if b then 1 else -1

/-- The winding number of a word. -/
def winding (l : List Bool) : ℤ := (l.map letter).sum

omit [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
theorem circleMat_conjTranspose (f : Circle → ℂ) :
    (circleMat μ N f)ᴴ = circleMat μ N fun z ↦ conj (f z) := by
  ext i j
  simp only [conjTranspose_apply, circleMat, of_apply, Complex.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

/-- **The adjoint**: `M_0⁻¹ M_{z^{-e}}` is the adjoint of `M_0⁻¹ M_{z^e}` for the inner product with
the Gram matrix `M_0`, that of `L²(μ)` on polynomials. -/
theorem compress_adjoint (e : ℤ) :
    (compress μ N (czpow e))ᴴ * (circleMat μ N fun _ ↦ 1) =
      (circleMat μ N fun _ ↦ 1) * compress μ N (czpow (-e)) := by
  have h1 : (circleMat μ N fun _ ↦ 1)ᴴ = circleMat μ N fun _ ↦ 1 := by
    rw [circleMat_conjTranspose]; simp
  have h2 : (circleMat μ N (czpow e))ᴴ = circleMat μ N (czpow (-e)) := by
    rw [circleMat_conjTranspose]
    congr 1
    funext z
    rw [czpow, czpow, _root_.zpow_neg, Circle.coe_inv_eq_conj]
  rw [compress, compress, conjTranspose_mul, conjTranspose_nonsing_inv, h1, h2, Matrix.mul_assoc,
    nonsing_inv_mul _ (unit_mat μ), Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ (unit_mat μ)]

/-- A monomial times a letter, if the product is again of degree less than `N`. -/
private theorem compress_single {e : ℤ} {j k : Fin N} (hjk : (j : ℤ) + e = k) :
    compress μ N (czpow e) *ᵥ Pi.single j 1 = Pi.single k 1 := by
  have hp : ∀ (l : Fin N) (z : Circle), circlePoly (Pi.single l (1 : ℂ)) z = (z : ℂ) ^ (l : ℕ) :=
    fun l z ↦ by
      rw [circlePoly, sum_eq_single l (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zero_mul])
        (by simp), Pi.single_eq_same, one_mul]
  refine eq_compress_mulVec μ (continuous_czpow e) _ _ fun i ↦ ?_
  have e1 : ∀ z : Circle, czpow e z * (z : ℂ) ^ (j : ℕ) = (z : ℂ) ^ (k : ℕ) := fun z ↦ by
    rw [czpow, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, ← zpow_natCast z j,
      ← zpow_natCast z k, ← _root_.zpow_add, ← hjk, add_comm]
  simp [hp, e1]

/-- The defect of multiplicativity for a letter has one nonzero column. -/
private theorem defect_column (b : Bool) (f : Circle → ℂ) (hf : Continuous f) (hN : 0 < N) :
    ∃ j₀ : Fin N, ∀ i j, j ≠ j₀ → (compress μ N (fun z ↦ f z * czpow (letter b) z) -
      compress μ N f * compress μ N (czpow (letter b))) i j = 0 := by
  have key : ∀ j k : Fin N, (j : ℤ) + letter b = k → ∀ i,
      (compress μ N (fun z ↦ f z * czpow (letter b) z) -
        compress μ N f * compress μ N (czpow (letter b))) i j = 0 := by
    intro j k hjk i
    have h1 := compress_single μ hjk
    have hp : ∀ (l : Fin N) (z : Circle),
        circlePoly (Pi.single l (1 : ℂ)) z = (z : ℂ) ^ (l : ℕ) := fun l z ↦ by
      rw [circlePoly, sum_eq_single l (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zero_mul])
        (by simp), Pi.single_eq_same, one_mul]
    have e1 : ∀ z : Circle, czpow (letter b) z * (z : ℂ) ^ (j : ℕ) = (z : ℂ) ^ (k : ℕ) := fun z ↦ by
      rw [czpow, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, ← zpow_natCast z j,
        ← zpow_natCast z k, ← _root_.zpow_add, ← hjk, add_comm]
    have h2 : compress μ N (fun z ↦ f z * czpow (letter b) z) *ᵥ Pi.single j 1 =
        compress μ N f *ᵥ Pi.single k 1 := by
      refine eq_compress_mulVec μ (by fun_prop) _ _ fun i ↦ ?_
      have h3 := compress_spec μ hf (Pi.single k 1) i
      simp only [hp, mul_assoc, e1] at h3 ⊢
      exact h3
    have h4 : (compress μ N (fun z ↦ f z * czpow (letter b) z) -
        compress μ N f * compress μ N (czpow (letter b))) *ᵥ Pi.single j 1 = 0 := by
      rw [sub_mulVec, ← mulVec_mulVec, h1, h2, sub_self]
    have := congrFun h4 i
    rwa [mulVec_single_one] at this
  cases b with
  | true =>
    refine ⟨⟨N - 1, by omega⟩, fun i j hj ↦ ?_⟩
    have hj' : (j : ℕ) + 1 < N := by
      have := j.2
      have : (j : ℕ) ≠ N - 1 := fun h ↦ hj (Fin.ext h)
      omega
    exact key j ⟨j + 1, hj'⟩ (by simp [letter]) i
  | false =>
    refine ⟨⟨0, hN⟩, fun i j hj ↦ ?_⟩
    have hj' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    exact key j ⟨j - 1, by omega⟩ (by simp only [letter]; push_cast [Nat.cast_sub hj']; ring) i

/-- **Words in the master field.** For a word in `X = M_1⁻¹ M_z` and its adjoint `M_1⁻¹ M_{z⁻¹}`,
the trace differs from the trace of the compression of `z` to the winding number by at most the
length minus one. -/
theorem norm_trace_compress_sub_le (b : Bool) (l : List Bool) :
    ‖(compress μ N (czpow (winding (b :: l)))).trace -
      ((b :: l).map fun b ↦ compress μ N (czpow (letter b))).prod.trace‖ ≤ l.length := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  -- a prefix with winding number `e` compressed at once
  have key : ∀ (l : List Bool) (e : ℤ), ‖(compress μ N (czpow (e + winding l))).trace -
      (compress μ N (czpow e) * (l.map fun b ↦ compress μ N (czpow (letter b))).prod).trace‖ ≤
        l.length := by
    intro l
    induction l with
    | nil => intro e; simp [winding]
    | cons b l ih =>
      intro e
      have hR : IsContr μ (l.map fun b ↦ compress μ N (czpow (letter b))).prod := by
        clear ih
        induction l with
        | nil => intro v; simp
        | cons b l ih =>
          rw [List.map_cons, List.prod_cons]
          exact (isContr_compress μ (continuous_czpow _) fun z ↦ (norm_czpow _ z).le).mul μ ih
      set R := (l.map fun b ↦ compress μ N (czpow (letter b))).prod
      have h1 := ih (e + letter b)
      have e1 : czpow (e + letter b) = fun z ↦ czpow e z * czpow (letter b) z :=
        funext fun z ↦ czpow_add _ _ z
      set D := compress μ N (fun z ↦ czpow e z * czpow (letter b) z) -
        compress μ N (czpow e) * compress μ N (czpow (letter b)) with hD
      obtain ⟨j₀, hj₀⟩ := defect_column μ b (czpow e) (continuous_czpow e) hN
      have h2 : ‖(R * D).trace‖ ≤ 1 := by
        refine norm_trace_le_one μ (hR.mul μ (isContr_defect μ (continuous_czpow e)
          (continuous_czpow _) (fun z ↦ (norm_czpow _ z).le) fun z ↦ (norm_czpow _ z).le)) j₀
          fun i j hj ↦ ?_
        rw [Matrix.mul_apply]
        exact sum_eq_zero fun m _ ↦ by rw [hD, hj₀ m j hj, mul_zero]
      have e2 : (compress μ N (czpow (e + winding (b :: l)))).trace -
          (compress μ N (czpow e) * ((b :: l).map fun b ↦
            compress μ N (czpow (letter b))).prod).trace =
          ((compress μ N (czpow (e + letter b + winding l))).trace -
            (compress μ N (czpow (e + letter b)) * R).trace) + (R * D).trace := by
        rw [trace_mul_comm R D, hD, sub_mul, trace_sub, ← e1, List.map_cons, List.prod_cons,
          ← Matrix.mul_assoc]
        have : e + winding (b :: l) = e + letter b + winding l := by
          simp [winding, add_assoc]
        rw [this]; ring
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      push_cast [List.length_cons]
      linarith
  have h1 := key l (letter b)
  have e : letter b + winding l = winding (b :: l) := by simp [winding]
  rw [e] at h1
  rwa [List.map_cons, List.prod_cons]

/-! ### The average over the eigenvalues -/

omit [μ.IsOpenPosMeasure] in
/-- **Andréief's identity** on the circle. -/
theorem integral_det_mul_det {F G : Fin N → Circle → ℂ} (hF : ∀ i, Continuous (F i))
    (hG : ∀ i, Continuous (G i)) :
    ∫ z : Fin N → Circle, (of fun i l ↦ F i (z l)).det * (of fun j l ↦ G j (z l)).det
      ∂(Measure.pi fun _ ↦ μ) = N ! * (of fun i j ↦ ∫ z, F i z * G j z ∂μ).det := by
  set A : Matrix (Fin N) (Fin N) ℂ := of fun i j ↦ ∫ z, F i z * G j z ∂μ with hA
  have h1 : ∀ z : Fin N → Circle, (of fun i l ↦ F i (z l)).det * (of fun j l ↦ G j (z l)).det =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ l, F (σ l) (z l) * G (τ l) (z l) := fun z ↦ by
    rw [det_apply', det_apply', sum_mul_sum]
    refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ ?_
    simp only [of_apply, prod_mul_distrib]; ring
  have hint : ∀ σ τ : Equiv.Perm (Fin N), Integrable (fun z : Fin N → Circle ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ l, F (σ l) (z l) * G (τ l) (z l)) (Measure.pi fun _ ↦ μ) := fun σ τ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_finsetProd _ fun l _ ↦ ?_)
    exact ((hF _).comp (continuous_apply l)).mul ((hG _).comp (continuous_apply l))
  simp only [h1]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  have h2 : ∀ σ : Equiv.Perm (Fin N), ∫ z : Fin N → Circle, ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ l, F (σ l) (z l) * G (τ l) (z l) ∂(Measure.pi fun _ ↦ μ) = A.det := by
    intro σ
    rw [integral_finsetSum _ fun τ _ ↦ hint σ τ, ← det_transpose, det_apply',
      ← Equiv.sum_comp (Equiv.mulRight σ)]
    refine sum_congr rfl fun τ _ ↦ ?_
    have h4 := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin N ↦ μ)
      fun l z ↦ F (σ l) z * G ((τ * σ) l) z
    rw [integral_const_mul]
    simp only [Equiv.coe_mulRight]
    rw [h4]
    simp only [ Equiv.Perm.sign_mul, transpose_apply, Equiv.Perm.mul_apply]
    rw [← Equiv.prod_comp σ fun i ↦ A i (τ i)]
    have h3 : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [hA, of_apply]
    push_cast
    linear_combination (((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ l, ∫ z, F (σ l) z * G (τ (σ l)) z ∂μ) * h3
  simp only [h2, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The squared Vandermonde determinant, `∏_{i<j} |z_i - z_j|²`. -/
noncomputable def vdmSq (z : Fin N → Circle) : ℝ :=
  Complex.normSq (of fun (i l : Fin N) ↦ ((z l : ℂ)) ^ (i : ℕ)).det

/-- The average of `∑_l f(z_l)`, that is of `Tr f(U)`, over the eigenvalues `z_1, …, z_N` with the
density `∏_{i<j} |z_i - z_j|²` with respect to `μ ^ N`. -/
noncomputable def traceAverage (N : ℕ) (f : Circle → ℂ) : ℂ :=
  (∫ z : Fin N → Circle, (∑ l, f (z l)) * vdmSq z ∂(Measure.pi fun _ ↦ μ)) /
    ∫ z : Fin N → Circle, (vdmSq z : ℂ) ∂(Measure.pi fun _ ↦ μ)

omit [μ.IsOpenPosMeasure] in
private theorem integral_vdm (f : Circle → ℂ) (hf : Continuous f) (j₀ : Fin N) :
    ∫ z : Fin N → Circle, (of fun (i l : Fin N) ↦ conj ((z l : ℂ) ^ (i : ℕ))).det *
      (of fun (j l : Fin N) ↦ (if j = j₀ then f (z l) else 1) * (z l : ℂ) ^ (j : ℕ)).det
        ∂(Measure.pi fun _ ↦ μ) =
      N ! * ((circleMat μ N fun _ ↦ 1).updateCol j₀ fun i ↦ circleMat μ N f i j₀).det := by
  have h := integral_det_mul_det μ (F := fun (i : Fin N) (z : Circle) ↦ conj ((z : ℂ) ^ (i : ℕ)))
    (G := fun (j : Fin N) (z : Circle) ↦ (if j = j₀ then f z else 1) * (z : ℂ) ^ (j : ℕ))
    (fun i ↦ by fun_prop) fun j ↦ by split_ifs <;> fun_prop
  rw [h]
  congr 2
  ext i j
  by_cases hj : j = j₀
  · subst hj; simp [circleMat]
  · rw [updateCol_ne hj]; simp [circleMat, hj]

/-- **The exact average** `⟨Tr f(U)⟩ = Tr (M_1⁻¹ M_f)`: arXiv:1705.06542, Eq. (exact-tr), for
`f = z^k`. -/
theorem traceAverage_eq {f : Circle → ℂ} (hf : Continuous f) :
    traceAverage μ N f = (compress μ N f).trace := by
  have hD := circleMat_one_det_ne_zero (N := N) μ
  have hc : ∀ z : Fin N → Circle, (of fun (i l : Fin N) ↦ conj ((z l : ℂ) ^ (i : ℕ))).det =
      conj (of fun (i l : Fin N) ↦ (z l : ℂ) ^ (i : ℕ)).det := fun z ↦ by
    rw [RingHom.map_det]; rfl
  have hv : ∀ z : Fin N → Circle, (vdmSq z : ℂ) =
      (of fun (i l : Fin N) ↦ conj ((z l : ℂ) ^ (i : ℕ))).det *
        (of fun (j l : Fin N) ↦ (z l : ℂ) ^ (j : ℕ)).det := fun z ↦ by
    rw [hc, vdmSq, Complex.normSq_eq_conj_mul_self]
  have h1 : ∫ z : Fin N → Circle, (vdmSq z : ℂ) ∂(Measure.pi fun _ ↦ μ) =
      N ! * (circleMat μ N fun _ ↦ 1).det := by
    simp only [hv]
    rw [integral_det_mul_det μ (F := fun (i : Fin N) (z : Circle) ↦ conj ((z : ℂ) ^ (i : ℕ)))
      (G := fun (j : Fin N) (z : Circle) ↦ (z : ℂ) ^ (j : ℕ)) (fun i ↦ by fun_prop)
      fun j ↦ by fun_prop]
    simp [circleMat]
  -- the sum over the eigenvalues as a sum over the rows
  have h2 : ∀ z : Fin N → Circle, (∑ l, f (z l)) * (vdmSq z : ℂ) =
      ∑ j₀, (of fun (i l : Fin N) ↦ conj ((z l : ℂ) ^ (i : ℕ))).det *
        (of fun (j l : Fin N) ↦ (if j = j₀ then f (z l) else 1) * (z l : ℂ) ^ (j : ℕ)).det := by
    intro z
    rw [hv, ← mul_sum, mul_left_comm]
    congr 1
    simp only [det_apply']
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [of_apply, prod_mul_distrib, ← mul_sum, ← sum_mul]
    have h3 : ∑ j₀, ∏ l, (if σ l = j₀ then f (z l) else 1) = ∑ l, f (z l) := by
      rw [← Equiv.sum_comp σ]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [prod_eq_single l (fun b _ hb ↦ ite_eq_right fun h ↦ hb (σ.injective h)) (by simp)]
      simp
    rw [h3]; ring
  have h3 : ∫ z : Fin N → Circle, (∑ l, f (z l)) * vdmSq z ∂(Measure.pi fun _ ↦ μ) =
      N ! * ((circleMat μ N fun _ ↦ 1).det * (compress μ N f).trace) := by
    simp only [h2]
    rw [integral_finsetSum _ fun j₀ _ ↦ ?_]
    · simp only [integral_vdm μ f hf]
      rw [← mul_sum]
      congr 1
      rw [Matrix.trace, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have e := cramer_apply (circleMat μ N fun _ ↦ 1) (fun i ↦ circleMat μ N f i j) j
      rw [← e, diag_apply, compress, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hD, cramer_eq_adjugate_mulVec]
      rfl
    · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine Continuous.mul (Continuous.matrix_det ?_) (Continuous.matrix_det ?_)
      · exact continuous_matrix fun i l ↦ by simp only [of_apply]; fun_prop
      · refine continuous_matrix fun i l ↦ ?_
        simp only [of_apply]
        split_ifs <;> fun_prop
  have hN : (N ! : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [traceAverage, h1, h3]
  field_simp

/-- **The master field of a unitary one-matrix model**, for every positive weight `μ` on the circle
and every `N`: the average of the trace of a word in `U` and `U†` differs from the trace of the same
word in `X = M_1⁻¹ M_z` and its adjoint by at most the length of the word minus one. -/
theorem norm_traceAverage_sub_le (b : Bool) (l : List Bool) :
    ‖traceAverage μ N (czpow (winding (b :: l))) -
      ((b :: l).map fun b ↦ compress μ N (czpow (letter b))).prod.trace‖ ≤ l.length := by
  rw [traceAverage_eq μ (continuous_czpow _)]
  exact norm_trace_compress_sub_le μ b l

/-- **The relation of the source** (arXiv:1705.06542, Eq. (master-wind)) with an error bound:
`|⟨Tr U^k⟩ - Tr X^k| ≤ k - 1` for `k ≥ 1`. -/
theorem norm_traceAverage_pow_sub_le (k : ℕ) :
    ‖traceAverage μ N (czpow (k + 1)) - ((compress μ N (czpow 1)) ^ (k + 1)).trace‖ ≤ k := by
  have h := norm_traceAverage_sub_le (N := N) μ true (List.replicate k true)
  have h1 : winding (true :: List.replicate k true) = k + 1 := by
    simp [winding, letter, add_comm]
  rw [h1] at h
  simpa [letter, pow_succ'] using h

/-! ### The Gross–Witten–Wadia model -/

/-- The weight `exp(x Re z)` of the Gross–Witten–Wadia model on the circle. -/
noncomputable def gwwWeight (x : ℝ) : Measure Circle :=
  (Measure.haar : Measure Circle).withDensity fun z ↦ ENNReal.ofReal (Real.exp (x * (z : ℂ).re))

instance (x : ℝ) : IsFiniteMeasure (gwwWeight x) :=
  isFiniteMeasure_withDensity_ofReal (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)).2

instance (x : ℝ) : (gwwWeight x).IsOpenPosMeasure := by
  have h : (Measure.haar : Measure Circle) ≪ gwwWeight x :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by simp [Real.exp_pos])
  exact h.isOpenPosMeasure

/-- **The master field of the Gross–Witten–Wadia model in the planar limit**: for every sequence of
couplings, in particular `x = N g`, the normalized traces of a word in `U`, `U†` and of the same
word in `X`, `X†` have the same limit behaviour. -/
theorem tendsto_gww_master_field (x : ℕ → ℝ) (b : Bool) (l : List Bool) :
    Filter.Tendsto (fun N : ℕ ↦ (traceAverage (gwwWeight (x N)) N (czpow (winding (b :: l))) -
      ((b :: l).map fun b ↦ compress (gwwWeight (x N)) N (czpow (letter b))).prod.trace) / N)
        Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ ↦ (l.length : ℝ) / N) (fun N ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_traceAverage_sub_le _ b l) (Nat.cast_nonneg N)

private theorem integral_haar_pow {n : ℕ} (hn : 0 < n) :
    ∫ z : Circle, (z : ℂ) ^ n ∂Measure.haar = 0 := by
  have h1 := integral_mul_left_eq_self (μ := (Measure.haar : Measure Circle))
    (fun z : Circle ↦ (z : ℂ) ^ n) (Circle.exp (Real.pi / n))
  have h2 : ((Circle.exp (Real.pi / n) : Circle) : ℂ) ^ n = -1 := by
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast; field_simp
  simp only [Circle.coe_mul, mul_pow, h2] at h1
  rw [integral_const_mul] at h1
  linear_combination -(1 / 2 : ℂ) * h1

/-- **Inverse powers are not reproduced in general**: for the constant weight, the model at infinite
coupling, the matrix `X` is singular for every `N ≥ 1`. -/
theorem det_compress_haar (hN : 0 < N) :
    (compress (Measure.haar : Measure Circle) N (czpow 1)).det = 0 := by
  refine exists_mulVec_eq_zero_iff.1 ⟨Pi.single (⟨N - 1, by omega⟩ : Fin N) 1, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨N - 1, by omega⟩
    simp at this
  refine eq_compress_mulVec _ (continuous_czpow 1) _ _ fun i ↦ ?_
  have hp : ∀ z : Circle, circlePoly (Pi.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℂ)) z =
      (z : ℂ) ^ (N - 1) := fun z ↦ by
    rw [circlePoly, sum_eq_single ⟨N - 1, by omega⟩ (fun b _ hb ↦ by
      rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp), Pi.single_eq_same, one_mul]
  have e : ∀ z : Circle, conj ((z : ℂ) ^ (i : ℕ)) * (czpow 1 z *
      circlePoly (Pi.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℂ)) z - circlePoly (0 : Fin N → ℂ) z) =
        (z : ℂ) ^ (N - i) := fun z ↦ by
    have h1 : conj ((z : ℂ) ^ (i : ℕ)) * (z : ℂ) ^ (i : ℕ) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; simp
    have h2 : (z : ℂ) * (z : ℂ) ^ (N - 1) = (z : ℂ) ^ (i : ℕ) * (z : ℂ) ^ (N - i) := by
      rw [← pow_succ', ← pow_add]; congr 1; have := i.2; omega
    rw [hp]
    simp only [circlePoly, czpow, zpow_one, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero]
    rw [h2, ← mul_assoc, h1, one_mul]
  simp only [e]
  exact integral_haar_pow (by have := i.2; omega)

end Positive

end LGT.OneLink
