/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.WilsonFields
import LGTLean.Net.ProductSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The expansion of the Wilson weight with some plaquettes omitted

Setting: lattice gauge theory on the torus `(ℤ/L)^d` with the Wilson weight
`∏_p exp(2 t Re tr U_p)`, where `t = β/(2N)`. Expanding the exponentials gives, as in
arXiv:1811.02817, equation `Yang_exp`, the partition function as

`Z = ∑_n ∏_q t^{n_q} / n_q! · W(n)`, `W(n) = ∫ ∏_q (tr U_q)^{n_q} dU`,

where `n` runs over the occupations of the oriented plaquettes `q`. For a set `C` of plaquettes
let `Z(C)` be the partition function with the factors of `C` omitted from the product; its
expansion contains the occupations with `n = 0` on `C`.

Both `SU(N)` and `U(N)` lead to such a series with the weights of `SU(N)`: for `U(N)` the
occupations with a nonzero charge on some link have to be left out. The structure `WilsonSeries`
describes both cases by a factor `a(n)`. It records `Z(C) > 0`, the expansion, and the estimate
`Z(C) ≥ e^{-2tN|C|} Z(∅)` for `t ≥ 0`, which holds since `|tr U_p| ≤ N`.

## Main definitions

* `LGT.DualWeights.taylor`, `LGT.DualWeights.boltzmann`, `LGT.DualWeights.WilsonSeries`,
  `LGT.DualWeights.partition`, `LGT.DualWeights.fullSeries`

## Main results

* `LGT.DualWeights.wilsonSeriesOfTraces`: a `WilsonSeries` from a family of continuous traces.
* `LGT.DualWeights.hasSum_weight`: the expansion of the `SU(N)` partition function.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ}

variable [NeZero L]

/-- The coefficient `∏_q t^{n_q} / n_q!` of the occupation `n`, with `t = β/(2N)`. -/
def taylor (t : ℝ) (n : Occupations d L) : ℝ :=
  ∏ q, t ^ n q / (n q).factorial

theorem taylor_nonneg {t : ℝ} (ht : 0 ≤ t) (n : Occupations d L) : 0 ≤ taylor t n :=
  prod_nonneg fun _ _ ↦ by positivity

/-- The coefficients `∏_q t^{n_q} / n_q!` are summable over all occupations. -/
theorem summable_taylor (t : ℝ) :
    Summable (taylor (d := d) (L := L) t) := by
  have h := summable_norm_prod_pi (E := Oriented d L) (f := fun _ (k : ℕ) ↦
    (t : ℂ) ^ k / k.factorial) fun _ ↦ NormedSpace.norm_expSeries_div_summable (t : ℂ)
  apply Complex.summable_ofReal.mp
  simpa only [taylor, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast] using h.of_norm

/-- The occupation `n` agrees with `m` on the plaquettes in `C`, in both orientations. -/
def Prescribed (C : Finset (Plaquette d L)) (m n : Occupations d L) : Prop :=
  ∀ q, q.1 ∈ C → n q = m q

instance (C : Finset (Plaquette d L)) (m n : Occupations d L) : Decidable (Prescribed C m n) :=
  inferInstanceAs (Decidable (∀ q, q.1 ∈ C → n q = m q))

private theorem taylor_mul (t : ℝ) (n : Occupations d L) (f : Oriented d L → ℂ) :
    (taylor t n : ℂ) * (∏ q, f q ^ n q) =
      ∏ q, ((t : ℂ) * f q) ^ n q / (n q).factorial := by
  simp only [taylor, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← prod_mul_distrib, mul_pow, div_mul_eq_mul_div]

/-- If `|T_q| ≤ N` for all `q`, then `|∏_q t^{n_q} / n_q! · T_q^{n_q}|` is at most
`∏_q (|t| N)^{n_q} / n_q!`. -/
theorem norm_taylor_mul_le (t : ℝ) (n : Occupations d L)
    (T : Oriented d L → ℂ) (hb : ∀ q, ‖T q‖ ≤ N) :
    ‖(taylor t n : ℂ) * (∏ q, T q ^ n q)‖ ≤ taylor (|t| * N) n := by
  rw [taylor_mul, norm_prod]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ ?_
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  gcongr
  exact hb _

/-- If `n` agrees with `m` on `C` and all plaquettes with the side `e` belong to `C`, then `e` has
the same number of forward strands in `n` and in `m`. -/
theorem forward_prescribed {m n : Occupations d L} {C : Finset (Plaquette d L)}
    (hn : Prescribed C m n) {e : Link d L} (he : ∀ p ∉ C, ∀ k, side p k ≠ e) :
    Fintype.card (Forward (facesOf n) e) = Fintype.card (Forward (facesOf m) e) := by
  rw [card_forward_eq_sum, card_forward_eq_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases h : q.1 ∈ C
  · rw [hn q h]
  · simp [he _ h]

theorem kernel_prescribed {m n : Occupations d L} {C : Finset (Plaquette d L)}
    (hn : Prescribed C m n) {R : Finset (Link d L)} (hR : ∀ p ∉ C, ∀ k, side p k ∉ R)
    (W : Fields N d L) : kernelProduct R n W = kernelProduct R m W := by
  refine prod_congr rfl fun e he ↦ ?_
  rw [forward_prescribed hn (fun p hp k h ↦ hR p hp k (h.symm ▸ he))]

/-- The Wilson weight `∏_{p ∉ C} exp(2 t Re T_p)` of a family `T` of traces, with the plaquettes
in `C` omitted. -/
def boltzmann (t : ℝ) (C : Finset (Plaquette d L)) (T : Oriented d L → ℂ) : ℝ :=
  ∏ p, if p ∈ C then 1 else Real.exp (t * (2 * (T (p, true)).re))

private theorem hasSum_pointwise (t : ℝ) (C : Finset (Plaquette d L))
    (T : Oriented d L → ℂ) (hc : ∀ p, T (p, false) = (starRingEnd ℂ) (T (p, true))) :
    HasSum (fun n ↦ if Prescribed C 0 n then (taylor t n : ℂ) * (∏ q, T q ^ n q) else 0)
      (boltzmann t C T : ℂ) := by
  let f (q : Oriented d L) (k : ℕ) : ℂ :=
    if q.1 ∈ C → k = 0 then ((t : ℂ) * T q) ^ k / k.factorial else 0
  have hs (q : Oriented d L) : HasSum (f q)
      (if q.1 ∈ C then 1 else Complex.exp (t * T q)) := by
    by_cases h : q.1 ∈ C
    · rw [ite_eq_left h]
      refine (hasSum_ite_eq 0 _).congr_fun fun k ↦ ?_
      by_cases hk : k = 0
      · subst k; simp [f, h]
      · simp [f, h, hk]
    · simp only [f, h, false_implies, ite_true, ite_false, Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hasSum_prod_pi (f := f) fun q ↦ (hs q).summable.norm
  simp only [(hs _).tsum_eq] at h
  have he : (∏ q : Oriented d L, if q.1 ∈ C then (1 : ℂ) else Complex.exp (t * T q)) =
      (boltzmann t C T : ℂ) := by
    rw [Fintype.prod_prod_type, boltzmann, Complex.ofReal_prod]
    refine prod_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ C
    · simp [hp]
    · simp only [Fintype.prod_bool, hp, ite_false, hc, ← Complex.exp_add, ← mul_add,
        Complex.add_conj, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [he] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [f, prod_ite_zero, mem_univ, forall_const, Prescribed, Pi.zero_apply, taylor_mul]

/-- A series of Wilson type: partition functions `Z(C) > 0` with the plaquettes in `C` omitted,
whose expansion in occupations has the weights `a(n) W(n)` with `W` the `SU(N)` weight. For
`SU(N)` the factor `a` is `1`; for `U(N)` it is `1` on the occupations without charge and `0` on
the others. -/
structure WilsonSeries (N d L : ℕ) [NeZero L] (t : ℝ) where
  /-- The factor `a(n)` of the occupation `n`. -/
  factor : Occupations d L → ℂ
  /-- The partition function with the plaquettes in `C` omitted. -/
  Z : Finset (Plaquette d L) → ℝ
  /-- All partition functions are positive. -/
  pos : ∀ C, 0 < Z C
  /-- Omitting a plaquette reduces the partition function by at most the factor `e^{-2tN}`, for
  `t ≥ 0`. -/
  delete : 0 ≤ t → ∀ C, Real.exp (-(2 * t * N)) ^ #C * Z ∅ ≤ Z C
  /-- `Z(C)` is the sum of `∏_q t^{n_q} / n_q! · a(n) W(n)` over the occupations `n` that vanish
  on `C`. -/
  expansion : ∀ C, HasSum (fun n ↦ if Prescribed C 0 n then
    (taylor t n : ℂ) * (factor n * weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)))
    else 0) (Z C : ℂ)

section Traces

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (T : X → Oriented d L → ℂ) (hc : ∀ q, Continuous fun x ↦ T x q)

include hc in
/-- The Wilson weight of a continuous family of traces on a compact probability space is
integrable. -/
theorem integrable_boltzmann (t : ℝ) (C : Finset (Plaquette d L)) :
    Integrable (fun x ↦ boltzmann t C (T x)) μ := by
  suffices Continuous (fun x ↦ boltzmann t C (T x)) from
    this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine continuous_finsetProd _ fun p _ ↦ ?_
  split
  · exact continuous_const
  · have := hc (p, true)
    fun_prop

/-- A `WilsonSeries` from traces `T_q(x)` on a compact probability space that are continuous and
bounded by `N`, with conjugate values for opposite orientations, and with the moments
`∫ ∏_q T_q^{n_q} = a(n) W(n)`. -/
def wilsonSeriesOfTraces (t : ℝ) (hc : ∀ q, Continuous fun x ↦ T x q)
    (hb : ∀ x q, ‖T x q‖ ≤ N)
    (hstar : ∀ x p, T x (p, false) = (starRingEnd ℂ) (T x (p, true)))
    (a : Occupations d L → ℂ)
    (hm : ∀ n, (∫ x, ∏ q, T x q ^ n q ∂μ) =
      a n * weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false))) : WilsonSeries N d L t where
  factor := a
  Z := fun C ↦ ∫ x, boltzmann t C (T x) ∂μ
  pos C := by
    have h (x : X) : 0 < boltzmann t C (T x) :=
      prod_pos fun p _ ↦ by split <;> positivity
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (h x).le)
      (integrable_boltzmann μ T hc t C)]
    have he : Function.support (fun x ↦ boltzmann t C (T x)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (h x).ne'
    simp [he]
  delete ht C := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_boltzmann μ T hc t _).const_mul _)
      (integrable_boltzmann μ T hc t _) fun x ↦ ?_
    have hprod : Real.exp (-(2 * t * N)) ^ #C =
        ∏ p : Plaquette d L, if p ∈ C then Real.exp (-(2 * t * N)) else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [hprod, boltzmann, boltzmann, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun p _ ↦ by split_ifs <;> positivity) fun p _ ↦ ?_
    simp only [notMem_empty, ite_false]
    split
    · rw [← Real.exp_add, Real.exp_le_one_iff]
      have h := (Complex.re_le_norm _).trans (hb x (p, true))
      nlinarith
    · exact le_of_eq (one_mul _)
  expansion C := by
    let F (n : Occupations d L) (x : X) :=
      if Prescribed C 0 n then (taylor t n : ℂ) * (∏ q, T x q ^ n q) else 0
    have hF (n) : Continuous (F n) := by
      unfold F
      split
      · exact continuous_const.mul (continuous_finsetProd _ fun q _ ↦ (hc _).pow _)
      · exact continuous_const
    rw [← integral_complex_ofReal]
    refine (hasSum_integral_of_dominated_convergence (F := F) (μ := μ)
      (fun n _ ↦ taylor (|t| * N) n) (fun n ↦ (hF n).aestronglyMeasurable)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ summable_taylor _) (integrable_const _)
      (Filter.Eventually.of_forall fun x ↦ hasSum_pointwise t C (T x) (hstar x))).congr_fun
        fun n ↦ ?_
    · unfold F
      split
      · exact norm_taylor_mul_le t n _ (hb x)
      · rw [norm_zero]
        exact taylor_nonneg (by positivity) _
    · unfold F
      split
      · rw [integral_const_mul, hm]
      · simp

end Traces

/-- The Wilson weight `∏_{p ∉ C} exp(2 t Re tr U_p)` of a configuration of `SU(N)` link variables.
-/
def density (t : ℝ) (C : Finset (Plaquette d L)) (U : Link d L → SU N) : ℝ :=
  ∏ p, if p ∈ C then 1 else Real.exp (t * (2 * (tr (plaquetteVariable U p)).re))

/-- The `SU(N)` Wilson partition function `∫ ∏_{p ∉ C} exp(2 t Re tr U_p) dU`, with the plaquettes
in `C` omitted, for the normalized Haar measure. -/
def partition (N : ℕ) (t : ℝ) (C : Finset (Plaquette d L)) : ℝ :=
  ∫ U, density t C U ∂linkMeasure N _

private def plaqTrace (U : Link d L → SU N) (q : Oriented d L) : ℂ :=
  if q.2 then tr (plaquetteVariable U q.1) else tr (plaquetteVariable U q.1)⁻¹

omit [NeZero L] in
private theorem plaqTrace_cont (q : Oriented d L) :
    Continuous fun U : Link d L → SU N ↦ plaqTrace U q := by
  unfold plaqTrace
  split <;> apply continuous_tr.comp <;> unfold plaquetteVariable <;> fun_prop

/-- The `WilsonSeries` of the gauge group `SU(N)`, with the factor `a(n) = 1`. -/
def fullSeries (N d L : ℕ) [NeZero L] (t : ℝ) : WilsonSeries N d L t :=
  wilsonSeriesOfTraces (linkMeasure N _) plaqTrace t plaqTrace_cont
    (fun _ _ ↦ by unfold plaqTrace; split <;> exact norm_tr_le _)
    (fun _ _ ↦ tr_inv _) (fun _ ↦ 1) (by
      intro n
      rw [one_mul, weight]
      simp only [Fintype.prod_prod_type, Fintype.prod_bool, plaqTrace,
        ite_true, Bool.false_eq_true, ite_false])

@[simp] theorem fullSeries_factor (t : ℝ) (n : Occupations d L) :
    (fullSeries N d L t).factor n = 1 := rfl

@[simp] theorem fullSeries_Z (t : ℝ) (C : Finset (Plaquette d L)) :
    (fullSeries N d L t).Z C = partition N t C := rfl

/-- The `SU(N)` partition functions are positive. -/
theorem partition_pos (N : ℕ) (t : ℝ) (C : Finset (Plaquette d L)) :
    0 < partition N t C := (fullSeries N d L t).pos C

/-- **The expansion of the Wilson partition function**: `Z = ∑_n ∏_q t^{n_q} / n_q! · W(n)` over
all occupations `n` of the oriented plaquettes. -/
theorem hasSum_weight (N d L : ℕ) [NeZero L] (t : ℝ) :
    HasSum (fun n : Occupations d L ↦ (taylor t n : ℂ) *
      weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)))
      (partition N t (∅ : Finset (Plaquette d L)) : ℂ) := by
  refine ((fullSeries N d L t).expansion ∅).congr_fun fun n ↦ ?_
  rw [ite_eq_left (show Prescribed ∅ 0 n from fun _ h ↦ (notMem_empty _ h).elim)]
  rw [fullSeries_factor, one_mul]

end LGT.DualWeights
