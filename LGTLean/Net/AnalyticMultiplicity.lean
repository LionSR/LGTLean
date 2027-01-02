/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticLevelMeasure
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The multiplicity of a root in an analytic family of polynomials

Let `P q` be a family of nonzero complex polynomials, with a parameter `q` in a real vector space
`X` of finite dimension, such that `(u, z) ↦ P (q + u k) (z)` is real analytic on `ℝ²` for all
`q, k ∈ X`. Fix a real number `z` such that the multiplicity of `z` as a root of `P k` is measurable
in `k`. Then the multiplicity of `z` as a root of `P k` is equal to its minimum over all parameters,
for almost every `k` (`LGT.ae_rootMultiplicity_eq_sInf`). The minimum is often zero, and then `z` is
not a root of `P k` for almost every `k`.

Let the minimum `m` be attained at `q`. The `m`-th derivative of `P q` in the variable does not
vanish at `z`, but that of `P k` does if the multiplicity at `k` is greater than `m`. An analytic
function that is not zero on a line vanishes only on a set of measure zero on this line.
-/

open Filter MeasureTheory Polynomial Set Topology

noncomputable section

namespace LGT

private theorem analyticAt_eval_derivative {P : ℝ → Polynomial ℂ}
    (h : ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (P u.1).eval (u.2 : ℂ)) p)
    (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (derivative (P u.1)).eval (u.2 : ℂ)) p := by
  let f := fun u : ℝ × ℝ ↦ (P u.1).eval (u.2 : ℂ)
  let L := ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)
  have he : (fun u : ℝ × ℝ ↦ (derivative (P u.1)).eval (u.2 : ℂ)) = L ∘ fderiv ℝ f := by
    funext u
    have hu := (h u).differentiableAt.hasFDerivAt.comp_hasDerivAt u.2
      ((hasDerivAt_const _ u.1).prodMk (hasDerivAt_id' u.2))
    exact (((P u.1).hasDerivAt (u.2 : ℂ)).comp_ofReal).unique hu
  rw [he]
  exact (L.analyticAt _).comp (h p).fderiv

private theorem analyticAt_eval_iterate_derivative {P : ℝ → Polynomial ℂ}
    (h : ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (P u.1).eval (u.2 : ℂ)) p)
    (n : ℕ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (derivative^[n] (P u.1)).eval (u.2 : ℂ)) p := by
  induction n generalizing p with
  | zero => exact h p
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact analyticAt_eval_derivative (P := fun t ↦ derivative^[n] (P t)) ih p

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {P : X → Polynomial ℂ}

/-- Let the polynomials `P q ≠ 0` be real analytic in the parameter along every line, jointly with
the variable, and let `z` be a real number whose multiplicity as a root of `P k` is measurable in
`k`. Then this multiplicity is equal to its minimum over all parameters for almost every `k`. -/
theorem ae_rootMultiplicity_eq_sInf
    (ha : ∀ q k : X, ∀ p : ℝ × ℝ,
      AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (P (q + u.1 • k)).eval (u.2 : ℂ)) p)
    (hne : ∀ q, P q ≠ 0) (z : ℝ)
    (hm : Measurable (fun k ↦ rootMultiplicity (z : ℂ) (P k))) :
    ∀ᵐ k ∂μ, rootMultiplicity (z : ℂ) (P k) =
      sInf (range (fun q ↦ rootMultiplicity (z : ℂ) (P q))) := by
  let m := fun q ↦ rootMultiplicity (z : ℂ) (P q)
  let r := sInf (range m)
  obtain ⟨q, hq⟩ := Nat.sInf_mem (range_nonempty m)
  have he : ¬ r < m q := (show m q = r from hq).not_gt
  rw [show m q = rootMultiplicity (z : ℂ) (P q) from rfl,
    lt_rootMultiplicity_iff_isRoot_iterate_derivative (hne q)] at he
  push Not at he
  obtain ⟨n, hn, hroot⟩ := he
  have ht : μ {k | r < m k} = 0 := by
    refine measure_zero_of_lines q (measurableSet_lt measurable_const hm) fun k ↦ ?_
    have h := analyticAt_eval_iterate_derivative (P := fun t ↦ P (q + t • k)) (ha q k) n
    have hh := volume_fst_image_analytic_zero h (measure_singleton z) (by
      rintro _ rfl
      exact ⟨0, by simpa [IsRoot] using hroot⟩)
    refine measure_mono_null (fun t ht ↦ ?_) hh
    exact ⟨(t, z), ⟨rfl, isRoot_iterate_derivative_of_lt_rootMultiplicity
      (hn.trans_lt (show r < m (q + t • k) from ht))⟩, rfl⟩
  rw [ae_iff]
  refine measure_mono_null (fun k hk ↦ ?_) ht
  exact lt_of_le_of_ne (Nat.sInf_le (mem_range_self k)) (Ne.symm hk)

end LGT
