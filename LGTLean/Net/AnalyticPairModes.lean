/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairModes
import LGTLean.Net.AnalyticLevel

/-!
# Analytic labels for the branches of the pair algebra

The sample chosen in each orbit can be fixed once and for all.
Analytic entries give analytic energy branches even at degeneracies
of arbitrarily high multiplicity. This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [LinearOrder I]

/-- Extract the incidence coefficients from at most five entries. -/
def pairCoefficients (A : Matrix (ArrowPair I) (ArrowPair I) ℂ) : PairCoefficients :=
  pairCoefficientsOfEntries (ArrowPair.sample A)

/-- Along an analytic curve through the pair algebra, every label is analytic. -/
theorem analyticAt_pair_energy {F : ℝ → Matrix (ArrowPair I) (ArrowPair I) ℂ}
    {t : ℝ} (h : ∀ i j, AnalyticAt ℝ (fun x ↦ F x i j) t) (d : ℕ) (j : PairMode) :
    AnalyticAt ℝ (fun x ↦ PairMode.energy d (pairCoefficients (F x)) j) t := by
  have he (a b : ℕ) : AnalyticAt ℝ (fun x ↦ ArrowPair.sample (F x) a b) t := by
    unfold ArrowPair.sample
    split
    · exact (Complex.reCLM.analyticAt _).comp (h _ _)
    · exact analyticAt_const
  have h2 : AnalyticAt ℝ (fun _ ↦ (2 : ℝ)) t := analyticAt_const
  have hz := h2.mul (he 0 0)
  have hy := ((he 1 0).add (he 0 1)).sub hz
  have hx := (((he 2 0).add (he 0 2)).sub (h2.mul ((he 1 0).add (he 0 1)))).add hz
  have hv := (he 1 0).sub (he 0 1)
  have hu := ((he 2 0).sub (he 0 2)).sub (h2.mul hv)
  cases j
  · exact (hx.add ((analyticAt_const (v := 2 * (d - 1 : ℝ))).mul hy)).add
      ((analyticAt_const (v := (d : ℝ) * (d - 1) / 2)).mul hz)
  · exact hx.add ((analyticAt_const (v := (d : ℝ) - 2)).mul hy)
  · exact hx
  · exact hu.add (hv.mul (analyticAt_const (v := (d : ℝ))))
  · exact hu

end ManyBody

end
