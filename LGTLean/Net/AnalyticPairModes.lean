/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairModes
import LGTLean.Net.AnalyticLevel

/-!
# Analyticity of the eigenvalues of permutation-invariant matrices on directed edges

Let `A` be a matrix on the directed edges of the complete graph on a finite set
(`ManyBody.ArrowPair I`) whose entry at `(p, q)` is a real number that only depends on the numbers
of equal ends of the same and of opposite kind. Such a matrix has five parameters, and its
eigenvalues are five linear functions of them, which belong to fixed representations of the
permutation group (`ManyBody.PairMode`, `ManyBody.PairMode.energy`). The parameters are linear
functions of at most five entries of `A`, at places that do not depend on `A`
(`ManyBody.pairCoefficients`).

If the entries of `A = F x` are real analytic functions of `x`, each of the five eigenvalues is
therefore analytic (`ManyBody.analyticAt_pair_energy`), also where several of them coincide.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [LinearOrder I]

/-- The five parameters of a matrix on the directed edges, computed from the real parts of one entry
for each pair of numbers of equal ends. -/
def pairCoefficients (A : Matrix (ArrowPair I) (ArrowPair I) ℂ) : PairCoefficients :=
  pairCoefficientsOfEntries (ArrowPair.sample A)

/-- If the entries of `F x` are real analytic at `t`, then so is, for each of the five types `j` and
every `d`, the eigenvalue formula `PairMode.energy d (pairCoefficients (F x)) j`. -/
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
