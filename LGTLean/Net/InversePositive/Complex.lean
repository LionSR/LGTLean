/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Product
import Mathlib.Analysis.Complex.Basic

/-!
# Real eigenvalues of a real matrix acting on complex vectors

Let `A` be a real matrix and `r` a real number. A complex vector `v` satisfies `A v = r v` if and
only if its real and imaginary parts do. Therefore statements about the smallest positive
eigenvalue `l` of `A` on real vectors and the one-dimensionality of its eigenspace
(`IsBottom A l x`) carry over to complex vectors.

## Main results

* `ManyBody.InversePositive.split_eigen`: real and imaginary parts of an eigenvector.
* `ManyBody.InversePositive.IsBottom.least_complex`,
  `ManyBody.InversePositive.IsBottom.simple_complex`: the smallest positive eigenvalue on complex
  vectors.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x y : ι → ℝ}
variable {r l : ℝ} {v : ι → ℂ}

omit [Fintype ι] in
/-- A nonzero real vector is nonzero as a complex vector. -/
theorem complex_ne_zero (h : x ≠ 0) : (fun i ↦ (x i : ℂ)) ≠ 0 := by
  intro he
  apply h
  funext i
  simpa using congrFun he i

/-- A real eigenvector is an eigenvector over the complex numbers. -/
theorem complex_eigen (he : A *ᵥ x = r • x) :
    A.map Complex.ofRealHom *ᵥ (fun i ↦ (x i : ℂ)) = (r : ℂ) • (fun i ↦ (x i : ℂ)) := by
  funext i
  simpa [mulVec, dotProduct, Complex.ofReal_sum] using
    congrArg (fun t : ℝ ↦ (t : ℂ)) (congrFun he i)

/-- The real and the imaginary part of a complex eigenvector at a real eigenvalue satisfy the
eigenvalue equation. -/
theorem split_eigen (he : A.map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) :
    A *ᵥ (fun i ↦ (v i).re) = r • (fun i ↦ (v i).re) ∧
    A *ᵥ (fun i ↦ (v i).im) = r • (fun i ↦ (v i).im) := by
  constructor <;> funext i
  · simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun he i)
  · simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun he i)

/-- If `l ≤ r` whenever `r` is an eigenvalue of `A` on real vectors, the same holds for complex
vectors. -/
theorem least_complex (h : ∀ w : ι → ℝ, w ≠ 0 → A *ᵥ w = r • w → l ≤ r)
    (hv : v ≠ 0)
    (he : A.map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) : l ≤ r := by
  obtain ⟨ha, hb⟩ := split_eigen he
  by_cases h₁ : (fun i ↦ (v i).re) = 0
  · refine h _ (fun h₂ ↦ hv ?_) hb
    funext i
    exact Complex.ext (congrFun h₁ i) (congrFun h₂ i)
  · exact h _ h₁ ha

/-- If the eigenspace of `A` at `l` on real vectors is spanned by `x`, so is the one on complex
vectors. -/
theorem simple_complex (h : ∀ w : ι → ℝ, A *ᵥ w = l • w → ∃ a : ℝ, w = a • x)
    (he : A.map Complex.ofRealHom *ᵥ v = (l : ℂ) • v) :
    ∃ z : ℂ, v = z • (fun i ↦ (x i : ℂ)) := by
  obtain ⟨ha, hb⟩ := split_eigen he
  obtain ⟨a, ha'⟩ := h _ ha
  obtain ⟨b, hb'⟩ := h _ hb
  refine ⟨⟨a, b⟩, ?_⟩
  funext i
  apply Complex.ext
  · simpa using congrFun ha' i
  · simpa using congrFun hb' i

/-- The smallest positive eigenvalue on real vectors is at most every positive real eigenvalue on
complex vectors. -/
theorem IsBottom.least_complex (h : IsBottom A l x) (hr : 0 < r) (hv : v ≠ 0)
    (he : A.map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) : l ≤ r :=
  InversePositive.least_complex (h.least _ hr) hv he

/-- The eigenspace at the smallest positive eigenvalue on complex vectors is spanned by the real
eigenvector. -/
theorem IsBottom.simple_complex (h : IsBottom A l x)
    (he : A.map Complex.ofRealHom *ᵥ v = (l : ℂ) • v) :
    ∃ z : ℂ, v = z • (fun i ↦ (x i : ℂ)) :=
  InversePositive.simple_complex h.simple he

end ManyBody.InversePositive

end
