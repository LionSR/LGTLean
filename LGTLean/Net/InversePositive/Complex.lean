/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Product
import Mathlib.Analysis.Complex.Basic

/-!
# Simplicity after scalar extension

If the real coordinate matrix acts on a complex Hilbert space,
its real positive spectrum and the simplicity of its bottom level
can still be tested entirely over the reals.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x y : ι → ℝ}
variable {r l : ℝ} {v : ι → ℂ}

omit [Fintype ι] in
theorem complex_ne_zero (h : x ≠ 0) : (fun i ↦ (x i : ℂ)) ≠ 0 := by
  intro he
  apply h
  funext i
  simpa using congrFun he i

theorem complex_eigen (he : A *ᵥ x = r • x) :
    A.map Complex.ofRealHom *ᵥ (fun i ↦ (x i : ℂ)) = (r : ℂ) • (fun i ↦ (x i : ℂ)) := by
  funext i
  simpa [mulVec, dotProduct, Complex.ofReal_sum] using
    congrArg (fun t : ℝ ↦ (t : ℂ)) (congrFun he i)

theorem split_eigen (he : A.map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) :
    A *ᵥ (fun i ↦ (v i).re) = r • (fun i ↦ (v i).re) ∧
    A *ᵥ (fun i ↦ (v i).im) = r • (fun i ↦ (v i).im) := by
  constructor <;> funext i
  · simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun he i)
  · simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun he i)

theorem least_complex (h : ∀ w : ι → ℝ, w ≠ 0 → A *ᵥ w = r • w → l ≤ r)
    (hv : v ≠ 0)
    (he : A.map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) : l ≤ r := by
  obtain ⟨ha, hb⟩ := split_eigen he
  by_cases h₁ : (fun i ↦ (v i).re) = 0
  · refine h _ (fun h₂ ↦ hv ?_) hb
    funext i
    exact Complex.ext (congrFun h₁ i) (congrFun h₂ i)
  · exact h _ h₁ ha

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

theorem IsBottom.least_complex (h : IsBottom A l x) (hr : 0 < r) (hv : v ≠ 0)
    (he : A.map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) : l ≤ r :=
  InversePositive.least_complex (h.least _ hr) hv he

theorem IsBottom.simple_complex (h : IsBottom A l x)
    (he : A.map Complex.ofRealHom *ᵥ v = (l : ℂ) • v) :
    ∃ z : ℂ, v = z • (fun i ↦ (x i : ℂ)) :=
  InversePositive.simple_complex h.simple he

end ManyBody.InversePositive

end
