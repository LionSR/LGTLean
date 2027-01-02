/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LocalEnergy
import LGTLean.Net.InversePositive.Complex

/-!
# Boundary data in a weighted basis

A common positive change of coordinates on both factors suffices.
The conclusion on the original coordinates applies also to complex
eigenvectors at a real spectral value.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}
variable {w : Fin (n + 1) → ℝ}

/-- Simultaneous diagonal change of basis. -/
def scaled (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (w : Fin (n + 1) → ℝ) :=
  normalize A 1 w w

theorem scaled_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w : Fin (n + 1) → ℝ) (i j) : scaled A w i j = A i j * w j / w i := by
  simp [scaled, normalize]

theorem scaled_action (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hw : ∀ i, 0 < w i)
    (x : Fin (n + 1) → ℝ) : scaled A w *ᵥ (x / w) = (A *ᵥ x) / w := by
  have he : w * (x / w) = x := funext fun i ↦ mul_div_cancel₀ _ (hw i).ne'
  ext i
  rw [scaled, normalize_mulVec, he, one_mul, Pi.div_apply]

theorem scaled_boundary (hw : ∀ i, 0 < w i)
    (hA : NegativeEnergy (shifted (scaled A w)) r)
    (hB : NegativeEnergy (shifted (scaled B w)) r) (hr : 0 ≤ r)
    {l : ℝ} (hl : |l| ≤ r ^ 2) (hx : x 0 = 0) (hy : (B *ᵥ x) 0 = 0)
    (he : (A * B) *ᵥ x = l • x) : x = 0 := by
  have h : x / w = 0 := by
    refine boundary_zero hA hB hr hl (by simp [hx]) ?_ ?_
    · rw [scaled_action B hw, Pi.div_apply, hy, zero_div]
    · rw [← mulVec_mulVec, scaled_action B hw, scaled_action A hw, mulVec_mulVec, he,
        smul_div_assoc]
  funext i
  exact (div_eq_zero_iff.mp (congrFun h i)).resolve_right (hw i).ne'

theorem complex_boundary (hw : ∀ i, 0 < w i)
    (hA : NegativeEnergy (shifted (scaled A w)) r)
    (hB : NegativeEnergy (shifted (scaled B w)) r) (hr : 0 ≤ r)
    {l : ℝ} (hl : ∀ z : Fin (n + 1) → ℝ, z ≠ 0 → (A * B) *ᵥ z = l • z → |l| ≤ r ^ 2)
    {v : Fin (n + 1) → ℂ} (hx : v 0 = 0) (hy : (B.map Complex.ofRealHom *ᵥ v) 0 = 0)
    (he : (A * B).map Complex.ofRealHom *ᵥ v = (l : ℂ) • v) : v = 0 := by
  have aux (z : Fin (n + 1) → ℝ) (hz : (A * B) *ᵥ z = l • z) (h₀ : z 0 = 0)
      (h₁ : (B *ᵥ z) 0 = 0) : z = 0 := by
    by_contra hn
    exact hn (scaled_boundary hw hA hB hr (hl _ hn hz) h₀ h₁ hz)
  obtain ⟨hu, ht⟩ := split_eigen he
  have h₁ := aux _ hu (by simp [hx]) (by
    simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re hy)
  have h₂ := aux _ ht (by simp [hx]) (by
    simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im hy)
  funext i
  exact Complex.ext (congrFun h₁ i) (congrFun h₂ i)

end ManyBody.InversePositive

end
