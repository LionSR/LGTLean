/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.ShootingCriterion
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A scalar observation at the boundary

At a positive product eigenvalue, equality of the two boundary
values in the system with negative coupling is a single linear
condition. Its kernel vanishes on the eigenspace.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T : ℝ}

namespace ShootingPair

theorem one_sample (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ)
    (he : (A * B) *ᵥ y = σ ^ 2 • y)
    (hb : (B *ᵥ y) 0 + σ * y 0 = 0) : y = 0 := by
  by_cases hy : y 0 = 0
  · exact scaled_boundary h.weight h.first h.second (sq_nonneg _)
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hs.le hr _)
      hy (by simpa [hy] using hb) he
  refine (h.no_equal hs hr hA hB (x := -(σ * y 0)⁻¹ • (B *ᵥ y))
    (y := (y 0)⁻¹ • y) ?_ ?_ ?_ ?_).elim
  · rw [Pi.smul_apply, smul_eq_mul, show (B *ᵥ y) 0 = -(σ * y 0) by linarith only [hb],
      neg_mul_neg, inv_mul_cancel₀ (mul_ne_zero hs.ne' hy)]
  · exact inv_mul_cancel₀ hy
  · intro i
    rw [mulVec_smul, mulVec_mulVec, he, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro i
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul]
    field_simp
    ring

/-- Evaluate the passive factor at zero and add a multiple of
the original boundary value. -/
def sample (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (σ : ℝ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj 0).comp (B.map Complex.ofRealHom).mulVecLin + (σ : ℂ) • LinearMap.proj 0

theorem sample_injective (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ) :
    Function.Injective ((sample B σ).comp
      (Module.End.eigenspace ((A * B).map Complex.ofRealHom).mulVecLin
        ((σ ^ 2 : ℝ) : ℂ)).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  have hb : (B.map Complex.ofRealHom *ᵥ z.val) 0 + (σ : ℂ) * z.val 0 = 0 :=
    LinearMap.mem_ker.mp hz
  obtain ⟨h₁, h₂⟩ := split_eigen (Module.End.mem_eigenspace_iff.mp z.property)
  have hu := h.one_sample hs hr hA hB h₁ (by
    simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re hb)
  have hv := h.one_sample hs hr hA hB h₂ (by
    simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im hb)
  exact Subtype.ext (funext fun i ↦ Complex.ext (congrFun hu i) (congrFun hv i))

theorem rank_le_one (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ) :
    Module.finrank ℂ (Module.End.eigenspace ((A * B).map Complex.ofRealHom).mulVecLin
        ((σ ^ 2 : ℝ) : ℂ)) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (h.sample_injective hs hr hA hB)

end ShootingPair

end ManyBody.InversePositive

end
