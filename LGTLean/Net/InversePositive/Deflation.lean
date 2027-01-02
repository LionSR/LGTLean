/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSpectrum

/-!
# Exact spectral deflation

Divide by a strictly positive bottom eigenvector before differencing.
Every other eigenvalue is divided by the bottom eigenvalue. Each
such eigenspace is carried bijectively onto the corresponding one
on the shorter chain.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {N : Matrix (Fin n) (Fin n) ℝ} {v x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
  {l r : ℝ}

/-- A reduction for which the deleted eigenvalue is absent in the quotient. -/
structure Deflation (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (l : ℝ)
    (v : Fin (n + 1) → ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : Prop where
  bottom : IsBottom M l v
  reduced : N = derivative (normalize M l v v)
  separate : ∀ y : Fin n → ℝ, y ≠ 0 → N *ᵥ y ≠ y

/-- Consecutive differences of ratios to the bottom eigenvector. -/
def project (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := delta n (x / v)
  map_add' x z := by
    rw [← map_add]
    congr 1
    ext
    simp [add_div]
  map_smul' a x := by rw [smul_div_assoc, map_smul]; rfl

theorem project_apply (i : Fin n) :
    project v x i = x i.succ / v i.succ - x i.castSucc / v i.castSucc := rfl

namespace Deflation

theorem one (h : Deflation M l v N) : normalize M l v v *ᵥ 1 = 1 :=
  normalize_one h.bottom.eigen h.bottom.pos h.bottom.strict

theorem map (h : Deflation M l v N) (he : M *ᵥ x = r • x) :
    N *ᵥ project v x = (r / l) • project v x := by
  have hx : v * (x / v) = x := by
    ext i
    exact mul_div_cancel₀ _ (h.bottom.strict i).ne'
  have hk : normalize M l v v *ᵥ (x / v) = (r / l) • (x / v) := by
    ext i
    rw [normalize_mulVec, hx, he, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.div_apply, div_mul_div_comm]
  rw [h.reduced]
  change _ *ᵥ delta n (x / v) = _ • delta n (x / v)
  rw [derivative_delta h.one, hk, map_smul]

theorem injective (h : Deflation M l v N) (hr : r ≠ l) (he : M *ᵥ x = r • x)
    (hz : project v x = 0) : x = 0 := by
  have hx : x = (x / v) 0 • v := by
    have hc := delta_eq_zero (x := x / v) hz
    ext i
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_iff (h.bottom.strict i).ne']
    simpa using congrFun hc i
  have he' : M *ᵥ x = l • x := by rw [hx, mulVec_smul, h.bottom.eigen, smul_comm]
  exact (smul_eq_zero.mp (show (r - l) • x = 0 by
    rw [sub_smul, ← he, ← he', sub_self])).resolve_left (sub_ne_zero.mpr hr)

theorem lift (h : Deflation M l v N) (hy : y ≠ 0) (he : N *ᵥ y = r • y) :
    ∃ x, project v x = y ∧ M *ᵥ x = (r * l) • x := by
  have hn : r ≠ 1 := fun hr ↦ h.separate y hy (by rw [he, hr, one_smul])
  rw [h.reduced] at he
  obtain ⟨z, hz, he'⟩ := derivative_lift h.one he hn
  refine ⟨v * z, ?_, ?_⟩
  · have hv : v * z / v = z := by
      ext i
      exact mul_div_cancel_left₀ _ (h.bottom.strict i).ne'
    change delta n (_ / _) = _
    rw [hv, hz]
  · ext i
    have hk := congrFun he' i
    rw [normalize_mulVec, Pi.smul_apply, smul_eq_mul,
      div_eq_iff (mul_pos h.bottom.pos (h.bottom.strict i)).ne'] at hk
    rw [hk, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring

end Deflation

end ManyBody.InversePositive

end
