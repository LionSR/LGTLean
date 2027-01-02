/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSpectrum

/-!
# Removing the smallest eigenvalue of a matrix

Let `M` be a real matrix on `n + 1` sites with smallest positive eigenvalue `l`, whose eigenspace is
spanned by a strictly positive vector `v` (`IsBottom M l v`). Write vectors as `x = v u` and divide
`M` by `l`. The matrix `M i j v j / (l v i)` has row sums one and acts on the differences of
neighbouring values of `u` as an `n × n` matrix `N`. For an eigenvector `M x = r x`, the vector

  `project v x = (x (i+1) / v (i+1) - x i / v i)_i`

satisfies `N (project v x) = (r / l) (project v x)`. The map `project v` is injective on the
eigenspaces of `M` at `r ≠ l`. If one is not an eigenvalue of `N`, every eigenvector of `N` is the
image of one of `M`. Thus `N` then has the real eigenvalues of `M` other than `l`, divided by `l`,
and `project v` identifies the eigenspaces. These data are the structure `Deflation M l v N`.

## Main definitions

* `ManyBody.InversePositive.Deflation`, `ManyBody.InversePositive.project`.

## Main results

* `ManyBody.InversePositive.Deflation.map`, `ManyBody.InversePositive.Deflation.injective`,
  `ManyBody.InversePositive.Deflation.lift`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {N : Matrix (Fin n) (Fin n) ℝ} {v x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
  {l r : ℝ}

/-- The matrix `N` is the action of `M / l` on the differences of the ratios `x / v`, where `v` is
the positive eigenvector at the smallest positive eigenvalue `l` of `M`, and one is not an
eigenvalue of `N`. -/
structure Deflation (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (l : ℝ)
    (v : Fin (n + 1) → ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The number `l` is the smallest positive eigenvalue, with the positive eigenvector `v`. -/
  bottom : IsBottom M l v
  /-- The matrix `N` is the action on differences. -/
  reduced : N = derivative (normalize M l v v)
  /-- The number one is not an eigenvalue of `N`. -/
  separate : ∀ y : Fin n → ℝ, y ≠ 0 → N *ᵥ y ≠ y

/-- The differences of neighbouring values of `x / v`, as a linear map. -/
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

/-- The rescaled matrix has row sums one. -/
theorem one (h : Deflation M l v N) : normalize M l v v *ᵥ 1 = 1 :=
  normalize_one h.bottom.eigen h.bottom.pos h.bottom.strict

/-- The map `project v` takes solutions of `M x = r x` to solutions of `N y = (r / l) y`. -/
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

/-- A vector `x` with `M x = r x`, `r ≠ l`, and `project v x = 0` vanishes. -/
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

/-- Every eigenvector `y` of `N` at `r` is `project v x` for an eigenvector `x` of `M` at `r l`. -/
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
