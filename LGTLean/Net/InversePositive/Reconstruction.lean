/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.ThreeSamples
import LGTLean.Net.InversePositive.Complex

/-!
# Recovering a complex combination of three vectors from three coordinates

Let `v, x, y` be real vectors on consecutive sites with `v > 0`, such that `x / v` strictly
increases and the slopes of `y / v` with respect to `x / v` strictly increase. For three sites
`i < j < k` the real matrix of the values of `v`, `x`, `y` at these sites is invertible. So the
coefficients of a vector `u = a 0 v + a 1 x + a 2 y`, with complex `a`, are obtained from `u i`,
`u j`, `u k` by its inverse.

## Main definitions

* `ManyBody.InversePositive.combine`, `ManyBody.InversePositive.reconstruction`.

## Main results

* `ManyBody.InversePositive.reconstruction_eq`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {v x y : Fin (n + 1) → ℝ}

/-- The linear combination `a 0 v + a 1 x + a 2 y` of three real vectors with complex
coefficients. -/
def combine (v x y : Fin n → ℝ) (a : Fin 3 → ℂ) : Fin n → ℂ :=
  a 0 • (fun i ↦ (v i : ℂ)) + a 1 • (fun i ↦ (x i : ℂ)) + a 2 • (fun i ↦ (y i : ℂ))

/-- The coefficients computed from the values `z` at the sites `i`, `j`, `k`, by the inverse of the
matrix of the values of `v`, `x`, `y`. -/
def reconstruction (v x y : Fin n → ℝ) (i j k : Fin n) (z : Fin 3 → ℂ) :=
  ((samples v x y i j k).map Complex.ofRealHom)⁻¹ *ᵥ z

/-- If `v > 0`, `x / v` strictly increases and the slopes of `y / v` with respect to `x / v`
strictly increase, the coefficients of a linear combination of `v`, `x`, `y` are recovered from its
values at three sites `i < j < k`. -/
theorem reconstruction_eq (hv : ∀ i, 0 < v i) (hx : StrictMono (x / v))
    (hy : StrictMono (project v y / project v x)) (i j k : Fin (n + 1))
    (hij : i < j) (hjk : j < k) (a : Fin 3 → ℂ) :
    let u := combine v x y a
    reconstruction v x y i j k ![u i, u j, u k] = a := by
  intro u
  let M := (samples v x y i j k).map Complex.ofRealHom
  have hu : ![u i, u j, u k] = M *ᵥ a := by
    ext r
    fin_cases r <;> simp [M, u, samples, combine, mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  have hm : IsUnit M.det := by
    change IsUnit (Complex.ofRealHom.mapMatrix (samples v x y i j k)).det
    rw [isUnit_iff_ne_zero, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr (det_samples_pos hv hx hy i j k hij hjk).ne'
  change M⁻¹ *ᵥ _ = _
  rw [hu, mulVec_mulVec, nonsing_inv_mul _ hm, one_mulVec]

end ManyBody.InversePositive

end
