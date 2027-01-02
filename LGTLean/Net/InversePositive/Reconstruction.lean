/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.ThreeSamples
import LGTLean.Net.InversePositive.Complex

/-!
# Complex interpolation on three ordered modes

Only a matrix of order three needs to be inverted. No hypothesis on
the separation of the sampling sites beyond distinctness is needed.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {v x y : Fin (n + 1) → ℝ}

def combine (v x y : Fin n → ℝ) (a : Fin 3 → ℂ) : Fin n → ℂ :=
  a 0 • (fun i ↦ (v i : ℂ)) + a 1 • (fun i ↦ (x i : ℂ)) + a 2 • (fun i ↦ (y i : ℂ))

def reconstruction (v x y : Fin n → ℝ) (i j k : Fin n) (z : Fin 3 → ℂ) :=
  ((samples v x y i j k).map Complex.ofRealHom)⁻¹ *ᵥ z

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
