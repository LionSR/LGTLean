/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.PolynomialFamily
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Cyclicity from distinct eigenvalues and a nonvanishing coordinate

Let `M` be an `n × n` matrix over a commutative ring `R` and `f : R →+* S` a homomorphism to a
domain. Suppose that over `S` the matrix `f M` has `n` distinct eigenvalues `r i` with eigenvectors
`v i`, all normalized by `v i k = 1` at the same coordinate `k`. Then `det (powerTable Mᵀ k) ≠ 0`,
that is, the unit vector `e_k` is cyclic for the transpose of `M`. Here `powerTable A k` is the
matrix with columns `A ^ j e_k`, `0 ≤ j < n`.

The proof is the factorization `(powerTable Aᵀ k)ᵀ * V = (vandermonde r)ᵀ` for `A = f M`, where `V`
has the columns `v i`. The Vandermonde determinant is nonzero, and the determinant over `S` is the
image of the one over `R`.

## Main results

* `ManyBody.Krylov.observed_vandermonde`: the factorization.
* `ManyBody.Krylov.cyclic_of_observed`: the criterion for cyclicity.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Krylov

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The Krylov matrix commutes with ring homomorphisms. -/
theorem powerTable_map (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    (powerTable M k).map f = powerTable (M.map f) k := by
  ext i j
  exact congrArg (fun A : Matrix (Fin n) (Fin n) S ↦ A i k) (map_pow f.mapMatrix M j.val)

/-- If `A v i = r i • v i` and `v i k = 1` for all `i`, the transposed Krylov matrix of `Aᵀ` and
`e_k`, multiplied by the matrix with columns `v i`, is the transposed Vandermonde matrix of the
`r i`. -/
theorem observed_vandermonde {A : Matrix (Fin n) (Fin n) R} {r : Fin n → R}
    {v : Fin n → Fin n → R} {k : Fin n} (he : ∀ i, A *ᵥ v i = r i • v i)
    (hk : ∀ i, v i k = 1) :
    (powerTable Aᵀ k)ᵀ * Matrix.of (fun i j ↦ v j i) = (vandermonde r)ᵀ := by
  have hp (i) (l : ℕ) : A ^ l *ᵥ v i = r i ^ l • v i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, he, smul_smul, pow_succ]
  ext i j
  have hh := congrFun (hp j i.val) k
  rw [Pi.smul_apply, hk, smul_eq_mul, mul_one] at hh
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, powerTable, Matrix.of_apply,
    ← Matrix.transpose_pow, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hh

/-- If over a domain `S` the image of `M` has `n` distinct eigenvalues with eigenvectors normalized
to one at the coordinate `k`, then the Krylov determinant of `Mᵀ` and `e_k` is nonzero over `R`. -/
theorem cyclic_of_observed [IsDomain S] (f : R →+* S) {M : Matrix (Fin n) (Fin n) R}
    {r : Fin n → S} {v : Fin n → Fin n → S} {k : Fin n}
    (hr : Function.Injective r) (he : ∀ i, M.map f *ᵥ v i = r i • v i)
    (hk : ∀ i, v i k = 1) : (powerTable Mᵀ k).det ≠ 0 := by
  have ha := congrArg Matrix.det (observed_vandermonde he hk)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose] at ha
  intro h
  have hz := congrArg f h
  rw [RingHom.map_det, map_zero] at hz
  change ((powerTable Mᵀ k).map f).det = 0 at hz
  rw [powerTable_map] at hz
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hr
    (ha.symm.trans (mul_eq_zero_of_left hz _))

end ManyBody.Krylov

end
