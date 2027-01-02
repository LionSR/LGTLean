/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.PolynomialFamily
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Cyclicity from one common observation

A full list of distinct eigenvalues with eigenvectors normalized
at one fixed position factors the transposed Krylov table through
a Vandermonde matrix. The certificate descends along a change of
rings. Move to QICLean with the general Krylov interface.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Krylov

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem powerTable_map (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    (powerTable M k).map f = powerTable (M.map f) k := by
  ext i j
  exact congrArg (fun A : Matrix (Fin n) (Fin n) S ↦ A i k) (map_pow f.mapMatrix M j.val)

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
