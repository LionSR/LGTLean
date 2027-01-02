/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochFrame
import LGTLean.Reduction.BlochSign

/-!
# The sum of a translated basis with weights on the internal indices

Let `Φ (x, q)` be vectors of `ℓ²(X)` indexed by `(ℤ/L)^D × Q`, and let `H = d + T` act on them by a
translation invariant matrix `t`. For `v ∈ ℂ^Q` this file considers the vector
`restVector Φ v = ∑_{x,q} v q • Φ (x, q)`, which has momentum zero. If `v` is an eigenvector of the
Bloch matrix `blochMatrix t 0 = ∑_z t (z, ·) (0, ·)` with the eigenvalue `e`, then
`H (restVector Φ v) = e • restVector Φ v`. An operator that permutes the vectors `Φ` multiplies
`restVector Φ v` by `z` if `v q = z v q'` whenever `(x, q)` is mapped to `(x', q')`.

## Main definitions

* `LGT.restVector`.

## Main results

* `LGT.energy_restVector`, `LGT.map_restVector`.
-/

open Matrix Finset ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {Q A X : Type*} [Fintype Q] [Fintype A]

/-- If the constant vector is an eigenvector of the matrix with the entries `s i s j M i j`,
`s i = ±1`, then `s` is an eigenvector of `M` with the same eigenvalue. -/
theorem mulVec_of_signedMatrix {s : Q → ℝ} (hs : ∀ i, s i * s i = 1)
    {M : Matrix Q Q ℂ} {e : ℂ}
    (h : signedMatrix s M *ᵥ (fun _ ↦ 1) = e • (fun _ ↦ 1)) :
    M *ᵥ (fun i ↦ (s i : ℂ)) = e • (fun i ↦ (s i : ℂ)) := by
  ext i
  have he := congrFun h i
  simp only [mulVec_apply, dotProduct, row_apply, signedMatrix_apply, mul_one, Pi.smul_apply,
    smul_eq_mul] at he ⊢
  rw [← he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul]
  have hsi : (s i : ℂ) * (s i : ℂ) = 1 := by exact_mod_cast hs i
  linear_combination -(M i j * (s j : ℂ)) * hsi

/-- The vector `∑_{x,q} v q • Φ (x, q)`, not normalized. -/
def restVector (Φ : A × Q → ℓ²(X, ℂ)) (v : Q → ℂ) : ℓ²(X, ℂ) := ∑ i, v i.2 • Φ i

theorem restVector_ne_zero [Nonempty A] {Φ : A × Q → ℓ²(X, ℂ)}
    (h : Orthonormal ℂ Φ) {v : Q → ℂ} (hv : v ≠ 0) : restVector Φ v ≠ 0 := by
  intro he
  apply hv
  funext i
  have hi := h.inner_right_fintype (fun p ↦ v p.2) (Classical.arbitrary A, i)
  unfold restVector at he
  rw [he, inner_zero_right] at hi
  exact hi.symm

theorem restVector_mem_span (Φ : A × Q → ℓ²(X, ℂ)) (v : Q → ℂ) :
    restVector Φ v ∈ Submodule.span ℂ (Set.range Φ) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

/-- If `U` permutes the vectors `Φ` by `π` and `v q = z v q'` for `π (x, q) = (x', q')`, then
`U (restVector Φ v) = z • restVector Φ v`. -/
theorem map_restVector {Φ : A × Q → ℓ²(X, ℂ)} {v : Q → ℂ}
    {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (π : Equiv.Perm (A × Q))
    (h : ∀ i, U (Φ i) = Φ (π i)) {z : ℂ} (hz : ∀ i, v i.2 = z * v (π i).2) :
    U (restVector Φ v) = z • restVector Φ v := by
  rw [restVector, map_sum, ← Equiv.sum_comp π (fun i ↦ v i.2 • Φ i), smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, h, hz, mul_smul]

/-- If `H = d + T` acts on `Φ` by the translation invariant matrix `t` and `v` is an eigenvector of
`blochMatrix t 0` with the eigenvalue `e`, then `restVector Φ v` is an eigenvector of `H` with the
eigenvalue `e`. -/
theorem energy_restVector {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {D L : ℕ} [NeZero L] {Φ : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    (h : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : ∀ w x q y q', t (x + w, q) (y + w, q') = t (x, q) (y, q'))
    {v : Q → ℂ} {e : ℂ} (he : blochMatrix t (fun _ ↦ 0) *ᵥ v = e • v) (x : X) :
    (d x : ℂ) * restVector Φ v x + T (restVector Φ v) x = e * restVector Φ v x := by
  let W := fun q ↦ ∑ y, Φ (y, q)
  let M := blochMatrix t fun _ ↦ 0
  have hW : restVector Φ v = ∑ q, v q • W q := by
    rw [restVector, Fintype.sum_prod_type_right]
    simp only [W, smul_sum]
  have hU (q : Q) (y : X) :
      (∑ i, M i q • W i) y = (d y : ℂ) * W q y + T (W q) y := by
    have hh := energy_planeWave h ht (1 : AddChar (Fin D → ZMod L) ℂ) q y
    have hk : ∀ μ, (1 : AddChar (Fin D → ZMod L) ℂ) (Pi.single μ 1) =
        Complex.exp (Complex.I * 0) := by simp
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [M, blochMatrix_eq_of_addChar t (k := fun _ ↦ 0) hk, W, _root_.one_apply,
      one_smul, one_mul] at hh ⊢
    exact hh.symm
  have hM : (∑ q, v q • ∑ i, M i q • W i) = e • ∑ i, v i • W i := by
    simp only [smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
    have hi := congrFun he i
    simp only [mulVec_apply, dotProduct, row_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    simp only [M, mul_comm (v _)]
  rw [hW, ← energy_sum_smul hU v, hM]
  rfl

end LGT
