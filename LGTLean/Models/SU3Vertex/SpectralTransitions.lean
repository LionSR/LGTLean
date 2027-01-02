/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralResolution

/-!
# Expectation values, transition amplitudes and functions of the seventh Casimir operator

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`, and consider the sector
with `n + 2` kets. In its basis `e_0 - e_1, …, e_n - e_{n+1}, e_{n+1}` (`Q.assemble s n t`), after a
diagonal change of coordinates (`Q.encode`), the operator `N • C_T`, `N = Q.totalScale n t > 0`, has
an integer matrix `M = Q.completeMat n t` of order `n + 2`, with at most four nonzero diagonals on
each side and the entries `1` on the outermost upper one. We call `z ∈ ℂ` a root if `z - M`
(`Q.fullPencil n t z`) is singular. This is the equation `Q.localDet n t (Int.castRingHom ℂ) z = 0`,
where `localDet` is, up to sign, `z` times a determinant of order at most four. The eigenvalues of
`C_T` in the sector are the numbers `z / N` for the roots `z`.

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). For a root `z` the vector
`ψ(z) ∈ ℂ^(n+2)` (`Q.stateVector n t z`) is the unique solution of `M ψ = z ψ` with `ψ_k = 1`, and
`Ψ(z)` (`Q.spectralState s n t z`) is the corresponding vector of the sector.

The map `Q.decode s n t` from `ℂ^(n+2)` to the sector sends coefficients in the integer
coordinates to vectors, so `Ψ(z)` is the image of `ψ(z)`. The row `δ(z)` (`Q.dualState n t z`)
satisfies `δ(z) · v = ⟨Ψ(z), decode v⟩ / ‖Ψ(z)‖²` for all `v`.

This file expresses quantities in normalised eigenvectors by the rows `δ(z)`.

* If `A` is an operator on the Fock space and `v` are the coordinates of `A Ψ(z)`, then
  `δ(z) · v = ⟨Ψ(z), A Ψ(z)⟩ / ‖Ψ(z)‖²`.
* Let `Ψ`, `Φ` be eigenvectors in two sectors, which may be different, and let `x`, `y` be
  coefficient vectors with `⟨Ψ, decode x⟩ = ⟨decode y, Φ⟩`. Then the product of `δ(z) · x` and
  `δ(w) · y`, for the roots `z`, `w` of `Ψ`, `Φ`, is `|⟨Ψ, decode x⟩|² / (‖Ψ‖² ‖Φ‖²)`. For an
  operator `O` that maps the second sector to the first, this applies to `decode x = O Φ` and
  `decode y = O† Ψ`, and gives the squared matrix element of `O` between unit vectors.
* For a function `f` on the spectrum, `∑ i, f(r_i) (δ(r_i) · v) ψ(r_i)` (`Q.spectralSum n t r f v`)
  is the action of `f(M)` on `v`, and these operators multiply like the functions.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.spectralSum`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.expectation`, `LGT.SU3Vertex.LoopChart.LoopChain.transition`.
* `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.spectralSum_one`,
  `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.spectralSum_mul`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

variable {z : ℂ}

/-- For a root `z`, an operator `A` on the Fock space and the coordinates `v` of `A Ψ(z)`, the
number `δ(z) · v` is the expectation value of `A` in the normalised eigenvector `Ψ(z) / ‖Ψ(z)‖`. -/
theorem expectation (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) (A : Module.End ℂ Fock)
    (v : Fin (n + 2) → ℂ)
    (hv : Q.decode s n t v = A (Q.spectralState s n t z)) :
    Q.dualState n t z ⬝ᵥ v =
      ⟪Q.spectralState s n t z, A (Q.spectralState s n t z)⟫_ℂ /
        (‖Q.spectralState s n t z‖ : ℂ) ^ 2 := by
  rw [Q.dualState_spec s _ _ h, hv, inner_self_eq_norm_sq_to_K]
  rfl

variable (R : LoopChain) (b : Bool) (m u : ℕ) {w : ℂ}

/-- Let `Ψ` and `Φ` be the eigenvectors for roots `z`, `w` in two sectors, possibly different, and
let `x`, `y` be coefficient vectors with `⟨Ψ, decode x⟩ = ⟨decode y, Φ⟩`. Then
`(δ(z) · x) (δ(w) · y) = |⟨Ψ, decode x⟩|² / (‖Ψ‖² ‖Φ‖²)`. -/
theorem transition (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0)
    (hw : R.localDet m u (Int.castRingHom ℂ) w = 0)
    (x : Fin (n + 2) → ℂ) (y : Fin (m + 2) → ℂ)
    (hadj : ⟪Q.spectralState s n t z, Q.decode s n t x⟫_ℂ =
      ⟪R.decode b m u y, R.spectralState b m u w⟫_ℂ) :
    (Q.dualState n t z ⬝ᵥ x) * (R.dualState m u w ⬝ᵥ y) =
      (‖⟪Q.spectralState s n t z, Q.decode s n t x⟫_ℂ‖ : ℂ) ^ 2 /
        ((‖Q.spectralState s n t z‖ : ℂ) ^ 2 * (‖R.spectralState b m u w‖ : ℂ) ^ 2) := by
  rw [Q.dualState_spec s _ _ hz, R.dualState_spec b _ _ hw, div_mul_div_comm,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm (R.spectralState b m u w) (R.decode b m u y), ← hadj, Complex.mul_conj']
  rfl

/-- The vector `∑ i, f(r_i) (δ(r_i) · v) ψ(r_i)`, the function `f` of the integer matrix `M`
applied to `v` when `r` lists the roots. -/
def spectralSum (r : Fin (n + 2) → ℂ) (f : ℂ → ℂ) (v : Fin (n + 2) → ℂ) :=
  ∑ i, (f (r i) * (Q.dualState n t (r i) ⬝ᵥ v)) • Q.stateVector n t (r i)

namespace IsListing

variable {Q n t} {r : Fin (n + 2) → ℂ} (h : Q.IsListing n t r)
/-- The sum is the product of the matrix of eigenvectors, the diagonal matrix `f(r_i)`, and the
matrix of dual rows, applied to `v`. -/
theorem spectralSum_apply (f : ℂ → ℂ) (v : Fin (n + 2) → ℂ) :
    Q.spectralSum n t r f v =
      Q.synthesis n t r *ᵥ Matrix.diagonal (f ∘ r) *ᵥ Q.analysis n t r *ᵥ v := by
  funext j
  rw [spectralSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  exact mul_comm _ _

include h

/-- For the constant function one the sum is `v`. -/
theorem spectralSum_one (v : Fin (n + 2) → ℂ) :
    Q.spectralSum n t r (fun _ ↦ 1) v = v := by
  simpa only [spectralSum, one_mul] using h.expansion v

/-- Applying the function `g` and then `f` is the same as applying the product `f g`. -/
theorem spectralSum_mul (f g : ℂ → ℂ) (v : Fin (n + 2) → ℂ) :
    Q.spectralSum n t r f (Q.spectralSum n t r g v) =
      Q.spectralSum n t r (f * g) v := by
  rw [spectralSum_apply, spectralSum_apply, spectralSum_apply,
    mulVec_mulVec _ (Q.analysis n t r) (Q.synthesis n t r), h.left, one_mulVec,
    mulVec_mulVec _ (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  rfl

end IsListing

end LGT.SU3Vertex.LoopChart.LoopChain

end
