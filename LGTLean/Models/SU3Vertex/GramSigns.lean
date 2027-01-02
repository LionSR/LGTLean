/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPhases
import LGTLean.Net.SpectralOverlaps

/-!
# The Gram matrix of the signed naive kets has positive entries

## Setting

The naive kets `k_i` (`chainKet`), `0 ≤ i ≤ N = min(d, e, f)` (`chainLength`), of a sector of the
trivalent `SU(3)` vertex have `a + i, b + i, c + i` quanta of the link operators on the links
`01, 12, 20` and `d - i, e - i, f - i` on `10, 21, 02`, and `t` factors `T_A†` or `T_B†`; the
assumption `a b c = 0` says that the chain starts at its first ket. The kets are linearly
independent but not orthogonal for the Fock inner product. The signed kets are `e_i = (-1)^i k_i`.
Every nonzero sector has such a chain (`exists_chain`).

## Main results

* `LGT.SU3Vertex.signed_gram_positive`: `⟨e_i, e_j⟩ > 0` for all `i, j`.
* `LGT.SU3Vertex.chainKet_gram_sign`: the real number `⟨k_i, k_j⟩` has the sign `(-1)^{i+j}`.

The cubic operator is symmetric on the sector, so there is an orthonormal basis of eigenvectors
`v`, and `⟨e_i, e_j⟩ = Σ_v ⟨e_i, v⟩ ⟨v, e_j⟩`. By `cubic_overlap_positive` every term is positive.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.ThreeTerm ManyBody.InversePositive

variable (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0)

include h0

/-- **Positive Gram matrix.** If `a b c = 0`, then `⟨e_i, e_j⟩ > 0` for any two signed kets
`e_i = (-1)^i k_i` of the chain, `i, j ≤ N`. See `exists_chain` for the chain of a given nonzero
sector. -/
theorem signed_gram_positive {i j : ℕ} (hi : i ≤ chainLength d e f)
    (hj : j ≤ chainLength d e f) :
    ∃ r : ℝ, 0 < r ∧
      ⟪alt ℂ (chainKet s t a b c d e f) i, alt ℂ (chainKet s t a b c d e f) j⟫_ℂ = r := by
  have hU : ∀ v ∈ sector (label (quanta a b c d e f) s t), cubicOperator v ∈
      sector (label (quanta a b c d e f) s t) := fun _ ↦ cubicOperator_mem_sector
  refine ManyBody.inner_pos_of_spectral hU (fun _ hx _ hy ↦
    inner_cubicOperator (sector_le_harmonic _ hx) (sector_le_harmonic _ hy)) ?_
    (Submodule.smul_mem _ _ (chainKet_mem_sector _ _ _ _ _ _ _ _ hi))
    (Submodule.smul_mem _ _ (chainKet_mem_sector _ _ _ _ _ _ _ _ hj))
    (fun _ hv hn _ he ↦ cubic_overlap_positive s t d e f h0 hv hn he hi hj)
  rw [finrank_sector _ _ _ _ _ h0]
  exact Nat.succ_pos _

/-- If `a b c = 0`, then `(-1)^{i+j} ⟨k_i, k_j⟩ > 0` for all naive kets of the chain. In particular
neighbouring naive kets have negative overlap. -/
theorem chainKet_gram_sign {i j : ℕ} (hi : i ≤ chainLength d e f)
    (hj : j ≤ chainLength d e f) :
    ∃ r : ℝ, 0 < r ∧
      (-1 : ℂ) ^ (i + j) * ⟪chainKet s t a b c d e f i, chainKet s t a b c d e f j⟫_ℂ = r := by
  obtain ⟨r, hr, he⟩ := signed_gram_positive s t d e f h0 hi hj
  refine ⟨r, hr, ?_⟩
  rwa [alt, alt, inner_smul_left, inner_smul_right, map_pow, map_neg, map_one,
    ← mul_assoc, ← pow_add] at he

end LGT.SU3Vertex

end
