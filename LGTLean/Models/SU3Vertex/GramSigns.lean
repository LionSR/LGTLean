/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPhases
import LGTLean.Net.SpectralOverlaps

/-!
# Strict checkerboard sign of the Gram matrix

Resolve the identity in the cubic eigenbasis. The sign result
for each level rules out cancellation between the terms. No
determinant inequalities or bounds on the quanta are required.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.ThreeTerm ManyBody.InversePositive

variable (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0)

include h0

/-- **Every entry of the signed Gram matrix is strictly positive** in every
nonzero sector. See `exists_chain` for the sector parameters. -/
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

/-- Neighbouring naive kets have negative real overlap. More generally
the sign is the parity of the difference of their indices. -/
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
