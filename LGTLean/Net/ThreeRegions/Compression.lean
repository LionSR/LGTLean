/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Reference

/-!
# Overlap of a local projection with one configuration of its region

Let `a` be a configuration of a finite system and `Π_K = pin a K` the projection onto the
configurations that agree with `a` on the region `K` (`ManyBody.ThreeRegions.pin`). An operator
`C` acting on `K` only (`C ∈ supportedOperators X K`) is a scalar between two copies of `Π_K`,

    Π_K C Π_K = C(a, a) Π_K,

because its matrix elements are zero between configurations that differ outside `K`. Consequently
an orthogonal projection `B` at operator-norm distance at most `ε` from such a `C` satisfies

    ‖Π_K B‖² ≤ |B(a, a)| + 2ε.

Since `|B(a, a)| + |(1 - B)(a, a)| = 1`, the squared overlaps of `Π_K` with `B` and with `1 - B`
sum to at most `1 + 4ε`. `LGTLean/Net/ThreeRegions/Exclusion.lean` turns this into a statement on
vectors.

## Main results

* `ManyBody.ThreeRegions.compress`: the scalar compression.
* `ManyBody.ThreeRegions.overlap_bound`: the bound on `‖Π_K B‖²`.
* `ManyBody.ThreeRegions.split_diagonal`: the diagonal entries of `B` and `1 - B` sum to one.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

/-- For `C` acting on the sites of `K` only, `Π_K C Π_K = C(a, a) Π_K`. -/
theorem compress (a : 𝓧) (hc : C ∈ supportedOperators X K) :
    pin a K * C * pin a K = C a a • pin a K := by
  obtain ⟨hz, he⟩ := mem_supportedOperators_iff.1 hc
  ext x y
  rw [pin_diag, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x = y
  · subst y
    rw [diagonal_apply_eq]
    split
    · rename_i h
      rw [one_mul, mul_one, mul_one]
      exact he _ _ _ _ (match_iff.1 h) (match_iff.1 h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    simp
  rw [diagonal_apply_ne _ h, mul_zero]
  split
  · rename_i hx
    split
    · rename_i hy
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [hz _ _ ⟨i, fun hi' ↦ hi ((match_iff.1 hx i hi').trans
        (match_iff.1 hy i hi').symm), hi⟩, mul_zero, zero_mul]
    rw [mul_zero]
  rw [zero_mul, zero_mul]

private theorem sandwich_le (a : 𝓧) (K : Finset V) (B : Matrix 𝓧 𝓧 ℂ) :
    ‖pin a K * B * pin a K‖ ≤ ‖B‖ := by
  have h := (projection a K).norm_le
  calc
    _ ≤ ‖pin a K * B‖ * ‖pin a K‖ := norm_mul_le _ _
    _ ≤ ‖pin a K * B‖ := mul_le_of_le_one_right (norm_nonneg _) h
    _ ≤ ‖pin a K‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) h

/-- Let `B` be an orthogonal projection and `C` an operator on the region `K` with `‖B - C‖ ≤ ε`.
Then `‖Π_K B‖² ≤ |B(a, a)| + 2ε`. -/
theorem overlap_bound (a : 𝓧) (hb : IsStarProjection B)
    (hc : C ∈ supportedOperators X K) (hε : ‖B - C‖ ≤ ε) :
    ‖pin a K * B‖ ^ 2 ≤ ‖B a a‖ + 2 * ε := by
  have hp := projection a K
  have hu : ‖B a a - C a a‖ ≤ ε := (norm_apply_le_l2_opNorm (B - C) a a).trans hε
  have hd : ‖C a a‖ ≤ ‖B a a‖ + ε :=
    (norm_le_norm_add_norm_sub (B a a) (C a a)).trans (add_le_add_right hu _)
  have he : ‖pin a K * B * pin a K - pin a K * C * pin a K‖ ≤ ε := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (sandwich_le ..).trans hε
  rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hp.isSelfAdjoint.star_eq,
    hb.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc _ B B, hb.isIdempotentElem.eq]
  refine (norm_le_norm_sub_add _ (pin a K * C * pin a K)).trans ?_
  have hn : ‖pin a K * C * pin a K‖ ≤ ‖C a a‖ := by
    rw [compress a hc, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hp.norm_le
  linarith only [hd, he, hn]

open scoped ComplexOrder MatrixOrder in
/-- For an orthogonal projection `B`, `|B(a, a)| + |(1 - B)(a, a)| = 1`. -/
theorem split_diagonal (a : 𝓧) (hb : IsStarProjection B) :
    ‖B a a‖ + ‖(1 - B) a a‖ = 1 := by
  have h1 := Complex.norm_of_nonneg' ((Matrix.nonneg_iff_posSemidef.1 hb.nonneg).diag_nonneg
    (i := a))
  have h2 := Complex.norm_of_nonneg' ((Matrix.nonneg_iff_posSemidef.1 hb.one_sub.nonneg).diag_nonneg
    (i := a))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, h1, h2, Matrix.sub_apply, Matrix.one_apply_eq, Complex.ofReal_one,
    add_sub_cancel]

end ManyBody.ThreeRegions

end
