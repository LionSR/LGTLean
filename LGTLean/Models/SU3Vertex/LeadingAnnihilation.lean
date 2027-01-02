/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TraceDegree

/-!
# The lowest term of an irreducible annihilation operator

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The reverse
links are `N_10`, `N_21`, `N_02` (`reverseLink`), and `reverseDegree k` is the ideal
`traceIdeal + (N_10, N_21, N_02) ^ k`.

The irreducible annihilation operator `annihilate s I c` is the derivative in `X (s, I, c)` minus a
term with the trace operator `∑_c ∂_{a_c(I)} ∂_{b_c(I)}` and an inverse number operator. On a
product `N_10 ^ d * N_21 ^ e * N_02 ^ f * p` (`revProduct d e f p`) the derivative removes one
reverse link and the trace operator two. So the term with the fewest reverse links comes from the
trace operator. For the leg `2`, for example,

  `annihilate s 2 c (revProduct d (e + 1) (f + 1) p)`
  `  ≡ w • revProduct d e f (X (!s, 2, c) * N_01 * p)`

modulo `reverseDegree (d + e + f + 1)`, with `w ≠ 0`. The file proves this for the three legs and
for families `p i` on which each operator `(P + Q + n)⁻¹`, `n > 0`, of a leg acts as one nonzero
scalar (`CommonScale p`), as it does if all `p i` have the same number of bosons on each leg. The
theorem holds with the same scalar `w` for all members. In a determinant of annihilation operators
the members are indexed by the permutations of the colours. The result is used for the seventh
Casimir operator of arXiv:2407.19181v2, Eq. (67).

## Main results

* `LGT.SU3Vertex.CommonScale.annihilate_zero`, `LGT.SU3Vertex.CommonScale.annihilate_one`,
  `LGT.SU3Vertex.CommonScale.annihilate_two`: the lowest terms for the three legs.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {α : Type*} {p q : α → Fock} {z : ℂ} {k : ℕ}

/-- Let `p i` be a family with a common scale in the power `k + 2` of the ideal of the reverse
links, and `trace I (p i) ≡ z q i` modulo the power `k + 1`, with `z ≠ 0`. Then there is `w ≠ 0`
with `annihilate s I (χ i) (p i) ≡ w X (!s, I, χ i) q i` modulo `reverseDegree (k + 1)` for all `i`.
-/
theorem CommonScale.annihilate_lead (hp : CommonScale p) (s : Bool) (I : Fin 3)
    (χ : α → Fin 3) (hz : z ≠ 0) (hdeg : ∀ i, p i ∈ reverseIdeal ^ (k + 2))
    (htr : ∀ i, trace I (p i) - z • q i ∈ reverseIdeal ^ (k + 1)) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, annihilate s I (χ i) (p i) -
      w • (X (!s, I, χ i) * q i) ∈ reverseDegree (k + 1) := by
  obtain ⟨r, hr, he⟩ := hp I 1 (by decide)
  refine ⟨-(r * z), neg_ne_zero.mpr (mul_ne_zero hr hz), fun i ↦ reverseIdeal_pow_le _ ?_⟩
  have h1 := pderiv_mem_ideal_pow (s, I, χ i) (hdeg i)
  have h2 := Ideal.mul_mem_left _ (X (!s, I, χ i))
    (Submodule.smul_of_tower_mem _ r (htr i))
  change pderiv (s, I, χ i) (p i) - X (!s, I, χ i) * trace I (legScale I 1 (p i)) - _ ∈ _
  rw [he, map_smul, neg_smul, sub_neg_eq_add]
  rw [smul_sub, smul_smul, mul_sub, mul_smul_comm (r * z) (X (!s, I, χ i))] at h2
  convert sub_mem h1 h2 using 1
  abel

private theorem pos_count (d e : ℕ) :
    ((d + 1 : ℕ) : ℂ) * ((e + 1 : ℕ) : ℂ) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

private theorem rev_mul (d e f : ℕ) (x p : Fock) :
    x * revProduct d e f p = revProduct d e f (x * p) := by
  unfold revProduct
  ac_rfl

private theorem rev_two (d e f : ℕ) (p : Fock) :
    revProduct d e f p = pair false 2 1 ^ e *
      (pair false 0 2 ^ f * (pair false 1 0 ^ d * p)) := by
  change pair false 1 0 ^ d * (pair false 2 1 ^ e * (pair false 0 2 ^ f * p)) = _
  ac_rfl

private theorem rev_zero (d e f : ℕ) (p : Fock) :
    revProduct d e f p = pair false 0 2 ^ f *
      (pair false 1 0 ^ d * (pair false 2 1 ^ e * p)) := by
  change pair false 1 0 ^ d * (pair false 2 1 ^ e * (pair false 0 2 ^ f * p)) = _
  ac_rfl

/-- On the leg `2` an annihilation operator joins the links `N_21` and `N_02` to `N_01`, to lowest
order in the reverse links. -/
theorem CommonScale.annihilate_two (hp : CommonScale p) (s : Bool) (χ : α → Fin 3)
    (d e f : ℕ) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, annihilate s 2 (χ i) (revProduct d (e + 1) (f + 1) (p i)) -
      w • revProduct d e f (X (!s, 2, χ i) * (pair false 0 1 * p i)) ∈
        reverseDegree (d + e + f + 1) := by
  obtain ⟨w, hw, h⟩ := (hp.revProduct_mul d (e + 1) (f + 1)).annihilate_lead s 2 χ (pos_count e f)
    (k := d + e + f) (q := fun i ↦ revProduct d e f (pair false 0 1 * p i)) (fun i ↦ by
      rw [show d + e + f + 2 = d + (e + 1) + (f + 1) by omega]
      exact revProduct_mem _ _ _ _) (fun i ↦ by
      have hh := trace_revFactors (I := 2) (J := 1) (K := 0) (by decide) (by decide)
        (reverseLink_mem 1) (reverseLink_mem 2) (reverseLink_mem 0) e f d (p i)
      rw [show e + f + d + 1 = d + e + f + 1 by omega] at hh
      rw [rev_two, rev_two]
      exact hh)
  refine ⟨w, hw, fun i ↦ ?_⟩
  have hi := h i
  rw [rev_mul] at hi
  exact hi

/-- On the leg `1` an annihilation operator joins the links `N_21` and `N_10` to `N_20`, to lowest
order in the reverse links. -/
theorem CommonScale.annihilate_one (hp : CommonScale p) (s : Bool) (χ : α → Fin 3)
    (d e f : ℕ) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, annihilate s 1 (χ i) (revProduct (d + 1) (e + 1) f (p i)) -
      w • revProduct d e f (X (!s, 1, χ i) * (pair false 2 0 * p i)) ∈
        reverseDegree (d + e + f + 1) := by
  obtain ⟨w, hw, h⟩ := (hp.revProduct_mul (d + 1) (e + 1) f).annihilate_lead s 1 χ (pos_count d e)
    (k := d + e + f) (q := fun i ↦ revProduct d e f (pair false 2 0 * p i)) (fun i ↦ by
      rw [show d + e + f + 2 = d + 1 + (e + 1) + f by omega]
      exact revProduct_mem _ _ _ _) (fun i ↦
        trace_revFactors (I := 1) (J := 0) (K := 2) (by decide) (by decide)
          (reverseLink_mem 0) (reverseLink_mem 1) (reverseLink_mem 2) d e f (p i))
  refine ⟨w, hw, fun i ↦ ?_⟩
  have hi := h i
  rw [rev_mul] at hi
  exact hi

/-- On the leg `0` an annihilation operator joins the links `N_10` and `N_02` to `N_12`, to lowest
order in the reverse links. -/
theorem CommonScale.annihilate_zero (hp : CommonScale p) (s : Bool) (χ : α → Fin 3)
    (d e f : ℕ) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, annihilate s 0 (χ i) (revProduct (d + 1) e (f + 1) (p i)) -
      w • revProduct d e f (X (!s, 0, χ i) * (pair false 1 2 * p i)) ∈
        reverseDegree (d + e + f + 1) := by
  obtain ⟨w, hw, h⟩ := (hp.revProduct_mul (d + 1) e (f + 1)).annihilate_lead s 0 χ (pos_count f d)
    (k := d + e + f) (q := fun i ↦ revProduct d e f (pair false 1 2 * p i)) (fun i ↦ by
      rw [show d + e + f + 2 = d + 1 + e + (f + 1) by omega]
      exact revProduct_mem _ _ _ _) (fun i ↦ by
      have hh := trace_revFactors (I := 0) (J := 2) (K := 1) (by decide) (by decide)
        (reverseLink_mem 2) (reverseLink_mem 0) (reverseLink_mem 1) f d e (p i)
      rw [show f + d + e + 1 = d + e + f + 1 by omega] at hh
      rw [rev_zero, rev_zero]
      exact hh)
  refine ⟨w, hw, fun i ↦ ?_⟩
  have hi := h i
  rw [rev_mul] at hi
  exact hi

end LGT.SU3Vertex

end
