/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingAnnihilation

/-!
# The lowest term of a determinant of annihilation operators

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The reverse
links are `N_10`, `N_21`, `N_02` (`reverseLink`), and `reverseDegree k` is the ideal
`traceIdeal + (N_10, N_21, N_02) ^ k`.

The operator `tripleAnnihilate s` (`T_A` or `T_B`) is the determinant over the colours of three
irreducible annihilation operators of species `s`, one for each leg. Each of them removes at most
two reverse links, hence the determinant at most six. On a product
`N_10 ^ (d + 2) * N_21 ^ (e + 2) * N_02 ^ (f + 2) * p` (`revProduct`), where `p` has a definite
number of bosons on each leg, the term with exactly six links fewer is a nonzero multiple of

  `N_10 ^ d * N_21 ^ e * N_02 ^ f * T_{!s} * N_01 N_12 N_20 * p`:

two reverse circuits are replaced by one circuit `0 → 1 → 2 → 0` and the determinant of the other
species. The congruence holds modulo `reverseDegree (d + e + f + 1)`. It is used for the seventh
Casimir operator of arXiv:2407.19181v2, Eq. (67).

## Main definitions

* `LGT.SU3Vertex.forwardCycle`: the product `N_01 N_12 N_20`.

## Main results

* `LGT.SU3Vertex.tripleAnnihilate_mem_reverseDegree`: a determinant removes at most six reverse
  links.
* `LGT.SU3Vertex.tripleAnnihilate_lead`: the lowest term.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The product `N_01 N_12 N_20` of the links of the circuit `0 → 1 → 2 → 0`. -/
def forwardCycle : Fock := pair false 0 1 * (pair false 1 2 * pair false 2 0)

theorem CommonScale.cycle_mul {α : Type*} {p : α → Fock} (h : CommonScale p) :
    CommonScale (fun i ↦ forwardCycle * p i) := by
  simpa only [forwardCycle, mul_assoc] using ((h.pair_mul 2 0).pair_mul 1 2).pair_mul 0 1

variable {x y z : Fock} {a b : ℂ} {k : ℕ}

/-- The lowest terms of two successive operations compose: if `x ≡ a y` modulo
`reverseDegree (k + 2)` and `annihilate s I c y ≡ b z` modulo `reverseDegree k`, then
`annihilate s I c x ≡ a b z` modulo `reverseDegree k`. -/
theorem annihilate_sub_smul (s : Bool) (I c : Fin 3)
    (hx : x - a • y ∈ reverseDegree (k + 2))
    (hy : annihilate s I c y - b • z ∈ reverseDegree k) :
    annihilate s I c x - (a * b) • z ∈ reverseDegree k := by
  have ht := annihilate_mem_reverseDegree s I c hx
  rw [map_sub, map_smul] at ht
  have hm := add_mem ht (Submodule.smul_of_tower_mem _ a hy)
  rwa [smul_sub, sub_add_sub_cancel, smul_smul] at hm

/-- The determinants `T_A`, `T_B` remove at most six reverse links: they map `reverseDegree (k + 6)`
to `reverseDegree k`. -/
theorem tripleAnnihilate_mem_reverseDegree (s : Bool) (h : x ∈ reverseDegree (k + 6)) :
    tripleAnnihilate s x ∈ reverseDegree k := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact sum_mem fun _ _ ↦ Submodule.smul_of_tower_mem _ _
    (annihilate_mem_reverseDegree _ _ _ (annihilate_mem_reverseDegree _ _ _
      (annihilate_mem_reverseDegree _ _ _ h)))

/-- **The lowest term of a determinant of annihilation operators** of species `s`: on
`N_10 ^ (d + 2) * N_21 ^ (e + 2) * N_02 ^ (f + 2) * p`, with `p` an eigenvector of the inverse
number operators of the legs, it is a nonzero multiple of
`N_10 ^ d * N_21 ^ e * N_02 ^ f * T_{!s} * N_01 N_12 N_20 * p`, modulo
`reverseDegree (d + e + f + 1)`. -/
theorem tripleAnnihilate_lead (s : Bool) (d e f : ℕ) (p : Fock)
    (hp : CommonScale (fun _ : Equiv.Perm (Fin 3) ↦ p)) :
    ∃ w : ℂ, w ≠ 0 ∧ tripleAnnihilate s (revProduct (d + 2) (e + 2) (f + 2) p) -
      w • revProduct d e f (triple (!s) * (forwardCycle * p)) ∈ reverseDegree (d + e + f + 1) := by
  obtain ⟨w₂, h₂, e₂⟩ := hp.annihilate_two s (fun τ ↦ τ 2) (d + 2) (e + 1) (f + 1)
  have h1 := (hp.pair_mul 0 1).var_mul (!s) 2 fun τ ↦ τ 2
  obtain ⟨w₁, h₁, e₁⟩ := h1.annihilate_one s (fun τ ↦ τ 1) (d + 1) e (f + 1)
  have h0 := (h1.pair_mul 2 0).var_mul (!s) 1 fun τ ↦ τ 1
  obtain ⟨w₀, h₀, e₀⟩ := h0.annihilate_zero s (fun τ ↦ τ 0) d e f
  rw [show d + 2 + (e + 1) + (f + 1) + 1 = d + e + f + 1 + 2 + 2 by omega] at e₂
  rw [show d + 1 + e + (f + 1) + 1 = d + e + f + 1 + 2 by omega] at e₁
  let w := w₂ * w₁ * w₀
  refine ⟨w, mul_ne_zero (mul_ne_zero h₂ h₁) h₀, ?_⟩
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    triple, revProduct, Finset.sum_mul, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum,
    mul_smul_comm]
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun τ _ ↦ ?_
  have he := annihilate_sub_smul s 0 (τ 0)
    (annihilate_sub_smul s 1 (τ 1) (e₂ τ) (e₁ τ)) (e₀ τ)
  have hs := Submodule.smul_of_tower_mem _ ((Equiv.Perm.sign τ : ℤ) : ℂ) he
  rw [smul_sub, smul_comm ((Equiv.Perm.sign τ : ℤ) : ℂ) (w₂ * w₁ * w₀)] at hs
  have perm (a b c : Fock) :
      a * (pair false 1 2 * (b * (pair false 2 0 * (c * (pair false 0 1 * p))))) =
        a * (b * c) * (forwardCycle * p) := by
    unfold forwardCycle
    ac_rfl
  rw [perm] at hs
  exact hs

end LGT.SU3Vertex

end
