/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingAnnihilation

/-!
# The extreme coefficient of a determinant of annihilations

The three contractions close up to a forward cycle, and the alternating sum
gives the determinant of the opposite species. We keep just this term modulo
the next power of the reverse-link ideal. See arXiv:2407.19181v2, Eq. (67).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The three oriented links in the forward cycle. -/
def forwardCycle : Fock := pair false 0 1 * (pair false 1 2 * pair false 2 0)

theorem CommonScale.cycle_mul {α : Type*} {p : α → Fock} (h : CommonScale p) :
    CommonScale (fun i ↦ forwardCycle * p i) := by
  simpa only [forwardCycle, mul_assoc] using ((h.pair_mul 2 0).pair_mul 1 2).pair_mul 0 1

variable {x y z : Fock} {a b : ℂ} {k : ℕ}

theorem annihilate_sub_smul (s : Bool) (I c : Fin 3)
    (hx : x - a • y ∈ reverseDegree (k + 2))
    (hy : annihilate s I c y - b • z ∈ reverseDegree k) :
    annihilate s I c x - (a * b) • z ∈ reverseDegree k := by
  have ht := annihilate_mem_reverseDegree s I c hx
  rw [map_sub, map_smul] at ht
  have hm := add_mem ht (Submodule.smul_of_tower_mem _ a hy)
  rwa [smul_sub, sub_add_sub_cancel, smul_smul] at hm

theorem tripleAnnihilate_mem_reverseDegree (s : Bool) (h : x ∈ reverseDegree (k + 6)) :
    tripleAnnihilate s x ∈ reverseDegree k := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact sum_mem fun _ _ ↦ Submodule.smul_of_tower_mem _ _
    (annihilate_mem_reverseDegree _ _ _ (annihilate_mem_reverseDegree _ _ _
      (annihilate_mem_reverseDegree _ _ _ h)))

/-- Six lost reverse factors force all three traces to act on pairs.
The replacement is a forward cycle times the opposite determinant. -/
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
