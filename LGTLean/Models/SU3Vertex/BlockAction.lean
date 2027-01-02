/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# A five-term recurrence in the original Fock space

No harmonic projection or change of basis is needed to compute a
column. Formula `block_action` includes the ends of the chain. A missing
link contributes a zero count before any truncated subtraction is used.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

/-- The five terms in the naive basis. -/
def fiveKets :=
  let v := fun a b ↦ ket (triangle a b) false (height s t)
  (center s x y t : ℂ) • v x y +
    ((firstEntry s x y t : ℂ) • v (x - 1) (y + 1) -
      (secondSize x : ℂ) • v (x - 1 - 1) (y + 1 + 1)) +
    ((firstEntry s y x t : ℂ) • v (x + 1) (y - 1) -
      (secondSize y : ℂ) • v (x + 1 + 1) (y - 1 - 1))

theorem fiveKets_mem {S : Submodule ℂ Fock}
    (h : ∀ a b, ket (triangle a b) false (height s t) ∈ S) : fiveKets s x y t ∈ S :=
  add_mem (add_mem (S.smul_mem _ (h _ _))
    (sub_mem (S.smul_mem _ (h _ _)) (S.smul_mem _ (h _ _))))
    (sub_mem (S.smul_mem _ (h _ _)) (S.smul_mem _ (h _ _)))

theorem chart_smul (c : ℂ) (p : Fock) : chart (c • p) = C c * chart p := by
  rw [map_smul, smul_eq_C_mul]

theorem chart_fiveKets :
    chart (fiveKets s x y t) =
      five (center s x y t) (adjacent s x y t) (adjacent s y x t) (word x y) := by
  simp only [fiveKets, map_add, map_sub, chart_smul, chart_word, firstEntry, secondSize,
    map_mul, five, word_shift, word_shift_rev, shift_C, mul_assoc]

theorem block_pair :
    block s (ket (triangle x y) false (height s t)) ∈ pairFunctions false (height s t) := by
  cases s <;>
    simp only [height, Bool.false_eq_true, ite_true, ite_false, block, LinearMap.comp_apply]
  · rw [create_same, tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _)]
    exact tripleDeriv_mem_of_succ (ket_pair _ _ _)
  · rw [create_other, tripleAnnihilate_eq _
      (add_mem (ket_mem_harmonic _ _ _) (ket_mem_harmonic _ _ _))]
    exact tripleDeriv_mem_pairFunctions (s := false) (k := t)
      (add_mem (ket_pair _ _ _) (ket_pair _ _ _))

theorem block_harmonic {p : Fock} (hp : p ∈ harmonic) : block s p ∈ harmonic := by
  rw [block, LinearMap.comp_apply]
  exact tripleAnnihilate_mem_harmonic s (tripleCreate_mem_harmonic s hp)

/-- **Exact five-term factor of the seventh Casimir** of
arXiv:2407.19181v2, Eq. (67), after cycling both creators to the right.
Both species use the same five slots. This statement uses the chart
with excess on the first species. -/
theorem block_action :
    (denominator s x y t : ℂ) • block s (ket (triangle x y) false (height s t)) =
      fiveKets s x y t := by
  apply chart_injective ((pairFunctions false _).smul_mem _ (block_pair s x y t))
    (fiveKets_mem _ _ _ _ fun _ _ ↦ ket_pair _ _ _)
    (harmonic.smul_mem _ (block_harmonic _ (ket_mem_harmonic _ _ _)))
    (fiveKets_mem _ _ _ _ fun _ _ ↦ ket_mem_harmonic _ _ _)
  rw [chart_smul, block_chart, chart_fiveKets]

end LGT.SU3Vertex.LoopChart

end
