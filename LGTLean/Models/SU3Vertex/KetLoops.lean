/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LinkWord

/-!
# Both triple creators on the naive chain

In the chosen chart one creator adds to the excess. The other maps
a ket to the sum of its two lifts to the longer chain. These are
identities of harmonic states in the original Fock space.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (x y : Fin 3 → ℕ)
variable (t : ℕ)

theorem ket_pair (x y : Fin 3 → ℕ) (t : ℕ) :
    ket (triangle x y) false t ∈ pairFunctions false t :=
  (ket_mem_harmonicFunctions _ _ _).2.1

theorem create_same :
    tripleCreate false (ket (triangle x y) false t) = ket (triangle x y) false (t + 1) := by
  apply eq_of_sub_mem (tripleCreate_mem_harmonic _ (ket_mem_harmonic _ _ _))
    (ket_mem_harmonic _ _ _)
  apply sub_mem_traceIdeal_trans (tripleCreate_sub_mem _ _)
  apply sub_mem_of_chart_eq (triple_mul_mem_succ (ket_pair x y t)) (ket_pair _ _ _)
  rw [map_mul, chart_triple, one_mul, chart_word, chart_word]

theorem create_other :
    tripleCreate true (ket (triangle x y) false (t + 1)) =
      ket (triangle (x + 1) y) false t + ket (triangle x (y + 1)) false t := by
  apply eq_of_sub_mem (tripleCreate_mem_harmonic _ (ket_mem_harmonic _ _ _))
    (add_mem (ket_mem_harmonic _ _ _) (ket_mem_harmonic _ _ _))
  apply sub_mem_traceIdeal_trans (tripleCreate_sub_mem _ _)
  have hp : triple true * ket (triangle x y) false (t + 1) ∈ pairFunctions false t :=
    triple_mul_mem_pairFunctions (ket_pair x y (t + 1))
  apply sub_mem_of_chart_eq hp (add_mem (ket_pair _ _ _) (ket_pair _ _ _))
  rw [map_mul, chart_triple_other, boundaryDet_eq false, chart_word, map_add,
    chart_word, chart_word, word_add_left, word_add_right, add_mul, Bool.not_false]

theorem harmonic_word :
    ∃ F, IsVertexPolynomial t (label (triangle x y) false t) F ∧
      pairFun false t F = ket (triangle x y) false t ∧ off F = word x y := by
  obtain ⟨F, hF⟩ := mem_pairFunctions.mp (ket_pair x y t)
  change pairFun false t F = _ at hF
  refine ⟨F, ?_, hF, ?_⟩
  · rw [IsVertexPolynomial, hF]
    exact ket_mem_harmonicFunctions _ _ _
  · rw [← chart_pairFun t, hF, chart_word]

/-- Three leg factors from the link counts and the current excess. -/
def factors {R : Type*} [Add R] [One R] (x y : Fin 3 → R) (u : R) : Fin 3 → R :=
  ![u + 1 + x 1 + x 2 + y 1 + y 2, u + 1 + x 2 + x 0 + y 2 + y 0,
    u + 1 + x 0 + x 1 + y 0 + y 1]

theorem factors_symm {R : Type*} [CommRing R] (x y : Fin 3 → R) (u : R) :
    factors x y u = factors y x u := by
  funext i
  fin_cases i <;> simp [factors] <;> ring

theorem factors_left {R : Type*} [CommRing R] (x y : Fin 3 → R) (u : R) :
    factors (x + 1) y u = factors x y (u + 2) := by
  funext i
  fin_cases i <;> simp [factors] <;> ring

theorem factors_right {R : Type*} [CommRing R] (x y : Fin 3 → R) (u : R) :
    factors x (y + 1) u = factors x y (u + 2) := by
  rw [factors_symm, factors_left, factors_symm]

theorem legFactor_eq :
    legFactor (label (triangle x y) false t) = factors (counts x) (counts y) (t : ℂ) := by
  have he : ∀ i : Fin 3, Finset.univ.erase i = if i = 0 then {1, 2} else if i = 1 then {0, 2}
      else {0, 1} := by decide
  funext i
  fin_cases i <;> simp [legFactor, label, he, factors, triangle, quanta, counts] <;> ring

end LGT.SU3Vertex.LoopChart

end
