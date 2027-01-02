/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LinkWord

/-!
# The determinant creation operators on the naive kets

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. The operators `T_A†` and `T_B†` (`tripleCreate false`, `tripleCreate true`) are the
determinants of the irreducible creation operators of the two species. They act by

  `T_A† |x, y; t⟩ = |x, y; t + 1⟩`,
  `T_B† |x, y; t + 1⟩ = |x + 1, y; t⟩ + |x, y + 1; t⟩`.

The second identity holds because the product of the two determinants is, modulo the traces, the sum
of the products of links along the two circuits.

The file also gives the leg factors `p_i + q_i + 1` of the ket, where `p_i`, `q_i` are the numbers
of bosons of the two species on the leg `i`: they are `t + 1 + ∑_{k ≠ i} (x k + y k)`
(`factors x y t`).

## Main definitions

* `LGT.SU3Vertex.LoopChart.factors`: the three leg factors in terms of `x`, `y` and `t`.

## Main results

* `LGT.SU3Vertex.LoopChart.create_same`, `LGT.SU3Vertex.LoopChart.create_other`: the two identities.
* `LGT.SU3Vertex.LoopChart.legFactor_eq`: the leg factors of a ket.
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

/-- `T_A†` adds one unpaired determinant of species `a` to a naive ket. -/
theorem create_same :
    tripleCreate false (ket (triangle x y) false t) = ket (triangle x y) false (t + 1) := by
  apply eq_of_sub_mem (tripleCreate_mem_harmonic _ (ket_mem_harmonic _ _ _))
    (ket_mem_harmonic _ _ _)
  apply sub_mem_traceIdeal_trans (tripleCreate_sub_mem _ _)
  apply sub_mem_of_chart_eq (triple_mul_mem_succ (ket_pair x y t)) (ket_pair _ _ _)
  rw [map_mul, chart_triple, one_mul, chart_word, chart_word]

/-- `T_B† |x, y; t + 1⟩ = |x + 1, y; t⟩ + |x, y + 1; t⟩`: together with an unpaired determinant of
species `a` the operator `T_B†` adds a circuit of either orientation. -/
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

/-- A naive ket with `t` determinants of species `a` has the form `T_a ^ t * F(N)`, with `F` a
polynomial in nine variables whose restriction to zero diagonal variables is the monomial
`word x y`. -/
theorem harmonic_word :
    ∃ F, IsVertexPolynomial t (label (triangle x y) false t) F ∧
      pairFun false t F = ket (triangle x y) false t ∧ off F = word x y := by
  obtain ⟨F, hF⟩ := mem_pairFunctions.mp (ket_pair x y t)
  change pairFun false t F = _ at hF
  refine ⟨F, ?_, hF, ?_⟩
  · rw [IsVertexPolynomial, hF]
    exact ket_mem_harmonicFunctions _ _ _
  · rw [← chart_pairFun t, hF, chart_word]

/-- The leg factors `r_i = u + 1 + ∑_{k ≠ i} (x k + y k)`. For the numbers `x`, `y` of links
opposite each leg and `u` unpaired determinants this is the number of bosons on the leg `i` plus
one. -/
def factors {R : Type*} [Add R] [One R] (x y : Fin 3 → R) (u : R) : Fin 3 → R :=
  ![u + 1 + x 1 + x 2 + y 1 + y 2, u + 1 + x 2 + x 0 + y 2 + y 0,
    u + 1 + x 0 + x 1 + y 0 + y 1]

/-- The leg factors are symmetric in the two triples of link numbers. -/
theorem factors_symm {R : Type*} [CommRing R] (x y : Fin 3 → R) (u : R) :
    factors x y u = factors y x u := by
  funext i
  fin_cases i <;> simp [factors] <;> ring

/-- Adding a circuit raises each leg factor by two, like two unpaired determinants. -/
theorem factors_left {R : Type*} [CommRing R] (x y : Fin 3 → R) (u : R) :
    factors (x + 1) y u = factors x y (u + 2) := by
  funext i
  fin_cases i <;> simp [factors] <;> ring

theorem factors_right {R : Type*} [CommRing R] (x y : Fin 3 → R) (u : R) :
    factors x (y + 1) u = factors x y (u + 2) := by
  rw [factors_symm, factors_left, factors_symm]

/-- The leg factors of the ket with link numbers `x`, `y` and `t` unpaired determinants of species
`a`. -/
theorem legFactor_eq :
    legFactor (label (triangle x y) false t) = factors (counts x) (counts y) (t : ℂ) := by
  have he : ∀ i : Fin 3, Finset.univ.erase i = if i = 0 then {1, 2} else if i = 1 then {0, 2}
      else {0, 1} := by decide
  funext i
  fin_cases i <;> simp [legFactor, label, he, factors, triangle, quanta, counts] <;> ring

end LGT.SU3Vertex.LoopChart

end
