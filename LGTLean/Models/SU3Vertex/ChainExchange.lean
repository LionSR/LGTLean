/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChain
import LGTLean.Models.SU3Vertex.SwapSpecies
import LGTLean.Net.Elementary

/-!
# The exchange of the species on the chain of a sector

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`. The sector `Q.weight n t true` has instead `t` unpaired determinants of
species `b`.

The exchange of the two species of bosons (`swapSpecies`) maps harmonic polynomials to harmonic
polynomials, reverses all links of a ket and changes the species of its unpaired determinants. On
harmonic polynomials it commutes with the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` and
with `T_B† T_A†`, because the operators `T_A†` and `T_B†` commute there. Hence every statement on
`C_T` for determinants of species `a` holds for species `b`. To treat both cases together,
`exchange s` is the identity for `s = false` and the exchange for `s = true`; it maps the chain of
the sector `Q.weight n t false` to the chain of the sector `Q.weight n t s`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.exchange`.

## Main results

* `LGT.SU3Vertex.LoopChart.exchange_casimir`: the exchange commutes with `C_T` on harmonic
  polynomials.
* `LGT.SU3Vertex.LoopChart.LoopChain.exchange_mem`: the image of the chain of a sector.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The operators `T_A†` and `T_B†` commute on harmonic polynomials. -/
theorem tripleCreate_comm {p : Fock} (hp : p ∈ harmonic) :
    tripleCreate false (tripleCreate true p) = tripleCreate true (tripleCreate false p) := by
  apply eq_of_sub_mem (tripleCreate_mem_harmonic _ (tripleCreate_mem_harmonic _ hp))
    (tripleCreate_mem_harmonic _ (tripleCreate_mem_harmonic _ hp))
  have hl := tripleCreate_sub_mem_of_sub_mem false (tripleCreate_sub_mem true p)
  have hr := tripleCreate_sub_mem_of_sub_mem true (tripleCreate_sub_mem false p)
  rw [mul_left_comm (triple false)] at hl
  simpa only [sub_sub_sub_cancel_right] using sub_mem hl hr

/-- The identity for `s = false`, and the exchange of the two species for `s = true`. -/
def exchange (s : Bool) : Module.End ℂ Fock :=
  if s then swapSpecies.toLinearMap else LinearMap.id

@[simp] theorem exchange_true (p : Fock) : exchange true p = swapSpecies p := rfl

@[simp] theorem exchange_false (p : Fock) : exchange false p = p := rfl

/-- The operator `exchange s` is an involution. -/
theorem exchange_twice (s : Bool) (p : Fock) : exchange s (exchange s p) = p := by
  cases s
  · rfl
  · change swapSpecies (swapSpecies p) = p
    have he : swapMode ∘ swapMode = id := by
      funext m
      obtain ⟨s, i, j⟩ := m
      simp [swapMode]
    rw [swapSpecies, rename_rename, he, rename_id_apply]

/-- The exchange of the species preserves the harmonic polynomials. -/
theorem exchange_harmonic (s : Bool) {p : Fock} (hp : p ∈ harmonic) : exchange s p ∈ harmonic := by
  cases s
  · exact hp
  · change swapSpecies p ∈ harmonic
    refine mem_harmonic.mpr fun i ↦ ?_
    rw [← swapSpecies_trace, mem_harmonic.mp hp, map_zero]

/-- The exchange of the species commutes with `T_B† T_A†` on harmonic polynomials. -/
theorem exchange_creation (s : Bool) {p : Fock} (hp : p ∈ harmonic) :
    exchange s (tripleCreate true (tripleCreate false p)) =
      tripleCreate true (tripleCreate false (exchange s p)) := by
  cases s
  · rfl
  · rw [exchange_true, exchange_true, swapSpecies_tripleCreate,
      swapSpecies_tripleCreate, Bool.not_true, Bool.not_false]
    apply tripleCreate_comm
    rw [← exchange_true]
    exact exchange_harmonic _ hp

/-- The exchange of the species commutes with the seventh Casimir operator on harmonic polynomials.
-/
theorem exchange_casimir (s : Bool) {p : Fock} (hp : p ∈ harmonic) :
    exchange s (seventhCasimir p) = seventhCasimir (exchange s p) := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  rw [exchange_creation s (tripleAnnihilate_mem_harmonic _ (tripleAnnihilate_mem_harmonic _ hp))]
  cases s
  · simp only [exchange_false]
  · have hc := tripleAnnihilate_comm true (exchange_harmonic true hp)
    simp only [exchange_true, Bool.not_true] at hc
    simp only [exchange_true, swapSpecies_tripleAnnihilate, Bool.not_true, Bool.not_false, hc]

theorem revIndex_le (s : Bool) {n j : ℕ} (hj : j ≤ n) : revIndex s n j ≤ n := by
  cases s <;> simp [revIndex, hj]

/-- The image of the `j`-th ket of the chain under `exchange s` is a ket with determinants of
species `s`. For `s = true` its index in the numbering `chainKet` is `n - j`. -/
theorem LoopChain.exchange_state (Q : LoopChain) (s : Bool) (n t : ℕ)
    {j : ℕ} (hj : j ≤ n) : exchange s (Q.state n t j) =
      chainKet s t ((Q.orient s).x 2) ((Q.orient s).x 0) ((Q.orient s).x 1)
        ((Q.orient s).y 2 + n) ((Q.orient s).y 0 + n) ((Q.orient s).y 1 + n) (revIndex s n j) := by
  cases s
  · rw [exchange_false]
    simp only [orient, revIndex, Bool.false_eq_true, ite_false]
    exact Q.state_eq n t hj
  · rw [exchange_true, state, triangle, swapSpecies_ket]
    simp only [rise, chainKet, Bool.not_false, revIndex, orient, ite_true, reverse,
      Nat.add_sub_assoc
      (Nat.sub_le n j), Nat.sub_sub_self hj]

/-- The operator `exchange s` maps the kets of the chain to the sector `Q.weight n t s`. -/
theorem LoopChain.exchange_mem (Q : LoopChain) (s : Bool) (n t : ℕ)
    {j : ℕ} (hj : j ≤ n) : exchange s (Q.state n t j) ∈ sector (Q.weight n t s) := by
  rw [Q.exchange_state _ _ _ hj]
  rw [weight, triangle]
  apply chainKet_mem_sector
  simp only [rise, (Q.orient s).length_eq]
  exact revIndex_le s hj

end LGT.SU3Vertex.LoopChart

end
