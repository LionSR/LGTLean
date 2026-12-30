/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChain
import LGTLean.Models.SU3Vertex.SwapSpecies

/-!
# Exchanging the two excess conventions

The species exchange preserves the Casimir on harmonic states and
reverses the chain. This lets one work with a single loop chart.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

theorem tripleCreate_comm {p : Fock} (hp : p ∈ harmonic) :
    tripleCreate false (tripleCreate true p) = tripleCreate true (tripleCreate false p) := by
  apply eq_of_sub_mem (tripleCreate_mem_harmonic _ (tripleCreate_mem_harmonic _ hp))
    (tripleCreate_mem_harmonic _ (tripleCreate_mem_harmonic _ hp))
  have hl := tripleCreate_sub_mem_of_sub_mem false (tripleCreate_sub_mem true p)
  have hr := tripleCreate_sub_mem_of_sub_mem true (tripleCreate_sub_mem false p)
  rw [mul_left_comm (triple false)] at hl
  simpa only [sub_sub_sub_cancel_right] using sub_mem hl hr

/-- Either leave the species alone or exchange them. -/
def exchange (s : Bool) : Module.End ℂ Fock :=
  if s then swapSpecies.toLinearMap else LinearMap.id

@[simp] theorem exchange_true (p : Fock) : exchange true p = swapSpecies p := rfl

@[simp] theorem exchange_false (p : Fock) : exchange false p = p := rfl

theorem exchange_twice (s : Bool) (p : Fock) : exchange s (exchange s p) = p := by
  cases s
  · rfl
  · change swapSpecies (swapSpecies p) = p
    have he : swapMode ∘ swapMode = id := by
      funext m
      obtain ⟨s,i,j⟩ := m
      simp [swapMode]
    rw [swapSpecies, rename_rename, he, rename_id_apply]

theorem exchange_harmonic (s : Bool) {p : Fock} (hp : p ∈ harmonic) : exchange s p ∈ harmonic := by
  cases s
  · exact hp
  · change swapSpecies p ∈ harmonic
    refine mem_harmonic.mpr fun i ↦ ?_
    rw [← swapSpecies_trace, mem_harmonic.mp hp, map_zero]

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

theorem exchange_casimir (s : Bool) {p : Fock} (hp : p ∈ harmonic) :
    exchange s (seventhCasimir p) = seventhCasimir (exchange s p) := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  rw [exchange_creation s (tripleAnnihilate_mem_harmonic _ (tripleAnnihilate_mem_harmonic _ hp))]
  cases s
  · simp only [exchange_false]
  · have hc := tripleAnnihilate_comm true (exchange_harmonic true hp)
    simp only [exchange_true, Bool.not_true] at hc
    simp only [exchange_true, swapSpecies_tripleAnnihilate, Bool.not_true, Bool.not_false, hc]

/-- Index of the ket in the original species convention. -/
def position (s : Bool) (n j : ℕ) := if s then n - j else j

theorem position_le (s : Bool) {n j : ℕ} (hj : j ≤ n) : position s n j ≤ n := by
  cases s <;> simp [position,hj]

theorem LoopChain.exchange_state (Q : LoopChain) (s : Bool) (n t : ℕ)
    {j : ℕ} (hj : j ≤ n) : exchange s (Q.state n t j) =
      chainKet s t ((Q.orient s).x 2) ((Q.orient s).x 0) ((Q.orient s).x 1)
        ((Q.orient s).y 2 + n) ((Q.orient s).y 0 + n) ((Q.orient s).y 1 + n) (position s n j) := by
  cases s
  · rw [exchange_false]
    simp only [orient,position,Bool.false_eq_true,ite_false]
    exact Q.state_eq n t hj
  · rw [exchange_true,state,triangle,swapSpecies_ket]
    simp only [rise,chainKet, Bool.not_false,position,orient,ite_true,reverse,Nat.add_sub_assoc
      (Nat.sub_le n j),Nat.sub_sub_self hj]

theorem LoopChain.exchange_mem (Q : LoopChain) (s : Bool) (n t : ℕ)
    {j : ℕ} (hj : j ≤ n) : exchange s (Q.state n t j) ∈ sector (Q.weight n t s) := by
  rw [Q.exchange_state _ _ _ hj]
  rw [weight,triangle]
  apply chainKet_mem_sector
  simp only [rise, (Q.orient s).length_eq]
  exact position_le s hj

end LGT.SU3Vertex.LoopChart

end
