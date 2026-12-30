/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Energy

/-!
# The transition to a single pinned vertex

As soon as only one pin remains the whole state has energy zero.
-/

open Matrix Finset LGT.GroupElement ManyBody ManyBody.Syndrome
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}
variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [Fintype G] [DecidableEq G] {z : EuclideanSpace ℂ (E → G)}
  {W : Submodule ℂ (EuclideanSpace ℂ (E → G))}

local notation "ℋ" => EuclideanSpace ℂ (E → G)
local notation "q" => Fintype.card G

variable [Fintype P]

local notation "H₀" => twoFieldHamiltonian (G := G) Λ plaq 0 1 1 0

omit [DecidableEq V] [Fintype V] [DecidableEq G] in
theorem last (h : S.card ≤ 1) : state G Λ S = state G Λ ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | he
  · rfl
  obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm h (card_pos.2 he))
  rw [state, wave_singleton, state]

theorem cutoff {k : ℕ} (hs : S.card ≤ 1 ∨ S.card ≤ k) :
    state G Λ S ∈ spectralSubspace H₀ (Set.Iic (k : ℝ)) := by
  have lift (D : Finset V) (hd : D.card ≤ k) :
      state G Λ D ∈ spectralSubspace H₀ (Set.Iic (k : ℝ)) := by
    have hl : spectralSubspace H₀ (Set.Iic (D.card : ℝ)) ≤
        spectralSubspace H₀ (Set.Iic (k : ℝ)) :=
      iSup₂_le fun _ he ↦ eigenspace_le_spectralSubspace
        (Set.Iic_subset_Iic.mpr (Nat.cast_le.2 hd) he)
    exact hl (supported G plaq D)
  rcases hs with hs | hs
  · rw [last hs]
    exact lift ∅ (Nat.zero_le _)
  exact lift S hs

theorem zero_energy (hs : S.card ≤ 1) :
    (toEuclideanLin.symm H₀ * density G Λ S).trace.re = 0 := by
  classical
  have he (j : V ⊕ P) : (1 - check G plaq j) (state G Λ ∅) = 0 := by
    rw [LinearMap.sub_apply, one_apply_eq_self, off (by simp), sub_self]
  rw [density, pure_expectation, last hs, hamiltonian_eq_count, Syndrome.count,
    LinearMap.sum_apply, sum_eq_zero (fun j _ ↦ he j), inner_zero_right, Complex.zero_re]

theorem expectation (hΛ : ∀ i j, Nonempty (Λ.Path i j)) :
    (toEuclideanLin.symm H₀ * density G Λ S).trace.re =
      if S.card ≤ 1 then 0 else S.card * (1 - (q : ℝ)⁻¹) := by
  split
  · exact zero_energy ‹_›
  exact mean hΛ (by omega)

end LGT.QuantumDouble.Pinned

end
