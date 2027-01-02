/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Energy

/-!
# Pinned states below a given energy

Let `Λ` be a lattice with finitely many vertices and links, and `G` a finite group. For a set `S` of
vertices, the pins, `Pinned.state G Λ S` is the normalized uniform superposition of the
configurations that arise from the constant `1` by a gauge transformation equal to `1` on `S`, and
`Pinned.density G Λ S` the projection onto it. The Hamiltonian `twoFieldHamiltonian Λ plaq 0 1 1 0`
counts violated constraints: it is the sum of `1 - Q_p` over the plaquettes, a finite family `plaq`
of arbitrary closed paths, `Q_p` the projection onto trivial holonomy, and of `1 - R_v` over the
vertices, `R_v` the average over the gauge transformations at `v`.

With at most one pin the state is the same as without pins, and has energy zero. So the state lies
in the spectral subspace of energies at most `k` if `|S| ≤ 1` or `|S| ≤ k`. If any two vertices are
joined by a path, its mean energy is `0` for `|S| ≤ 1` and `|S| (1 - 1 / |G|)` otherwise.

## Main results

* `LGT.QuantumDouble.Pinned.last`: states with at most one pin.
* `LGT.QuantumDouble.Pinned.cutoff`: the spectral subspace.
* `LGT.QuantumDouble.Pinned.expectation`: the mean energy for every number of pins.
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
/-- The state with at most one pin is the state without pins. -/
theorem last (h : S.card ≤ 1) : state G Λ S = state G Λ ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | he
  · rfl
  obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm h (card_pos.2 he))
  rw [state, wave_singleton, state]

/-- If `|S| ≤ 1` or `|S| ≤ k`, then the state with the pins `S` lies in the spectral subspace of
energies at most `k`. -/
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

/-- The state with at most one pin has mean energy `0`. -/
theorem zero_energy (hs : S.card ≤ 1) :
    (toEuclideanLin.symm H₀ * density G Λ S).trace.re = 0 := by
  classical
  have he (j : V ⊕ P) : (1 - check G plaq j) (state G Λ ∅) = 0 := by
    rw [LinearMap.sub_apply, one_apply_eq_self, off (by simp), sub_self]
  rw [density, pure_expectation, last hs, hamiltonian_eq_count, Syndrome.count,
    LinearMap.sum_apply, sum_eq_zero (fun j _ ↦ he j), inner_zero_right, Complex.zero_re]

/-- If any two vertices are joined by a path, then the mean energy of the state with the pins
`S` is `0` for `|S| ≤ 1`, and `|S| (1 - 1 / |G|)` otherwise. -/
theorem expectation (hΛ : ∀ i j, Nonempty (Λ.Path i j)) :
    (toEuclideanLin.symm H₀ * density G Λ S).trace.re =
      if S.card ≤ 1 then 0 else S.card * (1 - (q : ℝ)⁻¹) := by
  split
  · exact zero_energy ‹_›
  exact mean hΛ (by omega)

end LGT.QuantumDouble.Pinned

end
