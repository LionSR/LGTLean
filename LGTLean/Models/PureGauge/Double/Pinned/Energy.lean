/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Weights

/-!
# Exact energy probabilities from the pin count

The formula applies to an arbitrary Borel window or indeed any
set of energies. One need never diagonalize the link Hamiltonian.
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

/-- **Energy measurement from the number of pins.** Every level
is specified by a single binomial coefficient and integer power.
The check Hamiltonian acts before the Gauss constraint. -/
theorem spectrum (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : S.Nonempty)
    (A : Set ℝ) [DecidablePred (· ∈ A)] :
    (q : ℝ) ^ S.card * ((spectralSubspace H₀ A).starProjectionMatrix * density G Λ S).trace.re =
      ∑ k ∈ range (S.card + 1) with ((k : ℕ) : ℝ) ∈ A, (ways q S.card k : ℝ) := by
  classical
  have h := checks G plaq
  obtain ⟨y⟩ := h.outcomes
  have he := (neutral hΛ hs y).levels (fun k ↦ if (k : ℝ) ∈ A then 1 else 0)
  rw [card_image_of_injective _ Sum.inl_injective] at he
  rw [hamiltonian_eq_count, spectral y.unit _ h.symmetric y.eigen A]
  simpa only [sum_filter, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one] using he

/-- A single defect is forbidden by neutrality. -/
theorem no_single (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : S.Nonempty) :
    ((spectralSubspace H₀ {1}).starProjectionMatrix * density G Λ S).trace.re = 0 := by
  classical
  apply mul_left_cancel₀ (pow_ne_zero S.card (by positivity : (q : ℝ) ≠ 0))
  rw [spectrum hΛ hs, mul_zero]
  refine sum_eq_zero fun k hk ↦ ?_
  have he : (k : ℝ) = 1 := (mem_filter.1 hk).2
  have hn : k = 1 := by exact_mod_cast he
  simp [hn, ways, pattern]

/-- For two or more pins the mean is independent of the pin locations. -/
theorem mean (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : 1 < S.card) :
    (toEuclideanLin.symm H₀ * density G Λ S).trace.re = S.card * (1 - (q : ℝ)⁻¹) := by
  classical
  obtain ⟨y⟩ := (checks G plaq).outcomes
  have hh := neutral hΛ (card_pos.1 (by omega : 0 < S.card)) y
  rw [y.mean hamiltonian_eq_count]
  have hd : (S.image (Sum.inl : V → V ⊕ P)).card = S.card :=
    card_image_of_injective _ Sum.inl_injective
  rw [hh.mean (hd.symm ▸ hs) (prob_total y.unit trace_density), hd]

end LGT.QuantumDouble.Pinned

end
