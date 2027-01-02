/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Weights

/-!
# The distribution of the energy in a pinned state

Let `Λ` be a lattice with finitely many vertices and links in which any two vertices are joined by a
path, and `G` a finite group of order `q`. For a set `S` of vertices, the pins, `Pinned.state G Λ S`
is the normalized uniform superposition of the configurations that arise from the constant `1` by a
gauge transformation equal to `1` on `S`, and `Pinned.density G Λ S` the projection onto it. The
Hamiltonian `twoFieldHamiltonian Λ plaq 0 1 1 0` counts violated constraints: it is the sum of
`1 - Q_p` over the plaquettes, a finite family `plaq` of arbitrary closed paths, `Q_p` the
projection onto trivial holonomy, and of `1 - R_v` over the vertices, `R_v` the average over the
gauge transformations at `v`. It acts on all functions of the configurations, without a constraint
of gauge invariance.

For a nonempty set `S` of `n` pins the energy of the state is `k` with the probability

    q ^ (-n) * C(n, k) * ((q - 1) ^ k + (-1) ^ k (q - 1)),   0 ≤ k ≤ n,

where the product of the binomial coefficient and the bracket is `ManyBody.Syndrome.ways q n k`. In
particular the energy `1` does not occur, and for `n ≥ 2` the mean energy is `n (1 - 1 / q)`.
Neither depends on the positions of the pins.

The formulas follow from the joint distribution of the violated constraints,
`LGT.QuantumDouble.Pinned.neutral`.

## Main results

* `LGT.QuantumDouble.Pinned.spectrum`: the weight in the spectral subspace of any set of energies.
* `LGT.QuantumDouble.Pinned.no_single`: the energy `1` has probability zero.
* `LGT.QuantumDouble.Pinned.mean`: the mean energy.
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

/-- **The distribution of the energy.** Let any two vertices be joined by a path, and let `S` be
nonempty. For every set `A` of real numbers, `|G| ^ |S|` times the weight of the state with the pins
`S` in the spectral subspace of the energies in `A` is the sum of `ways |G| |S| k` over the integers
`0 ≤ k ≤ |S|` in `A`. -/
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

/-- If any two vertices are joined by a path and `S` is nonempty, then the state with the pins
`S` has weight zero at the energy `1`. -/
theorem no_single (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : S.Nonempty) :
    ((spectralSubspace H₀ {1}).starProjectionMatrix * density G Λ S).trace.re = 0 := by
  classical
  apply mul_left_cancel₀ (pow_ne_zero S.card (by positivity : (q : ℝ) ≠ 0))
  rw [spectrum hΛ hs, mul_zero]
  refine sum_eq_zero fun k hk ↦ ?_
  have he : (k : ℝ) = 1 := (mem_filter.1 hk).2
  have hn : k = 1 := by exact_mod_cast he
  simp [hn, ways, pattern]

/-- If any two vertices are joined by a path and `S` has at least two elements, then the mean
energy of the state with the pins `S` is `|S| (1 - 1 / |G|)`. -/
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
