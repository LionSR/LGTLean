/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Probability
import LGTLean.Net.Syndrome.Support

/-!
# The constraints that are violated by a pinned state

Let `Λ` be a lattice with finitely many vertices and links, and `G` a finite group. For a set `S` of
vertices, the pins, `Pinned.state G Λ S` is the normalized uniform superposition of the
configurations that arise from the constant `1` by a gauge transformation equal to `1` on `S`, and
`Pinned.density G Λ S` the projection onto it.

The checks of the quantum double, `LGT.QuantumDouble.check`, are commuting projections: for each
vertex the average over the gauge transformations there, and for each plaquette the projection onto
trivial holonomy. The plaquettes are any family `plaq` of closed paths. The pinned state is fixed by
all checks except possibly those at the vertices of `S`. The Hamiltonian
`twoFieldHamiltonian Λ plaq 0 1 1 0` counts violated constraints: it is the sum of `1 - Q_p` over
the plaquettes, `Q_p` the projection onto trivial holonomy, and of `1 - R_v` over the vertices,
`R_v` the average over the gauge transformations at `v`. Therefore the state lies in the spectral
subspace of energies at most `|S|`.

If any two vertices are joined by a path, then for `T ⊆ S` the probability that the checks at all
vertices of `T` are satisfied is `|G| ^ (-|T|)` for `T ≠ S`, and `|G| ^ (-(|S| - 1))` for
`T = S ≠ ∅`.

## Main results

* `LGT.QuantumDouble.Pinned.off`: the checks that fix the state.
* `LGT.QuantumDouble.Pinned.joint`: the probability that the checks in `T` are satisfied.
* `LGT.QuantumDouble.Pinned.supported`: the bound on the energy.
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

variable [DecidableEq P]

local notation "Q" => (check G plaq)
local notation "sites" => (Sum.inl : V → V ⊕ P)

omit [Fintype V] in
/-- The state with the pins `S` is fixed by the checks at all plaquettes and at all vertices outside
`S`. -/
theorem off {j : V ⊕ P} (hj : j ∉ S.image sites) :
    Q j (state G Λ S) = state G Λ S := by
  rw [state, map_smul]
  congr 1
  rcases j with j | j
  · exact fixed fun h ↦ hj (mem_image_of_mem _ h)
  exact flat _

omit [Fintype V] in
/-- Let any two vertices be joined by a path, and `T ⊆ S`. The weight of the state with the pins
`S` in the space of the vectors that satisfy the checks at all vertices of `T` is
`|G| ^ (-debit (S \ T) T)`. -/
theorem joint [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (h : T ⊆ S) :
    ((clean Q (T.image sites)).starProjectionMatrix * density G Λ S).trace.re =
      (q : ℝ)⁻¹ ^ debit (S \ T) T := by
  have he : T ∪ S \ T = S := by rw [union_sdiff_self_eq_union, union_eq_right.2 h]
  let W := clean Q (T.image sites)
  have hw : wave G Λ (S \ T) ∈ W := by
    refine mem_clean.2 ?_
    intro j hj
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
    exact fixed fun hh ↦ (mem_sdiff.1 hh).2 hv
  have hh : ∀ v ∈ T, ∀ z ∈ W, vertexAverage Λ v z = z :=
    fun v hv _ hz ↦ mem_clean.1 hz _ (mem_image_of_mem sites hv)
  have ha := probability hΛ disjoint_sdiff hh hw
  rw [he] at ha
  exact ha

variable [Fintype P]

omit [DecidableEq P] in
/-- The state with the pins `S` lies in the spectral subspace of energies at most `|S|` of the
Hamiltonian that counts the violated checks. The lattice need not be connected. -/
theorem supported (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (plaq : P → Σ v : V, Λ.Path v v) (S : Finset V) :
    state G Λ S ∈ spectralSubspace (twoFieldHamiltonian Λ plaq 0 1 1 0) (Set.Iic (S.card : ℝ)) := by
  classical
  have h := (checks G plaq).spectral_support hamiltonian_eq_count
    (R := S.image (Sum.inl : V → V ⊕ P)) (fun _ hj ↦ off hj) norm_state
  rwa [card_image_of_injective _ Sum.inl_injective] at h

end LGT.QuantumDouble.Pinned

end
