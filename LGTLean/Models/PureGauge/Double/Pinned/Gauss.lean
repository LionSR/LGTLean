/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Probability
import LGTLean.Net.Syndrome.Support

/-!
# Which checks have support on the pinned state?

All faces and all the unpinned stars are clean. Prescribing any
additional set of clean stars simply releases the corresponding pins.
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
theorem off {j : V ⊕ P} (hj : j ∉ S.image sites) :
    Q j (state G Λ S) = state G Λ S := by
  rw [state, map_smul]
  congr 1
  rcases j with j | j
  · exact fixed fun h ↦ hj (mem_image_of_mem _ h)
  exact flat _

omit [Fintype V] in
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
/-- Regardless of the geometry and connectedness, the state is supported
in energies no greater than the number of pins. -/
theorem supported (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (plaq : P → Σ v : V, Λ.Path v v) (S : Finset V) :
    state G Λ S ∈ spectralSubspace (twoFieldHamiltonian Λ plaq 0 1 1 0) (Set.Iic (S.card : ℝ)) := by
  classical
  have h := (checks G plaq).spectral_support hamiltonian_eq_count
    (R := S.image (Sum.inl : V → V ⊕ P)) (fun _ hj ↦ off hj) norm_state
  rwa [card_image_of_injective _ Sum.inl_injective] at h

end LGT.QuantumDouble.Pinned

end
