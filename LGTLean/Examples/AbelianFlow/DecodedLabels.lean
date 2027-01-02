/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedCharge

/-!
# Fluxes, charges and windings as independent labels

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Fix the spanning tree `squareTorusTreeLinks` of the torus, with root `0`: the horizontal
links except those based in the column `L - 1`, and the vertical links of the column `0` except the
last one. The map `decode` is a bijective change of variables on configurations. It stores the gauge
transformation to tree gauge on the links of the tree, and the remaining variables on the other
links; the two links based at the corner `(-1, -1)` (`controls L`) store the two windings. With
`magnetic z v ∈ G` the flux at the plaquette `v` and `electric z v` the charge at the vertex `v`, a
character of `G`, both determined by the label `z`, and with the two values `pair z` at the corner
links, the map

    z ↦ (magnetic z, electric z, pair z)

is a bijection from the configurations onto the triples of a family of fluxes with product one, a
family of charges with product one, and an element of `G × G`. In particular every allowed pair of
fluxes and charges belongs to exactly `|G| ^ 2` labels `z`. The case `L = 1` is included.

## Main definitions

* `LGT.AbelianFields.FourierTree.Neutral`: families with product one.
* `LGT.AbelianFields.FourierTree.labels`, `LGT.AbelianFields.FourierTree.labelEquiv`: the map and
  the bijection.

## Main results

* `LGT.AbelianFields.FourierTree.fields_eq_iff`: fluxes and charges determine `z` outside the
  corner.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

/-- The families of elements of a commutative group `A`, indexed by a finite set, with product
one. -/
abbrev Neutral (I A : Type) [Fintype I] [CommGroup A] := {f : I → A // ∏ i, f i = 1}

omit [DecidableEq G] in
/-- Two configurations have the same fluxes and the same charges if and only if they agree on all
links except the two at the corner. -/
theorem fields_eq_iff (z w : 𝒲) :
    magnetic z = magnetic w ∧ electric z = electric w ↔
      ∀ e ∈ (controls L)ᶜ, z e = w e := by
  rw [magnetic_eq_iff, electric_eq_iff]
  constructor
  · rintro ⟨hm, he⟩ e h
    by_cases ht : e ∈ squareTorusTreeLinks
    · exact he _ ht
    · exact hm _ h ht
  · exact fun h ↦ ⟨fun e hc _ ↦ h e hc,
      fun e ht ↦ h e (mem_compl.2 fun h ↦ controls_not_tree h ht)⟩

omit [CommGroup G] [Fintype G] [DecidableEq G] [NeZero L] in
/-- The values at the corner links agree for two configurations if and only if the configurations
agree on these links. -/
theorem pair_eq_iff (z w : 𝒲) : pair z = pair w ↔ ∀ e ∈ controls L, z e = w e := by
  constructor
  · intro h e he
    rw [mem_controls.1 he]
    cases e.2
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · exact fun h ↦ Prod.ext (h _ (mem_insert_self ..))
      (h _ (mem_insert_of_mem (mem_singleton_self _)))

/-- The fluxes, the charges and the two corner values of a configuration. -/
def labels (z : 𝒲) : Neutral 𝒱 G × Neutral 𝒱 (Dual G) × G × G :=
  (⟨magnetic z, magnetic_neutral z⟩, ⟨electric z, electric_neutral z⟩, pair z)

omit [DecidableEq G] in
theorem labels_injective : Function.Injective (labels (L := L) (G := G)) := by
  intro z w h
  have hf : magnetic z = magnetic w ∧ electric z = electric w :=
    ⟨congrArg (fun i ↦ i.1.val) h, congrArg (fun i ↦ i.2.1.val) h⟩
  have hp : pair z = pair w := congrArg (fun i ↦ i.2.2) h
  funext e
  by_cases he : e ∈ controls L
  · exact (pair_eq_iff _ _).1 hp e he
  · exact (fields_eq_iff _ _).1 hf e (mem_compl.2 he)

omit [DecidableEq G] in
theorem labels_surjective : Function.Surjective (labels (L := L) (G := G)) := by
  classical
  rintro ⟨s, q, i⟩
  obtain ⟨w, hw⟩ := magnetic_surjective s.property
  let z : 𝒲 := fun e ↦
    if e ∈ controls L then pins L i e else
    if e ∈ squareTorusTreeLinks then letter.symm (q.val ((squareTorus L).dst e)) else w e
  have hm : magnetic z = magnetic w := by
    refine (magnetic_eq_iff _ _).2 fun e he ht ↦ ?_
    simp [z, mem_compl.1 he, ht]
  have he : electric z = q.val := by
    refine neutral_ext (electric_neutral z) q.property 0 fun v hv ↦ ?_
    have hn : parent v ∉ controls L := fun h ↦ controls_not_tree h (parent_mem hv)
    rw [electric, ite_eq_right hv]
    dsimp only [z]
    rw [ite_eq_right hn, ite_eq_left (parent_mem hv), Equiv.apply_symm_apply]
    exact congrArg q.val (parent_dst v)
  have hp : pair z = pair (pins L i) :=
    (pair_eq_iff _ _).2 fun _ h ↦ ite_eq_left h
  exact ⟨z, Prod.ext (Subtype.ext (hm.trans hw))
    (Prod.ext (Subtype.ext he) (hp.trans (pair_pins i)))⟩

/-- **The labels are free except for the two product constraints.** The bijection between
configurations and triples of fluxes with product one, charges with product one, and two group
elements. -/
def labelEquiv : (𝒲) ≃ Neutral 𝒱 G × Neutral 𝒱 (Dual G) × G × G :=
  Equiv.ofBijective labels ⟨labels_injective, labels_surjective⟩

end LGT.AbelianFields.FourierTree

end
