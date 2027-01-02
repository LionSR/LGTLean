/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LinkGate
import LGTLean.Net.CommutingLayers

/-!
# The number of gates of a circuit with commuting layers

On the states of the links of the `L × L` torus a circuit of depth `d` with gates of side `s` is a
product of `d` layers, each a product of pairwise commuting unitary gates on squares of side `s`
(`LGT.Z2.IsCircuit`); the squares of one layer may overlap. The relation `UsesGates s d n U`
expresses that `U` is such a circuit with at most `n` gates in total. We show that layers of
commuting unitary matrices, each on a set of links of diameter at most `t`, give circuits with the
same numbers of layers and gates for every `s > 2t`.

## Main definitions

* `LGT.Z2.UsesGates`: a circuit with given depth and number of gates.
* `LGT.Z2.gateMatrix`: the matrix of a unitary operator, as a homomorphism.

## Main results

* `LGT.Z2.lift_layers`: from layers of matrices to a circuit.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields QuantumCircuit.UnitaryCircuit

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

/-- The operator `U` is a product of `d` layers, each a product of pairwise commuting gates on
squares of side `s`, with at most `n` gates in total. -/
def UsesGates (s d n : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) : Prop :=
  ∃ ls : List (List (𝓗 ≃ₗ[ℂ] 𝓗)), ls.length = d ∧ (ls.map List.length).sum ≤ n ∧
    (∀ l ∈ ls, (∀ G ∈ l, IsGate s G) ∧ l.Pairwise Commute) ∧ (ls.map List.prod).prod = U

/-- An operator with `UsesGates s d n U` is a circuit of depth `d` with gates of side `s`. -/
theorem UsesGates.isCircuit {U : 𝓗 ≃ₗ[ℂ] 𝓗} (h : UsesGates s d n U) : IsCircuit s d U := by
  obtain ⟨ls, rfl, -, h, rfl⟩ := h
  induction ls with
  | nil => exact .one
  | cons l ls ih =>
    obtain ⟨h1, h2⟩ := h l List.mem_cons_self
    exact .mul ⟨l, h1, h2, rfl⟩ (ih fun l' hl' ↦ h l' (List.mem_cons_of_mem l hl'))

/-- The matrix, in the basis of the link configurations, of an invertible operator on the states;
this is a homomorphism of monoids. -/
def gateMatrix (L : ℕ) [NeZero L] :
    (StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) ≃ₗ[ℂ]
      StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) →*
      Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ where
  toFun U := coordinateMatrix (linkEquiv L) U.toLinearMap
  map_one' := map_one (coordinateMatrix (linkEquiv L))
  map_mul' U V := map_mul (coordinateMatrix (linkEquiv L)) U.toLinearMap V.toLinearMap

/-- An invertible operator is determined by its matrix. -/
theorem gateMatrix_injective : Function.Injective (gateMatrix L) := by
  intro U V h
  have he : U.toLinearMap = V.toLinearMap := (coordinateMatrix (linkEquiv L)).injective h
  exact LinearEquiv.toLinearMap_injective he

private theorem lift_layer (hs : 2 * t < s) {l : List 𝓜}
    (h : CommutingLayer (linkBlocks L t) (fun _ ↦ ℤˣ) l) :
    ∃ r : List (𝓗 ≃ₗ[ℂ] 𝓗), r.map (gateMatrix L) = l ∧
      (∀ G ∈ r, IsGate s G) ∧ r.Pairwise Commute := by
  let f := fun A : {U // U ∈ l} ↦ linkGate A.val (h.2 A.val A.property).1
  have hr : (l.attach.map f).map (gateMatrix L) = l := by
    rw [List.map_map, show gateMatrix L ∘ f = Subtype.val from
      funext fun U ↦ linkGate_matrix (h.2 U.val U.property).1, List.attach_map_subtype_val]
  refine ⟨_, hr, ?_, ?_⟩
  · intro G hG
    obtain ⟨U, -, rfl⟩ := List.mem_map.1 hG
    exact linkGate_isGate hs (h.2 U.val U.property).1 (h.2 U.val U.property).2
  · have h1 := h.1
    rw [← hr, List.pairwise_map] at h1
    exact h1.imp fun {A B} hab ↦ gateMatrix_injective
      ((map_mul _ _ _).trans (hab.eq.trans (map_mul _ _ _).symm))

/-- Let `2t < s`. A product of layers of commuting unitary matrices, each supported on a set of
links of diameter at most `t`, is the matrix of a circuit with gates of side `s` and the same
numbers of layers and of gates. -/
theorem lift_layers (hs : 2 * t < s) (ls : List (List 𝓜))
    (h : ∀ l ∈ ls, CommutingLayer (linkBlocks L t) (fun _ ↦ ℤˣ) l) :
    ∃ U : 𝓗 ≃ₗ[ℂ] 𝓗, UsesGates s ls.length (ls.map List.length).sum U ∧
      gateMatrix L U = (ls.map List.prod).prod := by
  induction ls with
  | nil => exact ⟨1, ⟨[], rfl, le_rfl, by simp, rfl⟩, map_one _⟩
  | cons l ls ih =>
    obtain ⟨U, ⟨rs, hd, hn, hrt, rfl⟩, he⟩ := ih fun l' hl' ↦ h _ (List.mem_cons_of_mem l hl')
    obtain ⟨r, hr, hh⟩ := lift_layer hs (h l List.mem_cons_self)
    refine ⟨r.prod * (rs.map List.prod).prod, ⟨r :: rs, by simp [hd], ?_, ?_, rfl⟩, ?_⟩
    · have hh : r.length = l.length := by rw [← hr, List.length_map]
      simpa only [List.map_cons, List.sum_cons, hh] using Nat.add_le_add_left hn l.length
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | h'
      · exact hh
      exact hrt v h'
    · rw [map_mul, he, map_list_prod, hr]
      rfl

end LGT.Z2

end
