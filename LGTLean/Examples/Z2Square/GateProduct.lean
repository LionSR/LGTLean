/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CommutingLayers
import LGTLean.Gauge.Lattices.LevelCuts

/-!
# From square gates back to a circuit of bounded gate count

No disjointness condition is imposed. Serializing overlapping gates
preserves total work, which suffices for the count obstruction.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields ManyBody.SpectralFlow.Regional

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

private theorem cycle_pair (v : ZMod L) {i j : ℕ} (hi : i < s) (hj : j < s) :
    cycleDist (v + (i : ZMod L)) (v + (j : ZMod L)) ≤ s := by
  have h := natAbs_valMinAbs_intCast_le (L := L) ((i : ℤ) - j)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  rw [cycleDist, add_sub_add_left_eq_sub]
  omega

/-- Gates on precisely the squares of the commuting-layer model. Each cell
contains both links based at every site of the square. -/
def squareCells (L s : ℕ) [NeZero L] : QuantumCircuit.Geometry (TorusLink L L) where
  Cell := ZMod L × ZMod L
  cell v := by
    classical
    exact univ.filter (InSquare v s)
  cost _ := 1

theorem mem_squareCells (v : 𝒱) (e : ℰ) :
    e ∈ (squareCells L s).cell v ↔ InSquare v s e := by
  classical
  simp [squareCells]

theorem squareCells_diameter (L s : ℕ) [NeZero L] :
    CellDiameterLE (linkGeometry L) (squareCells L s) (2 * s) := by
  intro v x hx y hy
  obtain ⟨i, j, hi, hj, h1⟩ := (mem_squareCells _ _).1 hx
  obtain ⟨i', j', hi', hj', h2⟩ := (mem_squareCells _ _).1 hy
  change cycleDist x.1.1 y.1.1 + cycleDist x.1.2 y.1.2 ≤ 2 * s
  rw [h1, h2, two_mul]
  exact Nat.add_le_add (cycle_pair _ hi hi') (cycle_pair _ hj hj')

private theorem square_block (hs : 0 < s) (v : 𝒱) :
    ∃ b, ∀ e, InSquare v s e → e ∈ (linkBlocks L (2 * s)).cell b := by
  let R := (squareCells L s).cell v
  have hne : R.Nonempty := ⟨(v, false), (mem_squareCells _ _).2 (inSquare_self _ hs)⟩
  exact ⟨⟨R, hne, squareCells_diameter L s v⟩, fun e ↦ (mem_squareCells _ _).2⟩

theorem IsGate.gate_product {U : 𝓗 ≃ₗ[ℂ] 𝓗} (h : IsGate s U) (hs : 0 < s) :
    QuantumCircuit.IsGateProduct (X := fun _ ↦ ℤˣ) (linkBlocks L (2 * s)) 1
      (gateMatrix L U) := by
  obtain ⟨hu, v, hv, -⟩ := h
  obtain ⟨b, hb⟩ := square_block hs v
  have hU : gateMatrix L U ∈ unitaryGroup _ ℂ := by
    apply coordinateMatrix_unitary
    simpa only [stateInner_eq_dot, linkEquiv_apply, LinearEquiv.coe_toLinearMap] using hu
  exact QuantumCircuit.IsGateProduct.of_mem_supportedOperators (b := b)
    hU (coordinateMatrix_supported (S := {e | InSquare v s e}) hb hv)

theorem UsesGates.gate_product {U : 𝓗 ≃ₗ[ℂ] 𝓗} (h : UsesGates s d n U) (hs : 0 < s) :
    QuantumCircuit.IsGateProduct (X := fun _ ↦ ℤˣ) (linkBlocks L (2 * s)) n
      (gateMatrix L U) := by
  obtain ⟨ls, -, hn, h, rfl⟩ := h
  rw [map_list_prod, List.map_map]
  refine (QuantumCircuit.IsGateProduct.list_prod_map ls (gateMatrix L ∘ List.prod)
    List.length ?_).mono hn
  intro l hl
  rw [Function.comp_apply, map_list_prod]
  have h' : ∀ V ∈ l.map (gateMatrix L), QuantumCircuit.IsGateProduct
      (X := fun _ ↦ ℤˣ) (linkBlocks L (2 * s)) 1 V := by
    intro V hV
    obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hV
    exact ((h l hl).1 W hW).gate_product hs
  simpa only [List.length_map, mul_one] using QuantumCircuit.IsGateProduct.list_prod _ h'

end LGT.Z2

end
