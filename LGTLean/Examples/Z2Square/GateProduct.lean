/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CommutingLayers
import LGTLean.Gauge.Lattices.LevelCuts

/-!
# Circuits with commuting layers as products of a bounded number of gates

On the links of the `L × L` torus, a circuit with layers of commuting gates on squares of side
`s > 0` and at most `n` gates in total (`LGT.Z2.UsesGates`) is a product of at most `n` unitary
matrices, each supported on a set of links of diameter at most `2s` in the `ℓ¹` distance of the
torus. The gates of one layer may overlap. In this form the lower bounds on the number of gates of
the general theory apply, which do not use the depth.

## Main definitions

* `LGT.Z2.squareCells`: the squares of side `s` as the sets on which gates act.

## Main results

* `LGT.Z2.squareCells_diameter`, `LGT.Z2.UsesGates.gate_product`.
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

/-- The circuit geometry whose gates act on the squares of side `s`, each of cost one. A square
consists of the two links starting at each of its vertices. -/
def squareCells (L s : ℕ) [NeZero L] : QuantumCircuit.Geometry (TorusLink L L) where
  Cell := ZMod L × ZMod L
  cell v := by
    classical
    exact univ.filter (InSquare v s)
  cost _ := 1

/-- A link belongs to the cell of `v` if and only if it lies in the square with the corner `v` and
the side `s`. -/
theorem mem_squareCells (v : 𝒱) (e : ℰ) :
    e ∈ (squareCells L s).cell v ↔ InSquare v s e := by
  classical
  simp [squareCells]

/-- The links of a square of side `s` have distance at most `2s` from each other. -/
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

/-- A gate on a square of side `s > 0` is one unitary matrix supported on a set of links of
diameter at most `2s`. -/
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

/-- A circuit with at most `n` gates on squares of side `s > 0` is a product of at most `n`
unitary matrices, each supported on a set of links of diameter at most `2s`. -/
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
