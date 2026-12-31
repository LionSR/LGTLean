/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LogicalRegisters
import LGTLean.Examples.AbelianFlow.Dressing

/-!
# An ancilla-free encoder for the interacting band

The logical input is an arbitrary vector on two links at the same corner.
All other links start in fixed, normalized product factors. One common
unitary identifies this input space with the band. A single block circuit
approximates it on the entire system, in either direction.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality QuantumDouble.TreeRegisters FourierTree
open QuantumCircuit.UnitaryCircuit

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M ε e : ℝ} {r t d n : ℕ}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)
local notation "𝓘" => EuclideanSpace ℂ (RegionConfig (fun _ : TorusLink L L ↦ G) (controls L))

/-- Encoding from a specified pair of logical registers and fixed spectators.
The norm is on the full Hilbert space. -/
def HasEncoder (W : Submodule ℂ 𝓚) (z : TorusLink L L → G) (t d n : ℕ) (ε : ℝ) : Prop :=
  ∃ U ∈ unitary (LinkMatrix G L), (LinearMap.range (input z)).map (toEuclideanLin U) = W ∧
    ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L t) (fun _ ↦ G),
      c.depth ≤ d ∧ c.gateCount ≤ n ∧ ‖U - c.op‖ ≤ ε

private theorem encode_onto {U : LinkMatrix G L} (hu : U ∈ unitary (LinkMatrix G L))
    (hd : Module.finrank ℂ W = Fintype.card G ^ 2) (z : TorusLink L L → G)
    (h : ∀ f, toEuclideanLin U (input z f) ∈ W) :
    (LinearMap.range (input z)).map (toEuclideanLin U) = W := by
  let A := (toEuclideanLin U).comp (input z)
  have hi : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun f hf ↦ norm_eq_zero.1 ?_
    rw [← input_norm z, ← norm_toEuclideanLin_of_unitary hu,
        show toEuclideanLin U (input z f) = 0 from hf, norm_zero]
  rw [← LinearMap.range_comp]
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact h f
  · rw [LinearMap.finrank_range_of_inj hi, dim_input, hd]

/-- Number of tiles across the lattice. A diameter budget of 44r permits
tree tiles of width 22r - 1. -/
def passes (L r : ℕ) := chunks L (22 * r - 1)

/-- Gates for the common encoder. The two-site input may itself be prepared
from a product state with one extra gate. -/
def encoderGates (L r : ℕ) := 2 * passes L r ^ 2 + 3 * passes L r + dressingGates L r

theorem HasDressing.encoder
    (hD : HasDressing (groundSpace (twoFieldMatrix G L 0 b J 0) e) W r ε)
    (hd : Module.finrank ℂ W = Fintype.card G ^ 2) (hr : 1 ≤ r)
    {z : TorusLink L L → G} (hz : energy (fun _ ↦ b) (fun _ ↦ J) z = e) :
    HasEncoder W z (44 * r) (4 * passes L r + 3) (encoderGates L r) ε := by
  obtain ⟨U, hu, hm, c, hc, hg, he⟩ := hD
  obtain ⟨D, hD, hn, hdec⟩ := QuantumDouble.TreeRegisters.exists_decoder L G
    (r := 22 * r - 1) (t := 44 * r) (by omega) (by omega)
  have hv : D.opᴴ ∈ unitary (LinkMatrix G L) := Unitary.star_mem D.op_mem_unitaryGroup
  have hU := mul_mem hu hv
  refine ⟨_, hU, encode_onto hU hd z ?_, D.adjoint.comp c, ?_, ?_, ?_⟩
  · intro f
    have h0 := input_energy hdec z (fun _ ↦ b) (fun _ ↦ J) f
    rw [weighted_const, hz] at h0
    rw [← hm, toEuclideanLin_mul_apply]
    exact Submodule.mem_map_of_mem h0
  · rw [depth_comp, depth_adjoint]
    exact Nat.add_le_add hD hc
  · rw [gateCount_comp, gateCount_adjoint]
    exact Nat.add_le_add hn hg
  · rw [op_comp, op_adjoint, ← Matrix.sub_mul, CStarRing.norm_mul_mem_unitary _ hv]
    exact he

/-- **The interacting encoder.** The product factors can be fixed once and
for all precisions. The approximate circuit and the exact identification of
logical coordinates with the band may depend on the requested scale. -/
theorem HasDressedCode.encoder (hW : HasDressedCode W a b J h g M) :
    ∃ z : TorusLink L L → G, ∀ ε : ℝ, 0 < ε → ∀ r ≥ dressingRadius (g / 4) M ε L,
      HasEncoder W z (44 * r) (4 * passes L r + 3) (encoderGates L r) ε := by
  obtain ⟨e, -, ⟨x, hx, hn⟩, hd⟩ := hW.dressing
  obtain ⟨z, hz⟩ := (uniform_labels b J).exists_label hx
    (norm_ne_zero_iff.1 (hn.trans_ne one_ne_zero))
  exact ⟨z, fun ε hε r hr ↦ (hd ε hε r hr).encoder hW.dimension
    ((dressingRadius_pos ..).trans hr) hz⟩

end LGT.AbelianFields

end
