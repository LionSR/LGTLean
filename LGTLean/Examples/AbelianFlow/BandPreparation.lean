/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Examples.AbelianFlow.BandEncoder
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Preparation and decoding with certified resources

The preparation uses an arbitrary product input and one initial gate on
the two logical registers. All subsequent gates work for the whole band.
The adjoint of the common part uncomputes the encoding to the same precision.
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

/-- Unit-norm targets are prepared to vector error ε, with no loss of norm.
Both resource bounds refer to the same circuit on the original link spaces. -/
def PreparedWithin (x : 𝓚) (t d n : ℕ) (ε : ℝ) : Prop :=
  ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L t) (fun _ ↦ G),
    c.depth ≤ d ∧ c.gateCount ≤ n ∧ ∃ p : TorusLink L L → G → ℂ,
      let y := WithLp.toLp 2 (c.op *ᵥ fun u ↦ ∏ i, p i (u i))
      ‖y‖ = ‖x‖ ∧ ‖x - y‖ ≤ ε * ‖x‖

variable {z : TorusLink L L → G} {x : EuclideanSpace ℂ (TorusLink L L → G)}

theorem HasEncoder.reverse (hE : HasEncoder W z t d n ε) :
    ∃ U ∈ unitary (LinkMatrix G L),
      W.map (toEuclideanLin U) = LinearMap.range (input z) ∧
      ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L t) (fun _ ↦ G),
        c.depth ≤ d ∧ c.gateCount ≤ n ∧ ‖U - c.op‖ ≤ ε := by
  obtain ⟨U, hu, hm, c, hd, hn, he⟩ := hE
  refine ⟨star U, Unitary.star_mem hu, ?_, c.adjoint,
    c.depth_adjoint.trans_le hd, c.gateCount_adjoint.trans_le hn, ?_⟩
  · rw [← hm, ← Submodule.map_comp]
    have hi : (toEuclideanLin (star U)).comp (toEuclideanLin U) = LinearMap.id := by
      ext1 y
      rw [LinearMap.comp_apply, ← toEuclideanLin_mul_apply,
        Unitary.star_mul_self_of_mem hu, LinearMap.id_apply]
      exact WithLp.ofLp_injective 2 (one_mulVec _)
    rw [hi, Submodule.map_id]
  · rwa [op_adjoint, ← star_eq_conjTranspose, ← star_sub, norm_star]

theorem HasEncoder.prepare (hE : HasEncoder W z t d n ε) (hx : x ∈ W) :
    PreparedWithin x t (d + 1) (n + 1) ε := by
  obtain ⟨U, hu, hm, c, hd, hn, he⟩ := hE
  rw [← hm] at hx
  obtain ⟨y, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, -, hB, hB', p, hp⟩ := input_prepare z f t
  refine ⟨B.comp c, by rw [depth_comp]; omega, by rw [gateCount_comp]; omega, p, ?_⟩
  rw [op_comp, ← mulVec_mulVec, ← hp]
  change ‖toEuclideanLin c.op (input z f)‖ = _ ∧
    ‖toEuclideanLin U (input z f) - toEuclideanLin c.op (input z f)‖ ≤ _
  rw [norm_toEuclideanLin_of_unitary hu, norm_toEuclideanLin_of_unitary c.op_mem_unitaryGroup]
  have hs : toEuclideanLin (U - c.op) (input z f) =
      toEuclideanLin U (input z f) - toEuclideanLin c.op (input z f) := by rw [map_sub]; rfl
  rw [← hs]
  exact ⟨rfl, (Matrix.norm_toEuclideanLin_apply_le _ _).trans (mul_le_mul_of_nonneg_right he
    (norm_nonneg _))⟩

/-- **One extra gate to prepare any specified low state.** The comparison
radius can be chosen freely above the logarithmic precision threshold. -/
theorem HasDressedCode.prepare (hW : HasDressedCode W a b J h g M)
    (hx : x ∈ W) (hε : 0 < ε) (hr : dressingRadius (g / 4) M ε L ≤ r) :
    PreparedWithin x (44 * r) (4 * passes L r + 4) (encoderGates L r + 1) ε := by
  obtain ⟨z, hz⟩ := hW.encoder
  exact (hz ε hε r hr).prepare hx

omit [CommGroup G] in
theorem PreparedWithin.state (hp : PreparedWithin x t d n ε) :
    ∃ y : 𝓚, ‖y‖ = ‖x‖ ∧ ‖x - y‖ ≤ ε * ‖x‖ ∧
      ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L t) (fun _ ↦ G),
        c.depth ≤ d ∧ c.gateCount ≤ n ∧
          ∃ p : TorusLink L L → G → ℂ, y.ofLp = c.op *ᵥ fun u ↦ ∏ i, p i (u i) := by
  obtain ⟨c, hd, hn, p, hy, h⟩ := hp
  exact ⟨_, hy, h, c, hd, hn, p, rfl⟩

end LGT.AbelianFields

end
