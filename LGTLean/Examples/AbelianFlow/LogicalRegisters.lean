/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Diagonalization
import LGTLean.Net.RegisterInitialization

/-!
# Exact coherent encoding into each joint eigenspace

The input varies on the two colocated corner registers. All other sites
are set to a fixed product state, regardless of the logical superposition.
The adjoint decoder maps this space isometrically into the joint eigenspace
of the assigned electric and magnetic labels.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible ManyBody.Registers
open QuantumCircuit.UnitaryCircuit
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)
local notation "𝓘" => EuclideanSpace ℂ (RegionConfig (fun _ : TorusLink L L ↦ G) (controls L))

/-- Prepare all spectators as fixed, independently normalized columns of the
initial transform. The two corner links carry the entire variable input. -/
def input (z : 𝒲) : 𝓘 →ₗ[ℂ] 𝓚 :=
  (toEuclideanLin initial).comp (pin (X := fun _ : ℰ ↦ G) (controls L) z)

theorem input_norm (z : 𝒲) (f : 𝓘) : ‖input z f‖ = ‖f‖ := by
  rw [input, LinearMap.comp_apply, norm_toEuclideanLin_of_unitary initial_unitary, pin_norm]

theorem input_injective (z : 𝒲) : Function.Injective (input z) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ norm_eq_zero.1 ?_
  rw [← input_norm z, hf, norm_zero]

theorem input_product (z : 𝒲) (f : 𝓘) :
    (input z f).ofLp =
      attach (X := fun _ : ℰ ↦ G) (controls L) (fun i x ↦ site i x (z i)) f.ofLp := by
  exact pin_product z f site fun i hi ↦ ite_eq_right (controls_not_tree hi)

theorem input_prepare (z : 𝒲) (f : 𝓘) (t : ℕ) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.IsIn (controls L) ∧ c.depth ≤ 1 ∧ c.gateCount ≤ 1 ∧
        ∃ p : ℰ → G → ℂ, (input z f).ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) :=
  prepare (hasBlocks _ _) (controls_small L t) (controls_nonempty L)
    ⟨f.ofLp, (input_product z f).symm⟩

theorem controls_card (L : ℕ) : (controls L).card = 2 := by
  simp [controls, corner]

omit [CommGroup G] [DecidableEq G] [NeZero L] in
theorem dim_input :
    Module.finrank ℂ (𝓘) = Fintype.card G ^ 2 := by
  rw [finrank_euclideanSpace]
  change Fintype.card (↥(controls L) → G) = _
  rw [Fintype.card_fun, Fintype.card_coe, controls_card]

theorem input_range (z : 𝒲) :
    Module.finrank ℂ (LinearMap.range (input z)) = Fintype.card G ^ 2 := by
  rw [LinearMap.finrank_range_of_inj (input_injective z), dim_input]

theorem decoded_synthesis {D : LinkMatrix G L} (hD : Implements D decode)
    (z : 𝒲) (f : 𝓘) :
    toEuclideanLin Dᴴ (input z f) =
      WithLp.toLp 2 (synthesis *ᵥ (pin (X := fun _ : ℰ ↦ G) (controls L) z f).ofLp) := by
  rw [synthesis_eq hD, ← mulVec_mulVec]
  rfl

/-- All logical superpositions have the same energy, even for disordered couplings. -/
theorem input_energy {D : LinkMatrix G L} (hD : Implements D decode)
    (z : 𝒲) (b J : 𝒱 → ℝ) (f : 𝓘) :
    toEuclideanLin Dᴴ (input z f) ∈ groundSpace (weighted G b J) (energy b J z) := by
  rw [decoded_synthesis hD, (weighted_labels b J).synthesize_iff]
  exact fun w hw ↦ energy_eq b J (pin_support hw)

variable (L G) in
/-- **Two-register coherent encoder for an arbitrary pair of neutral fields.**
Once the input product factors have been chosen there is a single circuit,
independent of the fields, weights and logical vector. -/
theorem exists_eigen_encoder {r t : ℕ} (hr : 0 < r) (ht : 2 * r + 2 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ 4 * chunks L r ∧ c.gateCount ≤ 2 * chunks L r ^ 2 + 3 * chunks L r ∧
      ∀ (z : 𝒲) (b J : 𝒱 → ℝ) (f : 𝓘),
        toEuclideanLin c.op (input z f) ∈ groundSpace (weighted G b J) (energy b J z) := by
  obtain ⟨c, hd, hg, hc⟩ := exists_decoder L G hr ht
  refine ⟨c.adjoint, (depth_adjoint _).trans_le hd, (gateCount_adjoint _).trans_le hg, ?_⟩
  rw [op_adjoint]
  exact input_energy hc

end LGT.AbelianFields.FourierTree

end
