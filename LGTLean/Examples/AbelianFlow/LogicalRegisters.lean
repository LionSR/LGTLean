/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Diagonalization
import LGTLean.Net.RegisterInitialization

/-!
# Encoding two registers into the eigenspaces at zero field

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Fix the spanning tree `squareTorusTreeLinks` of the torus, with root `0`: the horizontal
links except those based in the column `L - 1`, and the vertical links of the column `0` except the
last one. The map `decode` is a bijective change of variables on configurations. It stores the gauge
transformation to tree gauge on the links of the tree, and the remaining variables on the other
links; the two links based at the corner `(-1, -1)` (`controls L`) store the two windings.

For a configuration `z` let `input z` be the linear map that takes a function `f` of the two corner
variables to the state in which the two corner links are in the state `f`, while every other link
`e` is in a fixed state depending on `z e`: a normalized character on the links of the tree, and a
basis state elsewhere. It is an isometry with a range of dimension `|G| ^ 2`.

Let `D` be the permutation matrix of `decode`. For all real weights `b v`, `J v`, the adjoint of `D`
maps every `input z f` into the eigenspace at `energy b J z` of
`weighted G b J = ∑ v, b v (1 - Q_v) + ∑ v, J v (1 - R_v)`, where `Q_v` projects onto trivial flux
at the plaquette `v` and `R_v` averages over the gauge transformations at `v`. Thus each joint
eigenspace of the projections `Q_v`, `R_v` is the image of two registers.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). For `r ≥ 1` and `t ≥ 2 r + 2` the matrix `D*` is a unitary circuit of depth at
most `4 m` with at most `2 m ^ 2 + 3 m` gates, `m = ⌊(L - 1) / r⌋ + 1`. It does not depend on `z`,
`f` or the weights.

## Main definitions

* `LGT.AbelianFields.FourierTree.input`: the input states.

## Main results

* `LGT.AbelianFields.FourierTree.input_energy`: the image lies in an eigenspace.
* `LGT.AbelianFields.FourierTree.exists_eigen_encoder`: the circuit.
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

/-- The state with the two corner links in the state `f`, and every other link `e` in the fixed
normalized state given by the column `z e` of the matrix `site e`, a character on the links of the
tree and a basis state elsewhere. -/
def input (z : 𝒲) : 𝓘 →ₗ[ℂ] 𝓚 :=
  (toEuclideanLin initial).comp (pin (X := fun _ : ℰ ↦ G) (controls L) z)

/-- The map `input z` is an isometry. -/
theorem input_norm (z : 𝒲) (f : 𝓘) : ‖input z f‖ = ‖f‖ := by
  rw [input, LinearMap.comp_apply, norm_toEuclideanLin_of_unitary initial_unitary, pin_norm]

theorem input_injective (z : 𝒲) : Function.Injective (input z) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ norm_eq_zero.1 ?_
  rw [← input_norm z, hf, norm_zero]

/-- The state `input z f` is the product of `f` on the two corner links with fixed vectors on the
other links. -/
theorem input_product (z : 𝒲) (f : 𝓘) :
    (input z f).ofLp =
      attach (X := fun _ : ℰ ↦ G) (controls L) (fun i x ↦ site i x (z i)) f.ofLp := by
  exact pin_product z f site fun i hi ↦ ite_eq_right (controls_not_tree hi)

/-- Every state `input z f` is obtained from a product state by a unitary circuit with at most one
gate, acting on the two corner links. -/
theorem input_prepare (z : 𝒲) (f : 𝓘) (t : ℕ) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.IsIn (controls L) ∧ c.depth ≤ 1 ∧ c.gateCount ≤ 1 ∧
        ∃ p : ℰ → G → ℂ, (input z f).ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) :=
  prepare (hasBlocks _ _) (controls_small L t) (controls_nonempty L)
    ⟨f.ofLp, (input_product z f).symm⟩

/-- There are two corner links. -/
theorem controls_card (L : ℕ) : (controls L).card = 2 := by
  simp [controls, corner]

omit [CommGroup G] [DecidableEq G] [NeZero L] in
/-- The space of functions of the two corner variables has dimension `|G| ^ 2`. -/
theorem dim_input :
    Module.finrank ℂ (𝓘) = Fintype.card G ^ 2 := by
  rw [finrank_euclideanSpace]
  change Fintype.card (↥(controls L) → G) = _
  rw [Fintype.card_fun, Fintype.card_coe, controls_card]

/-- The range of `input z` has dimension `|G| ^ 2`. -/
theorem input_range (z : 𝒲) :
    Module.finrank ℂ (LinearMap.range (input z)) = Fintype.card G ^ 2 := by
  rw [LinearMap.finrank_range_of_inj (input_injective z), dim_input]

/-- Let `D` be the permutation matrix of `decode`. Then `D* (input z f)` is the combination of the
columns of `synthesis` with the coefficients `f` on the labels that agree with `z` outside the
corner. -/
theorem decoded_synthesis {D : LinkMatrix G L} (hD : Implements D decode)
    (z : 𝒲) (f : 𝓘) :
    toEuclideanLin Dᴴ (input z f) =
      WithLp.toLp 2 (synthesis *ᵥ (pin (X := fun _ : ℰ ↦ G) (controls L) z f).ofLp) := by
  rw [synthesis_eq hD, ← mulVec_mulVec]
  rfl

/-- For the permutation matrix `D` of `decode`, the vector `D* (input z f)` lies in the eigenspace
of `weighted G b J` at `energy b J z`, for all real weights `b`, `J` and all `f`. -/
theorem input_energy {D : LinkMatrix G L} (hD : Implements D decode)
    (z : 𝒲) (b J : 𝒱 → ℝ) (f : 𝓘) :
    toEuclideanLin Dᴴ (input z f) ∈ groundSpace (weighted G b J) (energy b J z) := by
  rw [decoded_synthesis hD, (weighted_labels b J).synthesize_iff]
  exact fun w hw ↦ energy_eq b J (pin_support hw)

variable (L G) in
/-- **One circuit for all joint eigenspaces.** Let `r ≥ 1`, `t ≥ 2 r + 2` and
`m = ⌊(L - 1) / r⌋ + 1`. There is a unitary circuit with gates of diameter at most `t`, of depth at
most `4 m` with at most `2 m ^ 2 + 3 m` gates, that maps `input z f` into the eigenspace of
`weighted G b J` at `energy b J z`, for all `z`, all real weights `b`, `J` and all `f`. -/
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
