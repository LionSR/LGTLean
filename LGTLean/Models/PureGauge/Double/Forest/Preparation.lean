/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Vacuum
import LGTLean.Models.PureGauge.Double.Pinned.Energy
import LGTLean.Net.Visibility.Attains

/-!
# The preparation of a state with pins at the roots of a forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

For a set `S` of vertices, the pins, `Pinned.state G Λ S` is the normalized uniform superposition of
the configurations that arise from the constant `1` by a gauge transformation equal to `1` on `S`,
and `Pinned.density G Λ S` the projection onto it. Let `S` be the set of the roots. A circuit that
realizes `encode r` on the basis vectors maps a product vector to
`Pinned.state G (squareTorus L) S`: the product vector is the uniform superposition on the links of
the forest and the basis vector of `1` on the other links, up to normalization. So the depth and the
number of gates of a circuit for `encode r` are sufficient for the preparation of this state from a
product vector, without additional registers.

## Main definitions

* `LGT.QuantumDouble.Forest.initial`: the factors of the product vector.

## Main results

* `LGT.QuantumDouble.Forest.prepare`: the state vector.
* `LGT.QuantumDouble.Forest.output`: the density matrix, for a normalized input.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
variable [Fintype G] [DecidableEq G] {d w : ℕ} {c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G)}

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝓗" => twoFieldHamiltonian (G := G) (squareTorus L) (squareTorusPlaquettes L) 0 1 1 0
local notation "ψ" => Pinned.state G (squareTorus L)
local notation "ρ" => Pinned.density G (squareTorus L)

/-- The factor at the link `e` of the product vector, without normalization: `1` for every group
element if `e` belongs to the forest, and the indicator function of `1` otherwise. -/
def initial (r : ℕ) (e : ℰ) (x : G) : ℂ := if e ∈ forest L r ∨ x = 1 then 1 else 0

omit [Fintype G] in
/-- If `encode r` is injective, then the indicator function of the configurations allowed by the
roots, evaluated at `encode r x`, is the value of the product vector at `x`. -/
theorem on_basis (hi : Function.Injective (encode (L := L) (G := G) r)) (x : ℰ → G) :
    Pinned.wave G (squareTorus L) (roots L r) (encode r x) =
      productVector (X := 𝕏) (initial r) x := by
  rw [productVector]
  simp only [initial, prod_boole, mem_univ, forall_const]
  by_cases h : ∀ e, e ∈ forest L r ∨ x e = 1
  · exact (Pinned.wave_eq ((allowed_iff hi x).2 ((clear_iff x).2 h))).trans (ite_eq_left h).symm
  exact (Pinned.wave_zero fun hc ↦ h ((clear_iff x).1 ((allowed_iff hi x).1 hc))).trans
    (ite_eq_right h).symm

/-- If the operator of the circuit `c` realizes `encode r` on the basis vectors, then it maps some
product vector to the normalized state with pins at the roots. -/
theorem from_product (hc : Implements c.op (encode r)) :
    ∃ p : ℰ → G → ℂ, (ψ (roots L r)).ofLp = c.op *ᵥ productVector (X := 𝕏) p := by
  let x : ℰ := ((0, 0), false)
  let a := (‖Pinned.wave G (squareTorus L) (roots L r)‖ : ℂ)⁻¹
  let f := initial (L := L) (G := G) r
  refine ⟨Function.update f x (a • f x), ?_⟩
  have hi := hc.bijective c.op_mem_unitaryGroup
  rw [← smul_productVector, mulVec_smul]
  funext y
  obtain ⟨u, rfl⟩ := hi.surjective y
  change a * Pinned.wave G (squareTorus L) (roots L r) (encode r u) =
    a * (c.op *ᵥ productVector (X := 𝕏) f) (encode r u)
  rw [hc.apply c.op_mem_unitaryGroup, on_basis hi.injective]

/-- If `encode r` has a circuit of depth `d` with `w` gates, then a unitary circuit with the
same bounds maps some product vector to the normalized state with pins at the roots. -/
theorem prepare (h : Costed Γ d w (encode (G := G) r)) :
    ∃ c : UnitaryCircuit Γ 𝕏, c.depth ≤ d ∧ c.gateCount ≤ w ∧
      ∃ p : ℰ → G → ℂ, (ψ (roots L r)).ofLp = c.op *ᵥ productVector (X := 𝕏) p := by
  obtain ⟨c, hd, hw, hc⟩ := h
  exact ⟨c, hd, hw, from_product hc⟩

/-- If `encode r` has a circuit of depth `d` with `w` gates, then a unitary circuit `c` with the
same bounds and a matrix `A` of trace one, which is a mixture of product states, satisfy
`c A cᴴ = ρ`, where `ρ` is the density matrix of the state with pins at the roots. -/
theorem output (h : Costed Γ d w (encode (G := G) r)) :
    ∃ (c : UnitaryCircuit Γ 𝕏) (A : Matrix (ℰ → G) (ℰ → G) ℂ),
      c.depth ≤ d ∧ c.gateCount ≤ w ∧ Crossing.ProductMixture 𝕏 A ∧ A.trace = 1 ∧
        c.op * A * c.opᴴ = ρ (roots L r) := by
  obtain ⟨c, hd, hw, p, he⟩ := prepare h
  let u := productVector (X := 𝕏) p
  let A := vecMulVec u (star u)
  have hh : c.op * A * c.opᴴ = ρ (roots L r) := by
    unfold A u
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, ← he]
    rfl
  refine ⟨c, A, hd, hw, ⟨1, fun _ ↦ 1, fun _ ↦ p, ?_⟩, ?_, hh⟩
  · rw [Fintype.sum_unique, one_smul]
    rfl
  have := congrArg Matrix.trace hh
  rwa [trace_mul_cycle, c.conjTranspose_op_mul_op, Matrix.one_mul, Pinned.trace_density] at this

end LGT.QuantumDouble.Forest

end
