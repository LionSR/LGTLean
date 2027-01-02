/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DoublePreparation
import LGTLean.Examples.AbelianFlow.Hamiltonian

/-!
# Gauge transformations after a change of variables adapted to a tree

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Fix the spanning tree `squareTorusTreeLinks` of the torus, with root `0`: the horizontal
links except those based in the column `L - 1`, and the vertical links of the column `0` except the
last one. The map `decode` is a bijective change of variables on configurations. It stores the gauge
transformation to tree gauge on the links of the tree, and the remaining variables on the other
links; the two links based at the corner `(-1, -1)` (`controls L`) store the two windings.

For an abelian group `decode` is a homomorphism, hence an automorphism `decoded` of the group of all
configurations. A gauge transformation by `k : V → G` changes only the variables on the tree: for a
link `e` of the tree that ends at `v`,

    decode (k · g) e = k v (k 0)⁻¹ decode g e,

and for a link outside the tree `decode (k · g) e = decode g e`. Every vertex `v ≠ 0` is the end of
exactly one link of the tree, so that a gauge transformation at `v` translates a single variable,
while the one at the root translates all variables on the tree.

## Main definitions

* `LGT.AbelianFields.FourierTree.decoded`: the change of variables as an automorphism.

## Main results

* `LGT.AbelianFields.FourierTree.decode_gauge_tree`,
  `LGT.AbelianFields.FourierTree.decode_gauge_off`: the action of gauge transformations.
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

omit [Fintype G] [DecidableEq G] [NeZero L] in
/-- For an abelian group, the map `unpack`, which restores a configuration from the variables
`pack`, is multiplicative. -/
theorem unpack_mul (x y : 𝒲) : unpack (x * y) = unpack x * unpack y := by
  have hg : gauges (x * y) = gauges x * gauges y := by
    funext v
    by_cases hv : v = 0 <;> simp [gauges, hv]
  have hb : background (x * y) = background x * background y := by
    funext e
    by_cases he : e ∈ squareTorusTreeLinks <;> simp [background, he]
  funext e
  simp only [unpack, hg, hb, gaugeAct, Pi.mul_apply, _root_.mul_inv_rev]
  ac_rfl

omit [Fintype G] [DecidableEq G] in
/-- For an abelian group, the map `pack`, which stores the gauge transformation to tree gauge on the
tree, is multiplicative. -/
theorem pack_mul (x y : 𝒲) : pack (x * y) = pack x * pack y := by
  apply (Function.LeftInverse.injective pack_unpack)
  rw [unpack_mul, unpack_pack, unpack_pack, unpack_pack]

omit [Fintype G] [DecidableEq G] in
/-- For an abelian group, `decode` is multiplicative. -/
theorem decode_mul (x y : 𝒲) : decode (x * y) = decode x * decode y := by
  funext e
  simp only [decode, pack_mul, diff, Pi.mul_apply]
  split
  · rw [_root_.mul_inv_rev]
    ac_rfl
  · rfl

omit [Fintype G] [DecidableEq G] in
/-- The map `decode` is injective. -/
theorem decode_injective : Function.Injective (decode (L := L) (G := G)) :=
  diff_injective.comp (Function.LeftInverse.injective unpack_pack)

/-- The change of variables `decode` as an automorphism of the group of configurations. -/
def decoded : (𝒲) ≃* (𝒲) where
  toEquiv := Equiv.ofBijective decode (Finite.injective_iff_bijective.mp decode_injective)
  map_mul' := decode_mul

omit [DecidableEq G] in
@[simp]
theorem decoded_apply (g : 𝒲) : decoded g = decode g := rfl

omit [Fintype G] [DecidableEq G] in
/-- For a link `e` of the tree, the gauge transformation by `k` multiplies the variable `decode g e`
by `k v (k 0)⁻¹`, where `v` is the end point of `e`. -/
theorem decode_gauge_tree (k : 𝒱 → G) (g : 𝒲) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    decode (gaugeAct (Λ := squareTorus L) k g) e =
      k ((squareTorus L).dst e) * (k 0)⁻¹ * decode g e := by
  rw [decode, diff_tree _ he, decode, diff_tree _ he, pack, ite_eq_left he, pack, ite_eq_left he,
    treeGaugeOf, treeGaugeOf, holonomy_gaugeAct]
  have h0 : k (squareTorusTree L).root = k 0 := rfl
  rw [h0, _root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev]
  ac_rfl

omit [Fintype G] [DecidableEq G] in
/-- For a link `e` outside the tree, the variable `decode g e` is invariant under gauge
transformations. -/
theorem decode_gauge_off (k : 𝒱 → G) (g : 𝒲) {e : ℰ} (he : e ∉ squareTorusTreeLinks) :
    decode (gaugeAct (Λ := squareTorus L) k g) e = decode g e := by
  have h : treeFix (squareTorusTree L) (gaugeAct (Λ := squareTorus L) k g) =
      treeFix (squareTorusTree L) g := by
    funext u
    rw [treeFix_gaugeAct, mul_inv_cancel_comm]
  have hb : background (decode (gaugeAct (Λ := squareTorus L) k g)) =
      background (decode g) := by
    rw [decode, decode, background_diff, background_diff, background_pack, background_pack, h]
  simpa only [background, he, ↓reduceIte] using congrFun hb e

omit [Fintype G] [DecidableEq G] in
/-- For a flat configuration `w`, the variables `decode w e` are trivial on all links outside the
tree, except the two corner links. -/
theorem decode_spectator {e : ℰ} (he : e ∈ (controls L)ᶜ)
    (w : 𝒲) (hw : IsFlat (squareTorusPlaquettes L) w)
    (ht : e ∉ squareTorusTreeLinks) : decode w e = 1 :=
  (ready_iff _).1 ((flat_iff_decode w).1 hw).1 e he ht

end LGT.AbelianFields.FourierTree

end
