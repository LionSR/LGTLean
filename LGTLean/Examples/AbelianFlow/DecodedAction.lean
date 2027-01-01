/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DoublePreparation
import LGTLean.Examples.AbelianFlow.Hamiltonian

/-!
# Abelian gauge action in decoded coordinates

The decoder is multiplicative. Vertex rotations affect only tree registers.
At a nonroot vertex the action translates just one register. At the root it
translates every tree register by the inverse group element.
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
theorem pack_mul (x y : 𝒲) : pack (x * y) = pack x * pack y := by
  apply (Function.LeftInverse.injective pack_unpack)
  rw [unpack_mul, unpack_pack, unpack_pack, unpack_pack]

omit [Fintype G] [DecidableEq G] in
theorem decode_mul (x y : 𝒲) : decode (x * y) = decode x * decode y := by
  funext e
  simp only [decode, pack_mul, diff, Pi.mul_apply]
  split
  · rw [_root_.mul_inv_rev]
    ac_rfl
  · rfl

omit [Fintype G] [DecidableEq G] in
theorem decode_injective : Function.Injective (decode (L := L) (G := G)) :=
  diff_injective.comp (Function.LeftInverse.injective unpack_pack)

/-- Change of coordinates on all configurations. -/
def decoded : (𝒲) ≃* (𝒲) where
  toEquiv := Equiv.ofBijective decode (Finite.injective_iff_bijective.mp decode_injective)
  map_mul' := decode_mul

omit [DecidableEq G] in
@[simp]
theorem decoded_apply (g : 𝒲) : decoded g = decode g := rfl

omit [Fintype G] [DecidableEq G] in
theorem decode_gauge_tree (k : 𝒱 → G) (g : 𝒲) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    decode (gaugeAct (Λ := squareTorus L) k g) e =
      k ((squareTorus L).dst e) * (k 0)⁻¹ * decode g e := by
  rw [decode, diff_tree _ he, decode, diff_tree _ he, pack, ite_eq_left he, pack, ite_eq_left he,
    treeGaugeOf, treeGaugeOf, holonomy_gaugeAct]
  have h0 : k (squareTorusTree L).root = k 0 := rfl
  rw [h0, _root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev]
  ac_rfl

omit [Fintype G] [DecidableEq G] in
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
theorem decode_spectator {e : ℰ} (he : e ∈ (controls L)ᶜ)
    (w : 𝒲) (hw : IsFlat (squareTorusPlaquettes L) w)
    (ht : e ∉ squareTorusTreeLinks) : decode w e = 1 :=
  (ready_iff _).1 ((flat_iff_decode w).1 hw).1 e he ht

end LGT.AbelianFields.FourierTree

end
