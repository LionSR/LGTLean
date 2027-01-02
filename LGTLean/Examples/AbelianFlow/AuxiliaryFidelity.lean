/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Fidelity
import LGTLean.Examples.AbelianFlow.LoopSpectators
import LGTLean.Net.SpectralFlow.Spectators

/-!
# Preparation of a dressed abelian code with auxiliary registers

A unitary circuit starts in a product over links. Each link carries
both the physical degree of freedom and a register of arbitrary finite
dimension. Test the physical output against any normalized vector of
the band. The squared fidelity bound is the same as for a circuit
on the original links.

The proof also applies to a joint state with finite correlation range,
whether or not a preparation circuit is given. The inverse spectral flow
acts on the physical links. In the zero-field problem one may now use
parallel loops and take the supremum over all register vectors.
-/

open Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
  {L : ℕ} [NeZero L] {Y Z : TorusLink L L → Type*}
  [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
  [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  (e : ∀ v, Z v ≃ G × Y v)

local notation "𝓧" => (TorusLink L L → G)
local notation "𝓩" => Config Z

variable {a b J h g s M η : ℝ} {d : ℕ}

omit [∀ v, DecidableEq (Y v)] in
/-- **Dyadic amplification with auxiliary registers.** At each scale the sum of
the input error and the transport error must fit the specified tolerance. -/
theorem HasRayGap.dyadic_aux {p l : ℕ} {r : ℕ → ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ 𝓧}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M)
    {x : EuclideanSpace ℂ 𝓧} {z : EuclideanSpace ℂ 𝓩} (hz : ‖z‖ = 1)
    (hx : x ∈ Submodule.span ℂ (Set.range w)) (hx' : ‖x‖ = 1)
    (hc : ClustersAt (X := Z) (linkGeometry L) z d η)
    (hL : 2 * dyadicWidth (fun n ↦ d + 2 * r n) l ≤ L)
    (hr : ∀ n < l, η + 8 * localizationCost p s 8 2 M * L ^ 2 *
      Real.exp (-(rate p s 8 2 M / 2 * (r n : ℝ) ^ kernelExponent p)) ≤ dyadicError n) :
    fidelityAfterDiscard e z x ≤ (Fintype.card G : ℝ) ^ 2 * dyadicLoss l := by
  let : ∀ v, DecidableEq (Y v) := fun _ ↦ Classical.typeDecidableEq _
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  obtain ⟨H, B, U, E, hH, hT, hB, hU, hinv, hdim⟩ :=
    hgap.exists_inverse_transport hp hs hM
  have hcard : (Fintype.card (TorusLink L L) : ℝ) = L * L * (2 : ℝ) := by
    simp [TorusLink, Fintype.card_prod, ZMod.card]
  have hc' (n : ℕ) (hn : n < l) : ClustersAt (X := Z) (linkGeometry L)
      (toEuclideanLin (star (padHom e U)) z) (d + 2 * r n) (dyadicError n) := by
    intro R S hsep O hO X hX hO' hX'
    refine (hU.clustersAt_pad e hp hs (by norm_num) hM0 hH hT hB hz hc (r n)
      R S hsep O hO X hX hO' hX').trans (le_trans (le_of_eq ?_) (hr n hn))
    rw [hcard]
    ring
  have hu := Unitary.star_mem hU.1
  have hv := Unitary.star_mem (Unitary.map_mem (padHom e) hU.1)
  have he := zeroField_dyadic_aux e ((norm_toEuclideanLin_of_unitary hv z).trans hz)
    (hinv x hx) ((norm_toEuclideanLin_of_unitary hu x).trans hx') hc' hL
  rw [← map_star, fidelityAfterDiscard_padHom e hu, hdim, Nat.cast_pow] at he
  exact he

omit [∀ v, DecidableEq (Y v)] in
/-- **Fidelity after discarding all the registers.** Neither the prefactor nor
the additive correction to the correlation length depends on their dimensions. -/
theorem HasDressedCode.fidelity_aux {W : Submodule ℂ (EuclideanSpace ℂ 𝓧)}
    (H : HasDressedCode W a b J h g M) (hL : 2 ≤ L)
    {x : EuclideanSpace ℂ 𝓧} {z : EuclideanSpace ℂ 𝓩}
    (hz : ‖z‖ = 1) (hx : x ∈ W) (hx' : ‖x‖ = 1)
    (hc : ClustersAt (X := Z) (linkGeometry L) z d 0) :
    fidelityAfterDiscard e z x ≤ (Fintype.card G : ℝ) ^ 2 *
      Real.exp (-(L / (80 * (d + depthOffset (g / 4) M L)))) := by
  have hs := H.toHasUniformCodeBounds.scale_pos
  have hM := H.coupling_nonneg
  have hp := adaptiveIndex_pos L
  have hA := (costs_le hp hs hM).1
  have ha := half_pos (rateBase_pos hs 8 2 hM)
  obtain ⟨l, r, h1, h2, h3⟩ := exists_dyadic_scale (torusScale_nonneg hs hM) ha hL hA d
  obtain ⟨w, hgap, hW⟩ := H.path
  rw [hW] at hx
  refine (hgap.dyadic_aux e hp hs H.strength hz hx hx' hc h1 ?_).trans
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  intro n hn
  rw [zero_add, rate, div_right_comm]
  refine le_trans ?_ (h2 n hn)
  have hl : 0 < localizationCost (adaptiveIndex L) (g / 4) 8 2 M := mul_pos (by positivity)
    (weightMass_pos (by norm_num) _ (half_pos (rate_pos hp hs 8 2 hM)) (kernelExponent_pos hp))
  gcongr
  unfold codePrefactor
  linarith [orderPrefactor_pos (g / 4) M]

omit [∀ v, DecidableEq (Y v)] in
/-- **Necessary correlation range at fixed fidelity**, uniform in the registers. -/
theorem HasDressedCode.correlation_length_aux {W : Submodule ℂ (EuclideanSpace ℂ 𝓧)}
    (H : HasDressedCode W a b J h g M) (hL : 2 ≤ L)
    {x : EuclideanSpace ℂ 𝓧} {z : EuclideanSpace ℂ 𝓩} (hz : ‖z‖ = 1)
    (hx : x ∈ W) (hx' : ‖x‖ = 1)
    (hc : ClustersAt (X := Z) (linkGeometry L) z d 0)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ fidelityAfterDiscard e z x) :
    (L : ℝ) ≤ 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / ε) *
      (d + depthOffset (g / 4) M L) :=
  range_of_fidelity (depthOffset_pos H.toHasUniformCodeBounds.scale_pos H.coupling_nonneg L)
    hε (he.trans (H.fidelity_aux e hL hz hx hx' hc))

omit [∀ v, DecidableEq (Y v)] in
/-- **Depth times gate diameter with auxiliary registers.** Cells may have
arbitrary shape. The product assumption concerns the input across links. -/
theorem HasDressedCode.circuit_depth_aux {Z : TorusLink L L → Type}
    [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)] (e : ∀ v, Z v ≃ G × Y v)
    {W : Submodule ℂ (EuclideanSpace ℂ 𝓧)} (H : HasDressedCode W a b J h g M) (hL : 2 ≤ L)
    {x : EuclideanSpace ℂ 𝓧} {z : EuclideanSpace ℂ (Config Z)}
    {Γ : QuantumCircuit.Geometry (TorusLink L L)} [Finite Γ.Cell] (hpos : ∀ b, 0 < Γ.cost b)
    {s t : ℕ} (hd : CellDiameterLE (linkGeometry L) Γ s)
    (hp : QuantumCircuit.IsPreparedInDepth (X := Z) Γ t z.ofLp)
    (hz : ‖z‖ = 1) (hx : x ∈ W) (hx' : ‖x‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ fidelityAfterDiscard e z x) :
    (L : ℝ) ≤ 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / ε) *
      (2 * (t : ℝ) * s + depthOffset (g / 4) M L) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
    H.correlation_length_aux e hL hz hx hx' (clustersAt_of_prepared hd hpos hp hz) hε he

end LGT.AbelianFields

end
