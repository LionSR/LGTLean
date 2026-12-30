/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CircuitCover
import LGTLean.Examples.AbelianFlow.Rectangles

/-!
# A common three-layer encoder for the low band

Start in the zero-field ground space. The same block circuit works for every input
in that space. In fact it approximates an exact intertwining unitary on the whole
Hilbert space, so it works backwards too. The filter may be chosen separately at
each precision. Both spaces are fixed before this choice.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M ε e : ℝ} {r : ℕ}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

/-- Exact unitary transport of subspaces with a uniform circuit approximation.
The operator norm controls all inputs and remains valid with a reference system. -/
def HasDressing (S W : Submodule ℂ 𝓚) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ U ∈ unitary (LinkMatrix G L), S.map (toEuclideanLin U) = W ∧
    ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L (44 * r)) (fun _ ↦ G),
      c.depth ≤ 3 ∧ c.gateCount ≤ dressingGates L r ∧ ‖U - c.op‖ ≤ ε

omit [CommGroup G] in
theorem HasDressing.mono {S : Submodule ℂ 𝓚} {ε' : ℝ}
    (h : HasDressing S W r ε) (he : ε ≤ ε') : HasDressing S W r ε' := by
  obtain ⟨U, hu, hU, c, hd, hn, h⟩ := h
  exact ⟨U, hu, hU, c, hd, hn, h.trans he⟩

omit [CommGroup G] in
theorem HasDressing.reverse {S : Submodule ℂ 𝓚}
    (h : HasDressing S W r ε) : HasDressing W S r ε := by
  obtain ⟨U, hu, hU, c, hd, hn, h⟩ := h
  refine ⟨star U, Unitary.star_mem hu, ?_, c.adjoint,
    c.depth_adjoint.trans_le hd, c.gateCount_adjoint.trans_le hn, ?_⟩
  · rw [← hU, ← Submodule.map_comp]
    have he : (toEuclideanLin (star U)).comp (toEuclideanLin U) = LinearMap.id := by
      ext1 x
      rw [LinearMap.comp_apply, ← toEuclideanLin_mul_apply,
        Unitary.star_mul_self_of_mem hu, LinearMap.id_apply]
      exact WithLp.ofLp_injective 2 (one_mulVec _)
    rw [he, Submodule.map_id]
  · rw [QuantumCircuit.UnitaryCircuit.op_adjoint, ← star_eq_conjTranspose, ← star_sub, norm_star]
    exact h

theorem HasDressedCode.dimension (hW : HasDressedCode W a b J h g M) :
    Module.finrank ℂ W = Fintype.card G ^ 2 := by
  obtain ⟨w, hw, rfl⟩ := hW.path
  obtain ⟨_, hv⟩ := hw.1
  rw [finrank_span_eq_card hv.orthonormal.linearIndependent, Fintype.card_fin]

/-- Exact transport onto the target band, at any filter index. The
dimension count uses one zero-field orbit. -/
theorem HasDressedCode.transport_from (H : HasDressedCode W a b J h g M)
    (he : ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (twoFieldMatrix G L 0 b J 0) x⟫_ℂ).re)
    {x : 𝓚} (hx : x ∈ groundSpace (twoFieldMatrix G L 0 b J 0) e) (hn : x ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ (Y : ℝ → LinkMatrix G L) (B U : LinkMatrix G L),
      (∀ t, (Y t).IsHermitian) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (linkNet G L) (linkGeometry L) M (Y t)) ∧
      HasTerms (linkNet G L) (linkGeometry L) M B ∧ IsTransport p (g / 4) Y B U ∧
      (groundSpace (twoFieldMatrix G L 0 b J 0) e).map (toEuclideanLin U) = W := by
  obtain ⟨w, hw, hspan⟩ := H.path
  have hg := H.gap_pos
  have hs : 0 < g / 4 := by positivity
  obtain ⟨Y, B, U, hY, ht, hB, hU, hm⟩ := hw.exists_transport_from
    hp hs H.strength he
  refine ⟨Y, B, U, hY, ht, hB, hU, ?_⟩
  rw [hspan]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 hm) ?_
  obtain ⟨e', hb⟩ := hw.1
  obtain ⟨v, hv, hv0, -⟩ := exists_zeroField_orbit (0, 0) hx hn
  have hi := map_span_eq_of_card hU.1 hv hb.orthonormal
    (by simp [Fintype.card_prod, sq]) (fun i ↦ hm (hv0 i))
  rw [← hi]
  exact Submodule.map_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hv0))

/-- **Dressing at arbitrary scale.** The entire initial eigenspace maps onto the
specified band. The map can vary by a change of basis as the precision changes. -/
theorem HasDressedCode.dressing_at (H : HasDressedCode W a b J h g M)
    (he : ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (twoFieldMatrix G L 0 b J 0) x⟫_ℂ).re)
    {x : 𝓚} (hx : x ∈ groundSpace (twoFieldMatrix G L 0 b J 0) e) (hn : x ≠ 0)
    (hr : 1 ≤ r) :
    HasDressing (groundSpace (twoFieldMatrix G L 0 b J 0) e) W r
      (2 * (L : ℝ) ^ 2 * dressingError (g / 4) M r) := by
  obtain ⟨Y, B, U, hY, ht, hB, hU, hm⟩ :=
    H.transport_from he hx hn (adaptiveIndex_pos r)
  have hg := H.gap_pos
  exact ⟨U, hU.1, hm, exists_link_circuit hr hU (by positivity) H.coupling_nonneg hY ht hB⟩

/-- **All precisions, one and the same initial space.** With fixed gap and couplings
the gate diameter grows like log(L/ε) log log(L/ε). For comparison radius r the gate
count is at most max(1, 3 floor(L/(16r))²). -/
theorem HasDressedCode.dressing (H : HasDressedCode W a b J h g M) :
    ∃ e : ℝ, (∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (twoFieldMatrix G L 0 b J 0) x⟫_ℂ).re) ∧
      (∃ x : 𝓚, x ∈ groundSpace (twoFieldMatrix G L 0 b J 0) e ∧ ‖x‖ = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ r ≥ dressingRadius (g / 4) M ε L,
        HasDressing (groundSpace (twoFieldMatrix G L 0 b J 0) e) W r ε := by
  obtain ⟨e, he, x, hx, hxe⟩ :=
    IsGappedVacua.exists_lowest (twoFieldMatrix_hermitian G L 0 b J 0)
  have hmem := mem_groundSpace_iff.2 hxe
  have hg := H.gap_pos
  refine ⟨e, he, ⟨x, hmem, hx⟩, fun ε hε r hr ↦ ?_⟩
  exact (H.dressing_at he hmem (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero))
    ((dressingRadius_pos ..).trans hr)).mono
      (dressingRadius_spec (by positivity) H.coupling_nonneg hε hr)

end LGT.AbelianFields

end
