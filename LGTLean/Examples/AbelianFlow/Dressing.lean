/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CircuitCover
import LGTLean.Examples.AbelianFlow.Rectangles

/-!
# A three-layer circuit from the ground space at zero field to a band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. The Hamiltonian is `twoFieldMatrix G L a b J h = a ∑ e, (1 - P_e) + b ∑ v, (1 - Q_v) + J ∑
v, (1 - R_v) + h ∑ e, (1 - S_e)`. Here `P_e` averages over the group element on the link `e`, `Q_v`
projects onto trivial flux through the plaquette at `v`, `R_v` averages over the gauge
transformations at the vertex `v`, and `S_e` projects onto `g e = 1`. `HasDressedCode W a b J h g M`
means that `W` is the span of `|G| ^ 2` orthonormal low-energy states of
`twoFieldMatrix G L a b J h`, that along the whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the
Hamiltonian has `|G| ^ 2` levels in some interval `[e, e + g / 4]` and all others at least `e + g`
(`HasRayGap` with `s = g / 4`), and that `|a| + |b| + |J| + |h| ≤ M`.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). `HasDressing S W r ε` means that there is a unitary `U` with `U S = W` and a
unitary circuit `c` of depth at most three, with gates of diameter at most `44 r` and at most
`dressingGates L r` of them, such that `‖U - c.op‖ ≤ ε`. The relation is symmetric in `S` and `W`.

Let `HasDressedCode W a b J h g M` and let `S` be the lowest eigenspace of
`twoFieldMatrix G L 0 b J 0`. Then `HasDressing S W r ε` holds for every `ε > 0` and every
`r ≥ dressingRadius (g / 4) M ε L`, a distance of order `log (L / ε) log log (L / ε)`. The estimate
is in operator norm, so that one circuit works for all states of `S`. The unitary `U` may depend on
`r`, while `S` and `W` do not.

## Main definitions

* `LGT.AbelianFields.HasDressing`: the existence of the circuit.

## Main results

* `LGT.AbelianFields.HasDressedCode.transport_from`: the spectral flow maps the lowest eigenspace
  onto `W`.
* `LGT.AbelianFields.HasDressedCode.dressing`: the circuit for every precision.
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

/-- There is a unitary that maps `S` onto `W` and differs in norm by at most `ε` from a unitary
circuit of depth at most three, with at most `dressingGates L r` gates of diameter at most
`44 r`. -/
def HasDressing (S W : Submodule ℂ 𝓚) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ U ∈ unitary (LinkMatrix G L), S.map (toEuclideanLin U) = W ∧
    ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L (44 * r)) (fun _ ↦ G),
      c.depth ≤ 3 ∧ c.gateCount ≤ dressingGates L r ∧ ‖U - c.op‖ ≤ ε

omit [CommGroup G] in
/-- The error `ε` may be increased. -/
theorem HasDressing.mono {S : Submodule ℂ 𝓚} {ε' : ℝ}
    (h : HasDressing S W r ε) (he : ε ≤ ε') : HasDressing S W r ε' := by
  obtain ⟨U, hu, hU, c, hd, hn, h⟩ := h
  exact ⟨U, hu, hU, c, hd, hn, h.trans he⟩

omit [CommGroup G] in
/-- The adjoint circuit maps `W` to `S` with the same error, depth and gate count. -/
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

/-- The subspace `W` has dimension `|G| ^ 2`. -/
theorem HasDressedCode.dimension (hW : HasDressedCode W a b J h g M) :
    Module.finrank ℂ W = Fintype.card G ^ 2 := by
  obtain ⟨w, hw, rfl⟩ := hW.path
  obtain ⟨_, hv⟩ := hw.1
  rw [finrank_span_eq_card hv.orthonormal.linearIndependent, Fintype.card_fin]

/-- Let `HasDressedCode W a b J h g M`, and let `e` be a lower bound for the spectrum of
`twoFieldMatrix G L 0 b J 0` whose eigenspace is nonzero. For every `p ≥ 1` there is a transport of
the spectral flow with the index `p` and the bandwidth `g / 4`, along Hamiltonians with terms of
range one and norm at most `M`, that maps this eigenspace onto `W`. -/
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

/-- Under the same hypotheses on `e`, for every `r ≥ 1` the eigenspace at `e` and `W` satisfy
`HasDressing` with the error `2 L ^ 2 · dressingError (g / 4) M r`. -/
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

/-- **A circuit for every precision.** Let `HasDressedCode W a b J h g M`. There is a real `e`, the
lowest eigenvalue of `twoFieldMatrix G L 0 b J 0`, such that for every `ε > 0` and every
`r ≥ dressingRadius (g / 4) M ε L` the eigenspace at `e` is mapped onto `W` by a unitary within `ε`
of a circuit of depth at most three, with at most `dressingGates L r` gates of diameter at most
`44 r`. -/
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
