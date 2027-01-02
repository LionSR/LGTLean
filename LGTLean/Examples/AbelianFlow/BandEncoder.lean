/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LogicalRegisters
import LGTLean.Examples.AbelianFlow.Dressing

/-!
# A circuit that encodes two registers into a low-energy band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. `HasDressedCode W a b J h g M` means that `W` is the span of `|G| ^ 2` orthonormal
low-energy states of `twoFieldMatrix G L a b J h`, that along the whole ray `(t a, b, J, t h)`,
`0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval `[e, e + g / 4]` and all others
at least `e + g` (`HasRayGap` with `s = g / 4`), and that `|a| + |b| + |J| + |h| ≤ M`.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). The map `input z` takes a state of the two links at the corner `(-1, -1)` to the
state of all links in which the other links are in fixed states determined by `z`.
`HasEncoder W z t d n ε` says that a unitary `U` maps the range of `input z` onto `W`, and that
`‖U - c.op‖ ≤ ε` for a unitary circuit `c` with gates of diameter at most `t`, of depth at most `d`
with at most `n` gates.

Let `HasDressedCode W a b J h g M`. There is one `z` such that for every `ε > 0` and every
`r ≥ dressingRadius (g / 4) M ε L`

    HasEncoder W z (44 r) (4 m + 3) (2 m ^ 2 + 3 m + dressingGates L r) ε,    m = passes L r,

where `m` is the number of tiles of width `22 r - 1` across the torus. The circuit first maps the
registers to the lowest eigenspace at zero fields (`FourierTree.exists_eigen_encoder`) and then
applies the three layers of `HasDressedCode.dressing`. No additional registers are used.

## Main definitions

* `LGT.AbelianFields.HasEncoder`: an encoder with given resources.
* `LGT.AbelianFields.passes`, `LGT.AbelianFields.encoderGates`: the number `m` and the number of
  gates.

## Main results

* `LGT.AbelianFields.HasDressedCode.encoder`: the encoder for every precision.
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

/-- There is a unitary that maps the range of `input z` onto `W` and differs in norm by at most `ε`
from a unitary circuit with gates of diameter at most `t`, of depth at most `d` with at most `n`
gates. -/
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

/-- The number `⌊(L - 1) / (22 r - 1)⌋ + 1` of tiles of width `22 r - 1` across the torus. -/
def passes (L r : ℕ) := chunks L (22 * r - 1)

/-- The bound `2 m ^ 2 + 3 m + dressingGates L r` on the number of gates of the encoder, with
`m = passes L r`. -/
def encoderGates (L r : ℕ) := 2 * passes L r ^ 2 + 3 * passes L r + dressingGates L r

/-- Let `W` have dimension `|G| ^ 2`, let `HasDressing S W r ε` hold for the eigenspace `S` of
`twoFieldMatrix G L 0 b J 0` at `e`, and let `r ≥ 1`. For every `z` whose energy at zero fields is
`e`, `W` has an encoder with gates of diameter at most `44 r`, depth at most `4 · passes L r + 3`,
at most `encoderGates L r` gates and the error `ε`. -/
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

/-- **An encoder for every precision.** Let `HasDressedCode W a b J h g M`. There is a `z`, hence a
choice of the fixed states on the other links, such that for every `ε > 0` and every
`r ≥ dressingRadius (g / 4) M ε L` the subspace `W` has an encoder from the two corner links with
gates of diameter at most `44 r`, depth at most `4 · passes L r + 3`, at most `encoderGates L r`
gates and the error `ε`. -/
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
