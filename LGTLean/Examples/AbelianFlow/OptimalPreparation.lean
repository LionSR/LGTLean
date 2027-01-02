/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.PreparationCost
import LGTLean.Examples.AbelianFlow.GateCount
import LGTLean.Net.SpectralFlow.BlockScale

/-!
# Upper and lower bounds on the number of gates at a given gate diameter

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the lower bound. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`.

The gates are arbitrary unitaries on sets of links of diameter at most `t`, each of cost one
(`linkBlocks L t`). `PreparedWithin x t d n ε` says that `x` is approximated, with the error
`ε ‖x‖`, by a vector of the same norm obtained from a product vector by a unitary circuit with gates
of diameter at most `t`, of depth at most `d` with at most `n` gates.

Let `HasDressedCode W a b J h g M`.

* Every `x ∈ W` is prepared within `ε > 0` by a circuit with `d t ≤ 34 L` and `n t ^ 2 ≤ 212 L ^ 2`,
  for every `t ≤ L` with `t ≥ min L (44 · dressingRadius (g / 4) M ε L)`.
* If a unit vector of `W` is prepared within `ε`, `ε ^ 2 < 2`, by a circuit with at most `n` gates
  of diameter at most `t`, then `L ^ 2 < 32 n t ^ 2`, provided that `t ≥ 1 + testRadius (g / 4) M`
  and that `L` is at least a number depending on `|G|`, `g`, `M` and `ε`. The depth is arbitrary.

So the number of gates is of order `(L / t) ^ 2` from both sides.

## Main results

* `LGT.AbelianFields.HasDressedCode.preparation_upper`: the upper bounds.
* `LGT.AbelianFields.PreparedWithin.gates_lower`: the lower bound.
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

omit [CommGroup G] in
/-- The bound on the diameter of the gates may be increased. -/
theorem PreparedWithin.mono_diameter {x : 𝓚}
    (h : PreparedWithin x r d n ε) (ht : r ≤ t) : PreparedWithin x t d n ε := by
  obtain ⟨c, hd, hn, p, hp⟩ := h
  obtain ⟨c', he, hd', hn'⟩ := widen_blocks c ht
  refine ⟨c', hd'.trans_le hd, hn'.trans_le hn, p, ?_⟩
  rw [he]
  exact hp

/-- **Depth and number of gates at any sufficient diameter.** Let `HasDressedCode W a b J h g M`,
`x ∈ W`, `ε > 0` and `min L (44 · dressingRadius (g / 4) M ε L) ≤ t ≤ L`. Then `x` is prepared
within `ε` by a circuit with gates of diameter at most `t`, whose depth `d` and number of gates `n`
satisfy `d t ≤ 34 L` and `n t ^ 2 ≤ 212 L ^ 2`. -/
theorem HasDressedCode.preparation_upper (H : HasDressedCode W a b J h g M)
    {x : 𝓚} (hx : x ∈ W) (hε : 0 < ε) (ht : min L (44 * dressingRadius (g / 4) M ε L) ≤ t)
    (hL : t ≤ L) :
    ∃ d n, PreparedWithin x t d n ε ∧ d * t ≤ 34 * L ∧ n * t ^ 2 ≤ 212 * L ^ 2 := by
  rcases eq_or_lt_of_le hL with rfl | hL
  · exact ⟨1, 1, prepared_global x hε.le, by omega, by omega⟩
  have h : dressingRadius (g / 4) M ε L ≤ t / 44 := by omega
  have := dressingRadius_pos (g / 4) M ε L
  obtain ⟨d, n, hd, h1, h2⟩ := H.preparation_cost hx hε h
  let b := min L (44 * (t / 44))
  have hb : t ≤ 2 * b := by unfold b; omega
  refine ⟨d, n, hd.mono_diameter (by omega), ?_, ?_⟩
  · change d * b ≤ _ at h1
    linarith only [h1, Nat.mul_le_mul_left d hb]
  · change n * b ^ 2 ≤ _ at h2
    linarith only [h2, Nat.mul_le_mul_left n (Nat.pow_le_pow_left hb 2)]

variable [Nontrivial G]

/-- **A lower bound for the number of gates.** Let `G` be nontrivial,
`HasDressedCode W a b J h g M`, `ε ^ 2 < 2`, `t ≥ 1 + ρ` with `ρ = testRadius (g / 4) M`, and
`L ≥ purityBudget |G| (g / 4) M ρ ((1 - ε ^ 2 / 2) ^ 2)`. If a unit vector of `W` is prepared within
`ε` by a circuit with at most `n` gates of diameter at most `t`, then `L ^ 2 < 32 n t ^ 2`. -/
theorem PreparedWithin.gates_lower (H : HasDressedCode W a b J h g M)
    {x : 𝓚} (hp : PreparedWithin x t d n ε) (hx : x ∈ W) (hx' : ‖x‖ = 1)
    (hε : ε ^ 2 < 2) (ht : 1 + testRadius (g / 4) M ≤ t)
    (hL : purityBudget (Fintype.card G) (g / 4) M (testRadius (g / 4) M)
      ((1 - ε ^ 2 / 2) ^ 2) ≤ L) :
    L ^ 2 < 32 * n * t ^ 2 := by
  obtain ⟨y, hy, he, c, -, hn, p, hp⟩ := hp.overlap hx'
  have h : 0 < 1 - ε ^ 2 / 2 := by linarith
  rw [max_eq_right h.le] at he
  have h1 := H.gate_count le_rfl hL (fun _ ↦ by rw [blocks_cost]; norm_num)
    (blocks_diameter _ _) c p hp hy hx hx' (by positivity) he
  refine lt_of_lt_of_le h1 ?_
  rw [show 32 * n * t ^ 2 = n * (8 * (2 * t) ^ 2) by ring]
  gcongr
  omega

end LGT.AbelianFields

end
