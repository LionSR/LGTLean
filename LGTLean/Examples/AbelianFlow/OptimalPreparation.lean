/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.PreparationCost
import LGTLean.Examples.AbelianFlow.GateCount
import LGTLean.Net.SpectralFlow.BlockScale

/-!
# Depth and gate count at the same scale

Above the accuracy-dependent gate diameter, a single circuit attains both
orders simultaneously. The lower bounds on the two resources are independent.
In particular the gate count obstruction allows arbitrary depth.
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
theorem PreparedWithin.mono_diameter {x : 𝓚}
    (h : PreparedWithin x r d n ε) (ht : r ≤ t) : PreparedWithin x t d n ε := by
  obtain ⟨c, hd, hn, p, hp⟩ := h
  obtain ⟨c', he, hd', hn'⟩ := widen_blocks c ht
  refine ⟨c', hd'.trans_le hd, hn'.trans_le hn, p, ?_⟩
  rw [he]
  exact hp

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
