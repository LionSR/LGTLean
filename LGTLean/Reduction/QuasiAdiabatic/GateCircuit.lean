/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.Circuit

/-!
# Circuits of gates on balls

A circuit of range `ρ` on a system with the supports `S(k)` has one unitary gate `G_k` for every
support, localized in the region reached from `S(k)` in fewer than `ρ` steps through overlapping
supports, and a schedule that puts the gates into layers, such that the gates of a layer act on
disjoint regions (`ManyBody.LocalNet.GateCircuit`). The number of layers is the depth of the circuit.

The evolution of time one under a sum of local generators, one for every support, is such a circuit
up to an error that decreases faster than exponentially with the range
(`ManyBody.LocalNet.IsLocalFamily.exists_gateCircuit`). An element that commutes with all generators
commutes with every gate.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`. The
bounds are the library's own.

## Main definitions

* `ManyBody.LocalNet.GateCircuit` — a circuit of gates on balls, in layers.
* `ManyBody.LocalNet.GateCircuit.op` — its unitary.

## Main results

* `ManyBody.LocalNet.GateCircuit.commute_gate` — the gates of a layer commute.
* `ManyBody.LocalNet.IsLocalFamily.exists_gateCircuit` — **the circuit of a local evolution**.
-/

open Finset

noncomputable section

namespace ManyBody

namespace LocalNet

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V K : Type*} [DecidableEq V] [DecidableEq K]

section GateCircuit

/-- **A circuit of gates of range `ρ`**: one unitary gate for every support `S(k)`, localized in the
region reached from `S(k)` in fewer than `ρ` steps, and a schedule of the gates in layers of gates
with disjoint regions. -/
structure GateCircuit (𝔄 : LocalNet ℂ V 𝒜) (S : K → Finset V) [IsLocallyFinite S] (ρ : ℕ) where
  /-- the gate of the support `S(k)` -/
  gate : K → 𝒜
  /-- the gates are unitary -/
  gate_mem_unitary : ∀ k, gate k ∈ unitary 𝒜
  /-- the gates are localized in balls -/
  gate_mem_region : ∀ k, gate k ∈ 𝔄.region (ballRegion S (S k) ρ)
  /-- the layers; the last one acts first -/
  layers : List (List K)
  /-- every gate occurs in one layer, and the gates of a layer act on disjoint regions -/
  isSchedule : IsSchedule S ρ layers

namespace GateCircuit

variable {𝔄 : LocalNet ℂ V 𝒜} {S : K → Finset V} [IsLocallyFinite S] {ρ : ℕ}

/-- **The depth of a circuit**: the number of its layers. -/
def depth (C : GateCircuit 𝔄 S ρ) : ℕ :=
  C.layers.length

/-- **The unitary of a circuit**: the product of its layers. -/
def op (C : GateCircuit 𝔄 S ρ) : 𝒜 :=
  (C.layers.map fun l ↦ (l.map C.gate).prod).prod

theorem op_eq_prod (C : GateCircuit 𝔄 S ρ) : C.op = (C.layers.flatten.map C.gate).prod := by
  rw [op, List.map_flatten, List.prod_flatten, List.map_map]
  rfl

theorem op_mem_unitary (C : GateCircuit 𝔄 S ρ) : C.op ∈ unitary 𝒜 := by
  rw [op_eq_prod]
  exact Submonoid.list_prod_mem _ fun A hA ↦
    (List.mem_map.1 hA).elim fun k h ↦ h.2 ▸ C.gate_mem_unitary k

/-- An element that commutes with the gates commutes with the circuit. -/
theorem commute_op (C : GateCircuit 𝔄 S ρ) {B : 𝒜} (hB : ∀ k, Commute B (C.gate k)) :
    Commute B C.op := by
  rw [op_eq_prod]
  exact Commute.list_prod_right _ _ fun A hA ↦ (List.mem_map.1 hA).elim fun k h ↦ h.2 ▸ hB k

/-- **The gates of a layer commute**, and can be applied in parallel. -/
theorem commute_gate (C : GateCircuit 𝔄 S ρ) {l : List K} (hl : l ∈ C.layers) :
    l.Pairwise fun j k ↦ Commute (C.gate j) (C.gate k) :=
  (C.isSchedule.disjoint l hl).imp fun {j k} h ↦
    𝔄.commute_of_disjoint h (C.gate_mem_region j) (C.gate_mem_region k)

end GateCircuit

end GateCircuit

namespace IsLocalFamily

variable {𝔄 : LocalNet ℂ V 𝒜} {S T : K → Finset V} {L : K → ℝ → 𝒜} {w : ℝ}
  [IsLocallyFinite S] [IsLocallyFinite T]

omit [DecidableEq V] in
/-- The circuit with one gate for every term of a list without repetitions, as a product over the
list. -/
private theorem exists_localCircuit_eq (r : ℕ) {l : List K} (hl : l.Nodup) : ∃ G : K → 𝒜,
    (∀ k, ∃ F : Finset K, G k = addGate L (F ∩ ball T (T k) r) k 1) ∧
      localCircuit T L r l = (l.map G).prod := by
  induction l with
  | nil => exact ⟨fun k ↦ addGate L (∅ ∩ ball T (T k) r) k 1, fun k ↦ ⟨∅, rfl⟩, rfl⟩
  | cons k l ih =>
    obtain ⟨G, h1, h2⟩ := ih (List.nodup_cons.1 hl).2
    refine ⟨Function.update G k (addGate L (l.toFinset ∩ ball T (T k) r) k 1), fun j ↦ ?_, ?_⟩
    · by_cases hj : j = k
      · subst hj
        exact ⟨l.toFinset, Function.update_self ..⟩
      · rw [Function.update_of_ne hj]
        exact h1 j
    · rw [localCircuit, h2, List.map_cons, List.prod_cons, Function.update_self]
      refine congrArg _ (congrArg _ (List.map_congr_left fun j hj ↦ ?_))
      rw [Function.update_of_ne]
      rintro rfl
      exact (List.nodup_cons.1 hl).1 hj

/-- **The circuit of a local evolution.** Let `L_k(s)`, `0 ≤ s ≤ 1`, be self-adjoint generators in the
regions `T(k)` with norms at most `w`, let every `T(k)` meet at most `b` of these regions, and let
`U` be the propagator of `Σ_k L_k(s)`. Let the balls of radius `r` of the `T(k)` be contained in the
balls of radius `ρ` of the `S(k)`, and let every one of the latter meet at most `m` of them. Then
there is a circuit of range `ρ` and depth `m + 1` with

`‖U(1) - C‖ ≤ |K| 2 w b (2 b² w)^r / (r+1)!`,

and its gates commute with everything that commutes with the generators. -/
theorem exists_gateCircuit [Fintype K] (h : IsLocalFamily 𝔄 T L w)
    (hcl : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜))
    (hst : ∀ Y, ∀ A ∈ 𝔄.region Y, star A ∈ 𝔄.region Y) {b : ℕ} (hb : ∀ j, (near T j).card ≤ b)
    {r ρ m : ℕ} (hρ : ∀ k, ballRegion T (T k) r ⊆ ballRegion S (S k) ρ)
    (hm : ∀ k, (univ.filter fun l ↦
      ¬Disjoint (ballRegion S (S k) ρ) (ballRegion S (S l) ρ)).card ≤ m)
    {U : ℝ → 𝒜} (hU : IsPropagator (fun s ↦ ∑ k, L k s) U) :
    ∃ C : GateCircuit 𝔄 S ρ, C.depth = m + 1 ∧
      (∀ B, (∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute B (L k s)) → ∀ k, Commute B (C.gate k)) ∧
        ‖U 1 - C.op‖ ≤
          Fintype.card K * (2 * w * b * ((2 * (b ^ 2 * w)) ^ r / (r + 1).factorial)) := by
  obtain ⟨layers, hlen, hsch⟩ := exists_isSchedule hm
  obtain ⟨G, hG, hprod⟩ := exists_localCircuit_eq (T := T) (L := L) r hsch.nodup
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have huniv : layers.flatten.toFinset = univ :=
    eq_univ_iff_forall.2 fun k ↦ List.mem_toFinset.2 (hsch.mem k)
  let C : GateCircuit 𝔄 S ρ :=
    { gate := G
      gate_mem_unitary := fun k ↦ by
        obtain ⟨F, hF⟩ := hG k
        rw [hF]
        exact h.addGate_mem_unitary _ k h1I
      gate_mem_region := fun k ↦ by
        obtain ⟨F, hF⟩ := hG k
        rw [hF]
        exact 𝔄.mem_region_of_subset (hρ k) (h.addGate_mem_ballRegion hcl hst F k r)
      layers := layers
      isSchedule := hsch }
  refine ⟨C, hlen, fun B hB k ↦ ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hG k
    change Commute B (G k)
    rw [hF]
    exact h.commute_addGate (fun j _ ↦ hB j) h1I
  · have h1 := h.norm_partialFlow_sub_localCircuit_le hb r hsch.nodup
    have h2 : U 1 = partialFlow L univ 1 :=
      hU.eqOn (h.isPropagator univ) (h.continuousOn_sum univ) h1I
    have h3 : layers.flatten.length = Fintype.card K := by
      rw [← List.toFinset_card_of_nodup hsch.nodup, huniv, card_univ]
    rw [huniv, h3, hprod] at h1
    rw [h2, GateCircuit.op_eq_prod]
    exact h1

end IsLocalFamily

end LocalNet

end ManyBody
