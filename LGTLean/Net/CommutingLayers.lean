/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Circuit.Compile.GateSubstitution
import QICLean.ManyBody.Sites.PairSwap

/-!
# Collecting the one-site unitaries of a circuit at the input

A unitary circuit on a finite set of sites consists of layers, and each layer contains gates on
disjoint cells and unitaries on the single remaining sites. In the count of depth and gates
(`QuantumCircuit.UnitaryCircuit.depth`, `gateCount`) the one-site unitaries are free. This file
moves all of them to the input: if every cell of the geometry `Γ` has positive cost, the operator of
a circuit `c` is

`phase · (∏ U ∈ l₁, U) ⋯ (∏ U ∈ l_k, U) · ⨂_s u_s`

with one-site unitaries `u_s` and `k ≤ c.depth` lists `l_j` of commuting unitaries, each supported
on one cell, whose total length is at most the number of gates of `c`. To pass a gate `U` across a
product `W` of one-site unitaries it is replaced by `W U W⁻¹`, which has the same support.

## Main definitions

* `QuantumCircuit.UnitaryCircuit.CommutingLayer`: a list of commuting unitaries on single cells.

## Main results

* `QuantumCircuit.UnitaryCircuit.split_onsite`: the step for one layer.
* `QuantumCircuit.UnitaryCircuit.commuting_layers`: the normal form of a circuit.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.UnitaryCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {Γ : Geometry S}

local notation "𝓜" => Matrix (Config X) (Config X) ℂ

/-- The matrices in the list `l` commute pairwise, and each is unitary and supported on one cell of
`Γ`. -/
def CommutingLayer (Γ : Geometry S) (X : S → Type) [∀ s, Fintype (X s)]
    [∀ s, DecidableEq (X s)] (l : List (Matrix (Config X) (Config X) ℂ)) : Prop :=
  l.Pairwise Commute ∧ ∀ U ∈ l,
    U ∈ unitaryGroup _ ℂ ∧ ∃ b, U ∈ supportedOperators X (Γ.cell b)

/-- Let every cell have positive cost, let `L` be a unitary layer with the operator `K`, and let
`u s` be one-site unitaries. Then `(⨂ u s) K = (∏ U ∈ l, U) (⨂ v s)` with one-site unitaries `v s`
and a list `l` of commuting unitaries on single cells, whose length is at most the number of gates
of `L`, and which is empty if `L` has depth zero. -/
theorem split_onsite (hp : ∀ b, 0 < Γ.cost b)
    {L : Layer Γ KrausGate X X} (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary)
    (i : L.Index) {u : (s : S) → Matrix (X s) (X s) ℂ} (hu : ∀ s, u s ∈ unitaryGroup _ ℂ) :
    ∃ (l : List 𝓜) (v : (s : S) → Matrix (X s) (X s) ℂ), CommutingLayer Γ X l ∧
      l.length ≤ L.gateCount ∧ (L.depth = 0 → l = []) ∧
        (∀ s, v s ∈ unitaryGroup _ ℂ) ∧
        piKronecker u * L.kraus KrausGate.ev i = l.prod * piKronecker v := by
  let f := fun c : L.cells ↦
    ManyBody.place (Γ.cell c) (KrausGate.ev (L.gate c) (i.1 c))
  have hU := piKronecker_mem_unitaryGroup hu
  let α := Unitary.conjStarAlgAut ℂ 𝓜 ⟨piKronecker u, hU⟩
  let l := (univ : Finset L.cells).toList
  have hl := nodup_toList (univ : Finset L.cells)
  have hf (c : L.cells) : α (f c) ∈ supportedOperators X (Γ.cell c) :=
    piKronecker_mul_mul_conjTranspose_mem_supportedOperators
      (m := u) (fun s _ ↦ (hu s).2) (place_mem_supportedOperators _)
  refine ⟨(l.map f).map α, fun s ↦ u s * L.onsiteOp i s, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map, List.pairwise_map]
    refine hl.imp fun {c d} hcd ↦ commute_of_mem_supportedOperators_of_disjoint (hf c) (hf d) ?_
    exact L.pairwiseDisjoint c.property d.property (fun h ↦ hcd (Subtype.ext h))
  · intro U h
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hA
    have hfc : f c ∈ unitaryGroup _ ℂ :=
      place_mem_unitaryGroup (Layer.ev_gate_mem_unitaryGroup hL i c)
    exact ⟨mul_mem (mul_mem hU hfc) (Unitary.star_mem hU), c, hf c⟩
  · rw [Layer.gateCount_eq_sum]
    simp only [List.length_map, l, length_toList, card_univ, Fintype.card_coe]
    exact (by simpa using
      (sum_le_sum fun b (_ : b ∈ L.cells) ↦ show 1 ≤ Γ.cost b from hp b))
  · intro h
    have hnil : L.cells = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := ne_empty_iff_nonempty.1 hne
      rw [Layer.depth, ite_eq_left (show (L.cells.filter _).Nonempty from
        ⟨b, mem_filter.2 ⟨hb, hp b⟩⟩)] at h
      contradiction
    have : l.length = 0 := by simp [l, hnil]
    rw [List.length_eq_zero_iff.1 this]
    rfl
  · intro s
    exact mul_mem (hu s) (Layer.onsiteOp_mem_unitaryGroup hL i s)
  · rw [L.kraus_eq_prod_place_mul_piKronecker KrausGate.ev l hl
        (fun c ↦ mem_toList.2 (mem_univ c)), ← map_list_prod, ← piKronecker_mul,
      Unitary.conjStarAlgAut_apply]
    change piKronecker u * ((l.map f).prod * piKronecker (L.onsiteOp i)) = _
    simp only [mul_assoc, ← mul_assoc (star (piKronecker u)), hU.1, Matrix.one_mul]

/-- **Normal form of a circuit.** If every cell has positive cost, the operator of a unitary circuit
`c` is its phase times a product of at most `c.depth` commuting layers times a tensor product of
one-site unitaries. The layers contain at most `c.gateCount` matrices in total. The lists are in the
order of the matrix product, so the last layer acts first, directly after the one-site unitaries. -/
theorem commuting_layers (hp : ∀ b, 0 < Γ.cost b) (c : UnitaryCircuit Γ X) :
    ∃ (ls : List (List 𝓜)) (u : (s : S) → Matrix (X s) (X s) ℂ),
      (∀ l ∈ ls, CommutingLayer Γ X l) ∧ ls.length ≤ c.depth ∧
      (ls.map List.length).sum ≤ c.gateCount ∧ (∀ s, u s ∈ unitaryGroup _ ℂ) ∧
      c.op = c.phase • ((ls.map List.prod).prod * piKronecker u) := by
  obtain ⟨Ls, hLs, μ, hμ⟩ := c
  induction Ls with
  | nil =>
    refine ⟨[], fun _ ↦ 1, by simp, Nat.zero_le _, Nat.zero_le _, fun _ ↦ one_mem _, ?_⟩
    rw [piKronecker_one, List.map_nil, List.prod_nil, Matrix.mul_one]
    rfl
  | cons L Ls ih =>
    have hL := hLs L List.mem_cons_self
    have hLs' : ∀ L' ∈ Ls, L'.Forall KrausGate.ev KrausFamily.IsUnitary :=
      fun L' hL' ↦ hLs L' (List.mem_cons_of_mem L hL')
    let T : UnitaryCircuit Γ X := ⟨Ls, hLs', μ, hμ⟩
    obtain ⟨ls, u, hs, hd, hn, hu, he⟩ := ih hLs'
    obtain ⟨i⟩ := Layer.nonempty_unique_index_of_forall_isUnitary hL
    obtain ⟨l, v, hl, hn', hd', hv, h⟩ := split_onsite hp hL i.default hu
    have hb : ∃ b : List (List 𝓜), (∀ t ∈ b, CommutingLayer Γ X t) ∧
        b.length ≤ L.depth ∧ (b.map List.length).sum ≤ L.gateCount ∧
          (b.map List.prod).prod = l.prod := by
      by_cases h0 : L.depth = 0
      · exact ⟨[], by simp, Nat.zero_le _, Nat.zero_le _, by simp [hd' h0]⟩
      · exact ⟨[l], by simpa, Nat.one_le_iff_ne_zero.2 h0, by simpa, by simp⟩
    obtain ⟨b, hb, hb', hb'', hb'''⟩ := hb
    have hc : (⟨L :: Ls, hLs, μ, hμ⟩ : UnitaryCircuit Γ X) = (ofLayer L hL).comp T := by
      simp [comp, ofLayer, T]
    rw [hc, depth_comp, gateCount_comp, depth_ofLayer, gateCount_ofLayer]
    refine ⟨ls ++ b, v, fun t ht ↦ (List.mem_append.1 ht).elim (hs t) (hb t), ?_, ?_, hv, ?_⟩
    · rw [List.length_append, Nat.add_comm]
      exact Nat.add_le_add hb' hd
    · rw [List.map_append, List.sum_append, Nat.add_comm]
      exact Nat.add_le_add hb'' hn
    · rw [op_comp, op_ofLayer L hL i.default, show T.op = _ from he,
        List.map_append, List.prod_append, hb''', Matrix.smul_mul, mul_assoc, h, mul_assoc]
      simp [comp, ofLayer, T]

end QuantumCircuit.UnitaryCircuit

end
