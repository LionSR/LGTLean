/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LocalComparison
import QICLean.Circuit.Model.UnitaryRegion

/-!
# A layer of separated block gates

The comparison ball of each site meets at most one block. Cancel the gate on that
block. The remaining unitary lives entirely outside the comparison ball. This gives
one weighted tail estimate for the entire layer, irrespective of the number of gates.
Depth, phases and gate count are those of QICLean's unitary circuits.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V : Type} [DecidableEq V] {ι : Type}

/-- No comparison ball can meet two pieces of this partition. -/
def Separated (B : V → Finset V) (I : Finset ι) (T : ι → Finset V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, Disjoint (T i) (B x) ∨ Disjoint (T j) (B x)

/-- The circuit geometry has nonempty cells and supplies all the allowed nonempty
blocks as single gates of cost at most one. -/
structure HasBlocks (Γ : QuantumCircuit.Geometry V) (P : Finset V → Prop) : Prop where
  nonempty : ∀ b, (Γ.cell b).Nonempty
  gate : ∀ S, P S → S.Nonempty → ∃ b, Γ.cell b = S ∧ Γ.cost b ≤ 1

variable [Fintype V] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Γ : QuantumCircuit.Geometry V} [∀ v, Nonempty (X v)]
  {B : V → Finset V} {ω : V → V → ℝ} {E δ τ : ℝ} {P : Finset V → Prop}
  {W : Finset V → Matrix (Config X) (Config X) ℂ}

/-- Implement any unitary supported on one nonempty block. -/
theorem HasBlocks.single (hΓ : HasBlocks Γ P) {S : Finset V} (hS : P S) (hne : S.Nonempty)
    {U : Matrix (Config X) (Config X) ℂ} (hu : U ∈ supportedOperators X S)
    (hU : U ∈ unitary (Matrix (Config X) (Config X) ℂ)) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn S ∧ c.op = U ∧ c.depth ≤ 1 ∧ c.gateCount ≤ 1 := by
  obtain ⟨b, rfl, hc⟩ := hΓ.gate S hS hne
  obtain ⟨Z, rfl⟩ := exists_eq_place_of_mem_supportedOperators hu
  have hz := place_mem_unitaryGroup_iff.mp hU
  exact ⟨UnitaryCircuit.gate b Z hz, isIn_gate b Z hz Subset.rfl,
    op_gate b Z hz, depth_gate_le b Z hz,
    (gateCount_gate b Z hz).trans_le hc⟩

private theorem batch_aux (hΓ : HasBlocks Γ P) (hB : ∀ x, x ∈ B x)
    (h : IsLocalAction B ω E δ W) {I : Finset ι} {T : ι → Finset V}
    (hS : Separated B I T) (hT : ∀ i ∈ I, P (T i)) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn (I.biUnion T) ∧ c.depth ≤ 1 ∧ c.gateCount ≤ I.card ∧
      ∀ x, ∃ R, I.biUnion T ∩ B x = R ∩ B x ∧
        star (W R) * c.op ∈ supportedOperators X (B x)ᶜ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨UnitaryCircuit.id Γ X, isIn_id _, by simp, by simp, fun x ↦ ⟨∅, by simp, ?_⟩⟩
    rw [op_id, mul_one]
    exact star_mem (supportedOperators_mono (empty_subset _) (h.mem ∅))
  | @insert i I hi ih =>
    obtain ⟨c, hc, hd, hg, hl⟩ := ih
      (fun j hj k hk ↦ hS j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj ↦ hT j (mem_insert_of_mem hj))
    rw [biUnion_insert, card_insert_of_notMem hi]
    by_cases he : (T i).Nonempty
    · obtain ⟨u, hu, hop, hdu, hgu⟩ := hΓ.single (hT i (mem_insert_self ..)) he
        (h.mem (T i)) (h.isUnitary (T i))
      have hs (j) (hj : j ∈ I) := hS i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun hij ↦ hi (hij ▸ hj))
      have hh : Disjoint (I.biUnion T) (T i) := by
        rw [disjoint_biUnion_left]
        intro j hj
        refine disjoint_left.2 fun x hx hx' ↦ ?_
        rcases hs j hj x with h1 | h2
        · exact disjoint_left.1 h1 hx' (hB x)
        · exact disjoint_left.1 h2 hx (hB x)
      refine ⟨c.par u hc hu hh, (isIn_par hh hc hu).mono (by rw [union_comm]),
        (depth_par_le hh hc hu).trans (max_le hd hdu), ?_, fun x ↦ ?_⟩
      · rw [gateCount_par hh hc hu hΓ.nonempty]
        exact Nat.add_le_add hg hgu
      rw [op_par hh hc hu hΓ.nonempty, hop]
      by_cases hx : Disjoint (T i) (B x)
      · obtain ⟨R, hR, hy⟩ := hl x
        refine ⟨R, ?_, ?_⟩
        · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hx, empty_union, hR]
        rw [← mul_assoc]
        exact mul_mem hy (supportedOperators_mono
          (fun v hv ↦ mem_compl.2 (disjoint_left.1 hx hv)) (h.mem (T i)))
      · have hj : Disjoint (I.biUnion T) (B x) :=
          (disjoint_biUnion_left ..).2 fun j hj ↦ (hs j hj x).resolve_left hx
        refine ⟨T i, ?_, ?_⟩
        · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hj, union_empty]
        have hm := op_mem_supportedOperators hc
        rw [(commute_of_mem_supportedOperators_of_disjoint hm (h.mem (T i)) hh).eq,
          ← mul_assoc, Unitary.star_mul_self_of_mem (h.isUnitary _), one_mul]
        exact supportedOperators_mono (fun v hv ↦ mem_compl.2 (disjoint_left.1 hj hv)) hm
    · rw [not_nonempty_iff_eq_empty.1 he, empty_union]
      exact ⟨c, hc, hd, hg.trans (Nat.le_succ _), hl⟩

/-- **Parallel approximation with one charge for the entire layer.** -/
theorem batch (hΓ : HasBlocks Γ P) (hB : ∀ x, x ∈ B x)
    (ht : ∀ x, ∑ y ∈ (B x)ᶜ, ω x y ≤ τ) (h : IsLocalAction B ω E δ W)
    {I : Finset ι} {T : ι → Finset V} (hS : Separated B I T) (hT : ∀ i ∈ I, P (T i)) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn (I.biUnion T) ∧ c.depth ≤ 1 ∧ c.gateCount ≤ I.card ∧
      ∀ x {C : ℝ} {O : Matrix (Config X) (Config X) ℂ}, 0 ≤ C → HasTail (matrixNet X) (ω x) C O →
        ‖act c.op O - act (W (I.biUnion T ∩ B x)) O‖ ≤ (τ + δ) * C := by
  obtain ⟨c, hc, hd, hg, hl⟩ := batch_aux hΓ hB h hS hT
  refine ⟨c, hc, hd, hg, ?_⟩
  intro x C O hC hO
  obtain ⟨R, hr, hy⟩ := hl x
  have hu : star (W R) * c.op ∈ unitary (Matrix (Config X) (Config X) ℂ) :=
    mul_mem (Unitary.star_mem (h.isUnitary _)) c.op_mem_unitaryGroup
  have hm := hO _ _ (mem_matrixNet_region.2 hy)
  rw [CStarRing.norm_of_mem_unitary hu, mul_one] at hm
  rw [hr, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (act (W R) O) _).trans
    (add_le_add ?_ (h.test R x hC hO).2.2)
  rw [← norm_act_sub (Unitary.star_mem (h.isUnitary R)), ← act_mul, ← act_mul,
    Unitary.star_mul_self_of_mem (h.isUnitary R),
    show act (1 : Matrix (Config X) (Config X) ℂ) O = O by
      simp [act], norm_act_sub_self hu, mul_comm τ]
  exact hm.trans (mul_le_mul_of_nonneg_left (ht x) hC)

end ManyBody.SpectralFlow.Regional

end
