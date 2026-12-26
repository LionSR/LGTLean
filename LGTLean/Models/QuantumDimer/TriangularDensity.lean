/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumDimer.TriangularCut
import Mathlib.Tactic.FieldSimp

/-!
# The largest eigenvalue of the reduced density matrix on a triangular cylinder

A cylinder of the triangular lattice is cut into two halves, and the bonds across the cut belong to
the second half. The reduced density matrix of the Rokhsar–Kivelson state of the first half has one
eigenvalue for each set `S` of vertices of its last row that are covered by dimers across the cut.
Such a vertex `x` is joined to the vertices `x` and `x + 1` of the other side, so the eigenvalue is,
up to the total partition function, the sum over the sets `D ⊆ S` of diagonal dimers of
`Z(S) Z'(S')`, where `S' = (S ∖ D) ∪ (D + 1)` and the two parts of `S'` are disjoint.

If the weights along the two rows at the cut are at least `2`, then the eigenvalue at `S = ∅` is the
largest one. For equal weights this is true in small examples and open; see
`docs/conjectures/dimer_cylinder_cut.md`.

**Scope restriction (weights at the cut):** the sources arXiv:1108.1699v2, lines 616–629, and
arXiv:2601.15377v4, `supplement.tex`, lines 753–757, have the weight `1` along the row. See
`docs/paper-gaps/smp12_ssla26_dimer_cut_weights.tex`.

## Main results

* `LGT.QuantumDimer.Triangular.two_pow_mul_cutPartition_sq_le` — each monomer costs a factor `√2`.
* `LGT.QuantumDimer.Triangular.densityEigenvalue_le` — **the largest eigenvalue.**
-/

noncomputable section

namespace LGT

namespace QuantumDimer

namespace Triangular

attribute [local instance] Classical.propDecidable

variable {L : ℕ} [NeZero L] {n n' : ℕ} {w : Edge L n → ℝ} {w' : Edge L n' → ℝ} {a b a' b' : ℝ}

theorem two_pow_mul_cutPartition_sq_le_of_even (hw : Weights n w a b) (h : 0 < n) (ha : 2 ≤ a)
    (hb : 0 ≤ b) (S : Set (ZMod L)) (hS : Even S.ncard) :
    2 ^ S.ncard * cutPartition n w S ^ 2 ≤ cutPartition n w ∅ ^ 2 := by
  induction hc : S.ncard using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · rw [(Set.ncard_eq_zero (Set.toFinite S)).mp hc, pow_zero, one_mul]
    · obtain ⟨x₀, k, h1, h2⟩ := exists_removable hw h (by linarith) hb S (by
        obtain ⟨m, hm⟩ := hS
        omega)
      have h3 := ih _ (by omega) (S \ {x₀, x₀ + (k : ZMod L)}) (by
        obtain ⟨m, hm⟩ := hS
        exact ⟨m - 1, by omega⟩) rfl
      refine le_trans ?_ h3
      have h4 : 2 * cutPartition n w S ≤ cutPartition n w (S \ {x₀, x₀ + (k : ZMod L)}) :=
        le_trans (mul_le_mul_of_nonneg_right ha (Dimer.partition_nonneg _ hw.nonneg _)) h1
      have h5 : c = (S \ {x₀, x₀ + (k : ZMod L)}).ncard + 2 := by omega
      rw [h5, pow_add]
      have h6 := pow_le_pow_left₀ (mul_nonneg zero_le_two
        (Dimer.partition_nonneg (ends L n) hw.nonneg (remaining n S))) h4 2
      calc _ = 2 ^ (S \ {x₀, x₀ + (k : ZMod L)}).ncard * (2 * cutPartition n w S) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- If the weight along the row at the cut is at least `2`, each monomer costs a factor `√2`. -/
theorem two_pow_mul_cutPartition_sq_le (hL : 2 ≤ L) (hw : Weights n w a b) (h : 0 < n)
    (ha : 2 ≤ a) (hb : 0 ≤ b) (hLn : Even (L * n)) (S : Set (ZMod L)) :
    2 ^ S.ncard * cutPartition n w S ^ 2 ≤ cutPartition n w ∅ ^ 2 := by
  by_cases hS : Even S.ncard
  · exact two_pow_mul_cutPartition_sq_le_of_even hw h ha hb S hS
  · rw [cutPartition_eq_zero_of_odd hL h hLn hS]
    simpa using sq_nonneg (cutPartition n w ∅)

/-- The ends on the second side of the dimers across the cut at `S`, if those at `D` are
diagonal. -/
def otherEnds (S D : Set (ZMod L)) : Set (ZMod L) := S \ D ∪ (· + 1) '' D

/-- **The eigenvalue of the reduced density matrix** at the set `S`, times the total partition
function, if the bonds across the cut belong to the second half and have weight one. The second
half is turned upside down, which reverses the columns. -/
def densityEigenvalue (w : Edge L n → ℝ) (w' : Edge L n' → ℝ) (S : Set (ZMod L)) : ℝ :=
  ∑ D : Set (ZMod L), if D ⊆ S ∧ Disjoint (S \ D) ((· + 1) '' D) then
    cutPartition n w S * cutPartition n' w' (Neg.neg ⁻¹' otherEnds S D) else 0

theorem ncard_otherEnds {S D : Set (ZMod L)} (hD : D ⊆ S)
    (hd : Disjoint (S \ D) ((· + 1) '' D)) : (Neg.neg ⁻¹' otherEnds S D).ncard = S.ncard := by
  have h1 : (Neg.neg ⁻¹' otherEnds S D : Set (ZMod L)) = Neg.neg '' otherEnds S D :=
    (congrFun (Set.image_eq_preimage_of_inverse neg_neg neg_neg) _).symm
  rw [h1, Set.ncard_image_of_injective _ neg_injective, otherEnds,
    Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (add_left_injective 1),
    Set.ncard_sdiff_add_ncard_of_subset hD (Set.toFinite _)]

theorem densityEigenvalue_empty : densityEigenvalue w w' ∅ =
    cutPartition n w ∅ * cutPartition n' w' ∅ := by
  rw [densityEigenvalue, Finset.sum_eq_single ∅]
  · simp [otherEnds]
  · intro D _ hD
    exact ite_eq_right fun h ↦ hD (Set.subset_empty_iff.mp h.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The largest eigenvalue of the reduced density matrix** is the one without dimers across
the cut, if the weights along the rows at the cut are at least `2`. -/
theorem densityEigenvalue_le (hL : 2 ≤ L) (hw : Weights n w a b) (hw' : Weights n' w' a' b')
    (h : 0 < n) (h' : 0 < n') (ha : 2 ≤ a) (ha' : 2 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hLn : Even (L * n)) (hLn' : Even (L * n')) (S : Set (ZMod L)) :
    densityEigenvalue w w' S ≤ densityEigenvalue w w' ∅ := by
  have h0 := Dimer.partition_nonneg (ends L n) hw.nonneg (remaining n ∅)
  have h0' := Dimer.partition_nonneg (ends L n') hw'.nonneg (remaining n' ∅)
  have hterm : ∀ D : Set (ZMod L), D ⊆ S ∧ Disjoint (S \ D) ((· + 1) '' D) →
      2 ^ S.ncard * (cutPartition n w S * cutPartition n' w' (Neg.neg ⁻¹' otherEnds S D)) ≤
        cutPartition n w ∅ * cutPartition n' w' ∅ := by
    intro D hD
    have h1 := two_pow_mul_cutPartition_sq_le hL hw h ha hb hLn S
    have h2 := two_pow_mul_cutPartition_sq_le hL hw' h' ha' hb' hLn' (Neg.neg ⁻¹' otherEnds S D)
    rw [ncard_otherEnds hD.1 hD.2] at h2
    refine le_of_sq_le_sq ?_ (mul_nonneg h0 h0')
    calc _ = (2 ^ S.ncard * cutPartition n w S ^ 2) * (2 ^ S.ncard *
          cutPartition n' w' (Neg.neg ⁻¹' otherEnds S D) ^ 2) := by ring
      _ ≤ cutPartition n w ∅ ^ 2 * cutPartition n' w' ∅ ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hcard : (Finset.univ.filter fun D : Set (ZMod L) ↦
      D ⊆ S ∧ Disjoint (S \ D) ((· + 1) '' D)).card ≤ 2 ^ S.ncard := by
    have h1 : (Finset.univ.filter fun D : Set (ZMod L) ↦ D ⊆ S).card = 2 ^ S.ncard := by
      rw [← Set.ncard_powerset S (Set.toFinite S), Set.ncard_eq_toFinset_card']
      congr 1
      ext D
      simp
    rw [← h1]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun D _ hD ↦ hD.1)
  rw [densityEigenvalue_empty, densityEigenvalue, ← Finset.sum_filter]
  have h2 : (0 : ℝ) < 2 ^ S.ncard := by positivity
  have hle := Finset.sum_le_card_nsmul (Finset.univ.filter fun D : Set (ZMod L) ↦
      D ⊆ S ∧ Disjoint (S \ D) ((· + 1) '' D))
    (fun D ↦ cutPartition n w S * cutPartition n' w' (Neg.neg ⁻¹' otherEnds S D))
    (cutPartition n w ∅ * cutPartition n' w' ∅ / 2 ^ S.ncard) fun D hD ↦ by
      rw [le_div_iff₀ h2, mul_comm]
      exact hterm D (Finset.mem_filter.mp hD).2
  refine hle.trans ?_
  rw [nsmul_eq_mul]
  calc _ ≤ (2 ^ S.ncard : ℝ) * (cutPartition n w ∅ * cutPartition n' w' ∅ / 2 ^ S.ncard) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (div_nonneg (mul_nonneg h0 h0') h2.le)
    _ = _ := by field_simp

end Triangular

end QuantumDimer

end LGT
