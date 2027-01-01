/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingIsolation

/-!
# Exact simultaneous algebra on bipartite branching graphs

Use shortest paths in the Johnson graph directly. Until the last step a path
from a configuration to its complement avoids complement coincidences. The
last bracket gives differences of the missing planes. This avoids choices of
a quotient spanning tree, including for the six middle configurations on four
sites. Move to QICLean with HoppingGraph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {f : V → Bool} {S T U : Finset V}

theorem plane_chain (hst : S ≠ T) (htu : T ≠ U) : ⁅plane S T, plane T U⁆ = plane S U :=
  (isUnits_localUnit _).lie_chain (Finset.subset_univ _) (Finset.subset_univ _)
    (Finset.subset_univ _) hst htu

theorem plane_swap (S T : Finset V) : plane T S = -plane S T := unitRot_swap _ _ _

private theorem plane_disjoint {W : Finset V} (hsu : S ≠ U) (hsw : S ≠ W)
    (htu : T ≠ U) (htw : T ≠ W) : ⁅plane S T, plane U W⁆ = 0 :=
  (isUnits_localUnit _).lie_disjoint (Finset.subset_univ _) (Finset.subset_univ _)
    (Finset.subset_univ _) (Finset.subset_univ _) hsu hsw htu htw

theorem ne_holes [Nonempty V] (S : Finset V) : S ≠ Sᶜ := by
  intro e
  obtain ⟨x⟩ := ‹Nonempty V›
  have := Finset.ext_iff.mp e x
  simp at this

private theorem flip_ne (h : S ≠ Tᶜ) : Sᶜ ≠ T := fun e ↦ h (by rw [← e, compl_compl])

/-- The two lifts do not meet when the three orbits are distinct. -/
theorem paired_chain [Nonempty V] (f : V → Bool) (hst : S ≠ T) (htu : T ≠ U)
    (hst' : S ≠ Tᶜ) (htu' : T ≠ Uᶜ) (hsu' : S ≠ Uᶜ) :
    ⁅paired f S T, paired f T U⁆ = paired f S U := by
  have st : Sᶜ ≠ Tᶜ := fun h ↦ hst (compl_injective h)
  have tu : Tᶜ ≠ Uᶜ := fun h ↦ htu (compl_injective h)
  have co : phase f T * phase f U * (phase f S * phase f T) = phase f S * phase f U := by
    calc
      _ = phase f S * phase f U * (phase f T * phase f T) := by ring
      _ = _ := by rw [phase_sq, mul_one]
  simp only [paired, add_lie, lie_add, lie_smul, smul_lie, plane_chain hst htu,
    plane_chain st tu, plane_disjoint hst' hsu' (ne_holes T) htu',
    plane_disjoint (flip_ne hst') (flip_ne hsu') (ne_holes T).symm (flip_ne htu'),
    smul_zero, zero_add, add_zero, smul_smul, co]

omit [Fintype V] in
private theorem replace_sdiff_card_lt {i j : V} (hiS : i ∈ S) (hiT : i ∉ T) (hjT : j ∈ T) :
    ((insert j (S.erase i)) \ T).card < (S \ T).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp hm with rfl | he
    · exact (hn hjT).elim
    · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp he).2, hn⟩
  · intro h
    have hm := Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩))
    rcases Finset.mem_insert.mp hm.1 with h | he
    · exact hiT (h.symm ▸ hjT)
    · exact Finset.notMem_erase i S he

/-- Every pair in a sector except possibly a complementary pair. -/
theorem paired_mem {S T : Finset V} (hG : G.Connected) (hB : Branching G) (hn : 3 ≤ Fintype.card V)
    (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (hc : S.card = T.card) (h : S ≠ Tᶜ) : paired f S T ∈ algebra G := by
  have := hG.nonempty
  by_cases hst : S = T
  · subst T
    simp [paired, plane, localRot, unitRot_self]
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp
    (show ¬ S ⊆ T from fun e ↦ hst (Finset.eq_of_subset_of_card_le e hc.ge))
  obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp
    (show ¬ T ⊆ S from fun e ↦ hst (Finset.eq_of_subset_of_card_le e hc.le).symm)
  have hij : i ≠ j := fun e ↦ hiT (e.symm ▸ hjT)
  let U := insert j (S.erase i)
  have hu : U.card = T.card := by
    rw [show U = insert j (S.erase i) from rfl, Finset.card_insert_of_notMem
      (fun hj ↦ hjS (Finset.mem_of_mem_erase hj)),
      Finset.card_erase_add_one hiS, hc]
  have first : paired f S U ∈ algebra G := paired_edge hG hB hn hf hiS hjS rfl
  by_cases he : U = T
  · rwa [← he]
  have hut : U ≠ Tᶜ := by
    intro e
    have := Finset.ext_iff.mp e j
    simp [U, hjT] at this
  have hsu : S ≠ Uᶜ := by
    intro e
    have p := pair_compl_zero hn hij S
    have eq : Sᶜ = U := by rw [e, compl_compl]
    rw [eq, ← dressed_zero hij] at p
    simp [dressed, move, U, hiS, hjS, phase] at p
  have hne : S ≠ U := fun e ↦ hjS (e.symm ▸ (show j ∈ U from Finset.mem_insert_self _ _))
  rw [← paired_chain f hne he hsu hut h]
  exact (algebra G).lie_mem first (paired_mem hG hB hn hf hu hut)
termination_by (S \ T).card
decreasing_by exact replace_sdiff_card_lt hiS hiT hjT

/-- The normalized rotation within a complement pair, symmetrized. -/
def axis (f : V → Bool) (S : Finset V) := phase f S • paired f S Sᶜ

theorem axis_eq (f : V → Bool) (S : Finset V) :
    axis f S = (phase f S - phase f Sᶜ) • plane S Sᶜ := by
  rw [axis, paired, compl_compl, plane_swap S Sᶜ, smul_add, smul_neg, smul_neg, smul_smul,
    ← mul_assoc, phase_sq, one_mul, sub_smul, sub_eq_add_neg]

/-- The two lifts meet at the final step to the complement. This bracket
produces a difference, which is essential in the complex case. -/
theorem axis_bracket [Nonempty V] (f : V → Bool) (hst : S ≠ T) (h : S ≠ Tᶜ) :
    phase f S • ⁅paired f S T, paired f T Sᶜ⁆ = axis f S - axis f T := by
  have ht := (flip_ne h).symm
  have h₁ : ⁅plane S T, plane Tᶜ S⁆ = plane T Tᶜ := by
    rw [← lie_skew, plane_chain h.symm hst, plane_swap T Tᶜ, neg_neg]
  have h₂ : ⁅plane Sᶜ Tᶜ, plane T Sᶜ⁆ = -plane T Tᶜ := by
    rw [← lie_skew, plane_chain ht (show Sᶜ ≠ Tᶜ from fun e ↦ hst (compl_injective e))]
  have h₃ : ⁅plane Sᶜ Tᶜ, plane Tᶜ S⁆ = -plane S Sᶜ := by
    rw [plane_chain (show Sᶜ ≠ Tᶜ from fun e ↦ hst (compl_injective e)) h.symm, plane_swap]
  have e : phase f S * phase f Sᶜ = phase f T * phase f Tᶜ := by rw [phase_compl, phase_compl]
  rw [axis_eq, axis_eq]
  simp only [paired, compl_compl, add_lie, lie_add, lie_smul, smul_lie, h₁, h₂, h₃,
    plane_chain hst ht]
  ext X Y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  linear_combination
    (phase f T * plane T Tᶜ X Y) * e +
      (phase f Tᶜ * plane T Tᶜ X Y - phase f Sᶜ * plane S Sᶜ X Y) * phase_sq f T -
      (phase f T * plane T Tᶜ X Y + phase f T ^ 2 * phase f Sᶜ * plane S Sᶜ X Y) * phase_sq f S

theorem axis_sub_mem (hG : G.Connected) (hB : Branching G) (hn : 3 ≤ Fintype.card V)
    (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (hc : S.card = T.card) (hm : S.card = Sᶜ.card) :
    axis f S - axis f T ∈ algebra G := by
  have := hG.nonempty
  by_cases e : S = T
  · rw [e, sub_self]
    exact (algebra G).zero_mem
  by_cases h : S = Tᶜ
  · rw [h, axis_eq, axis_eq, compl_compl, plane_swap T Tᶜ, smul_neg,
      ← neg_smul, neg_sub, sub_self]
    exact (algebra G).zero_mem
  rw [← axis_bracket f e h]
  refine (algebra G).smul_mem _ ((algebra G).lie_mem (paired_mem hG hB hn hf hc h)
    (paired_mem hG hB hn hf (hc.symm.trans hm) ?_))
  rwa [compl_compl, ne_comm]

variable {A : Matrix (Finset V) (Finset V) ℝ}

private theorem sum_plane (hA : Aᵀ = -A) :
    ∑ S, ∑ T, A S T • plane S T = (2 : ℝ) • A := by
  ext U W
  have e : A W U = - A U W := congrFun (congrFun hA U) W
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, plane_apply, mul_sub,
    Finset.sum_sub_distrib, ite_and, mul_ite, mul_one, mul_zero]
  simp [e]
  ring

private theorem sum_paired (hA : Aᵀ = -A) (h : Respects f A) :
    ∑ S, ∑ T, A S T • paired f S T = (4 : ℝ) • A := by
  have e : ∑ S, ∑ T, A S T • ((phase f S * phase f T) • plane Sᶜ Tᶜ) =
      ∑ S, ∑ T, A S T • plane S T := by
    refine Fintype.sum_equiv (holes V) _ _ fun S ↦ ?_
    refine Fintype.sum_equiv (holes V) _ _ fun T ↦ ?_
    change _ = A Sᶜ Tᶜ • plane Sᶜ Tᶜ
    rw [smul_smul, h, mul_comm]
  simp only [paired, smul_add, Finset.sum_add_distrib, e, sum_plane hA]
  rw [← add_smul]
  norm_num

/-- **The complete bipartite branching classification**, in intrinsic real
coordinates. There is no compatibility condition between different pairs of
weights. In the middle sector the second equation imposes the missing trace
condition, including when signed complement is a complex structure. -/
theorem mem_iff (hG : G.Connected) (hB : Branching G) (hn : 3 ≤ Fintype.card V)
    (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j) :
    A ∈ algebra G ↔ A ∈ numberLie V ∧ Respects f A ∧ twist f A = 0 := by
  refine ⟨fun h ↦ ⟨le_number G h, upper hn hf h⟩, ?_⟩
  rintro ⟨hA, h, hz⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset V, ∀ S : Finset V, S.card = Sᶜ.card → S.card = U.card := by
    by_cases hm : ∃ S : Finset V, S.card = Sᶜ.card
    · obtain ⟨U, hu⟩ := hm
      refine ⟨U, fun S hs ↦ ?_⟩
      have := Finset.card_add_card_compl U
      have := Finset.card_add_card_compl S
      lia
    · exact ⟨∅, fun S hs ↦ (hm ⟨S, hs⟩).elim⟩
  let D (S T : Finset V) := if T = Sᶜ then (A S T * phase f S) • axis f U else 0
  have d : ∑ S, ∑ T, D S T = 0 := by
    simp only [D, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_smul]
    simp_rw [mul_comm (A _ _)]
    rw [show ∑ S, phase f S * A S Sᶜ = 0 from hz, zero_smul]
  have key : ∑ S, ∑ T, (A S T • paired f S T - D S T) ∈ algebra G := by
    refine Submodule.sum_mem (algebra G).toSubmodule fun S _ ↦
      Submodule.sum_mem _ fun T _ ↦ ?_
    by_cases hc : S.card = T.card
    · by_cases hm : T = Sᶜ
      · subst T
        have hmem := (algebra G).smul_mem (A S Sᶜ * phase f S)
          (axis_sub_mem hG hB hn hf (hU S hc) hc)
        rw [smul_sub, show axis f S = phase f S • paired f S Sᶜ from rfl, smul_smul,
          mul_assoc, phase_sq, mul_one] at hmem
        simpa [D] using hmem
      · have ht := fun e : S = Tᶜ ↦ hm (by rw [e, compl_compl])
        simpa [D, hm] using (algebra G).smul_mem (A S T) (paired_mem hG hB hn hf hc ht)
    · simp [D, hA.2 S T hc]
  simp only [Finset.sum_sub_distrib, d, sub_zero, sum_paired hA.1 h] at key
  simpa [smul_smul] using (algebra G).smul_mem (4⁻¹ : ℝ) key

end ManyBody.Hopping
