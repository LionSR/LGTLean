/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingComplement

/-!
# Isolating an exchange and its signed complement

Projecting successively on tests of equality of two spectator bits implements
Walsh inversion modulo complementation. This is the branching analogue of
arXiv:2605.00979v2, lie_qc.tex lines 227–239. Move to QICLean with HoppingGraph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

open LGT (oddSign)

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {i j a b : V} {f m : V → Bool} {S T : Finset V}

/-- One coordinate plane on the full configuration space. -/
abbrev plane (S T : Finset V) := localRot Finset.univ S T

/-- Symmetrization of one coordinate plane by signed complement. -/
def paired (f : V → Bool) (S T : Finset V) :=
  plane S T + (phase f S * phase f T) • plane Sᶜ Tᶜ

omit [Fintype V] in
theorem phase_toggle (m : V → Bool) (a b : V) (S : Finset V) :
    phase (toggle a b m) S =
      phase m S * (if a ∈ S ↔ b ∈ S then 1 else -1) := by
  unfold toggle
  rw [phase_xor, phase_xor]
  have p (i : V) : phase (fun x ↦ x == i) S = if i ∈ S then -1 else 1 := by
    simp [phase, oddSign, Finset.prod_ite_eq']
  rw [p, p]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

omit [Fintype V] in
private theorem move_toggle (m : V → Bool) (hia : i ≠ a) (hib : i ≠ b) (j : V)
    (S T : Finset V) : move i j (toggle a b m) S T =
      move i j m S T * (if a ∈ S ↔ b ∈ S then 1 else -1) := by
  unfold move
  split <;> simp [phase_toggle, hia.symm, hib.symm]

omit [Fintype V] in
private theorem dressed_toggle (m : V → Bool) (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (S T : Finset V) :
    dressed i j (toggle a b m) S T =
      dressed i j m S T * (if a ∈ S ↔ b ∈ S then 1 else -1) := by
  rw [dressed, Matrix.sub_apply, move_toggle _ hia hib, move_toggle _ hja hjb,
    dressed, Matrix.sub_apply, sub_mul]

private def agrees (P : Finset (V × V)) (S U : Finset V) : Prop :=
  ∀ p ∈ P, (p.1 ∈ S ↔ p.2 ∈ S) ↔ (p.1 ∈ U ↔ p.2 ∈ U)

open scoped Classical in
private def screen (P : Finset (V × V)) (S : Finset V) (A : Matrix (Finset V) (Finset V) ℝ) :
    Matrix (Finset V) (Finset V) ℝ := fun U W ↦ if agrees P S U then A U W else 0

private theorem screen_mem (hG : G.Connected) (hB : Branching G) (hij : i ≠ j)
    (S : Finset V) (P : Finset (V × V))
    (hP : ∀ p ∈ P, i ≠ p.1 ∧ i ≠ p.2 ∧ j ≠ p.1 ∧ j ≠ p.2 ∧ p.1 ≠ p.2)
    (hm : Has G i j m) : screen P S (dressed i j m) ∈ algebra G := by
  classical
  induction P using Finset.induction_on generalizing m with
  | empty =>
    rw [show screen ∅ S (dressed i j m) = dressed i j m by ext; simp [screen, agrees]]
    exact hm.mem
  | @insert p P _ ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨hia, hib, hja, hjb, hab⟩ := hP (a, b) (by simp)
    have hp : ∀ p ∈ P, i ≠ p.1 ∧ i ≠ p.2 ∧ j ≠ p.1 ∧ j ≠ p.2 ∧ p.1 ≠ p.2 :=
      fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    let r : ℝ := if a ∈ S ↔ b ∈ S then 1 else -1
    have e : screen (insert (a, b) P) S (dressed i j m) =
        (2⁻¹ : ℝ) • (screen P S (dressed i j m) +
          r • screen P S (dressed i j (toggle a b m))) := by
      ext U W
      have eq : agrees (insert (a, b) P) S U ↔
          ((a ∈ S ↔ b ∈ S) ↔ (a ∈ U ↔ b ∈ U)) ∧ agrees P S U := by
        simp only [agrees, Finset.forall_mem_insert]
      simp only [screen, eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        dressed_toggle m hia hib hja hjb, r]
      by_cases h : agrees P S U
      · by_cases ha : a ∈ S ↔ b ∈ S <;> by_cases hb : a ∈ U ↔ b ∈ U <;>
          simp [ha, hb, h] <;> ring
      · simp [h]
    rw [e]
    exact (algebra G).smul_mem _ ((algebra G).add_mem (ih hp hm) ((algebra G).smul_mem _
      (ih hp (flip_of_branching hG hB hij hia hib hja hjb hab hm))))

private def tests (i j : V) : Finset (V × V) :=
  Finset.univ.filter fun p ↦ i ≠ p.1 ∧ i ≠ p.2 ∧ j ≠ p.1 ∧ j ≠ p.2 ∧ p.1 ≠ p.2

private theorem distinguish {U : Finset V} (h : agrees (tests i j) S U) :
    (∀ x, i ≠ x → j ≠ x → (x ∈ S ↔ x ∈ U)) ∨
    (∀ x, i ≠ x → j ≠ x → (x ∈ S ↔ x ∉ U)) := by
  by_cases e : ∀ x, i ≠ x → j ≠ x → (x ∈ S ↔ x ∈ U)
  · exact Or.inl e
  push Not at e
  obtain ⟨a, hia, hja, ha⟩ := e
  right
  intro b hib hjb
  by_cases hab : a = b
  · subst b; tauto
  have t := h (a, b) (by simp [tests, hia, hib, hja, hjb, hab])
  change ((a ∈ S ↔ b ∈ S) ↔ (a ∈ U ↔ b ∈ U)) at t
  tauto

private theorem support {U W : Finset V} (hi : i ∈ S) (hj : j ∉ S)
    (e : T = insert j (S.erase i)) (p : screen (tests i j) S (dressed i j m) U W ≠ 0) :
    (U = S ∧ W = T) ∨ (U = T ∧ W = S) ∨ (U = Sᶜ ∧ W = Tᶜ) ∨ (U = Tᶜ ∧ W = Sᶜ) := by
  simp only [screen, dressed, Matrix.sub_apply, move] at p
  split at p
  · rename_i h
    have d : (i ∈ U ∧ j ∉ U ∧ W = insert j (U.erase i)) ∨
        (j ∈ U ∧ i ∉ U ∧ W = insert i (U.erase j)) := by
      by_contra h₀
      rw [ite_eq_right (not_or.mp h₀).1, ite_eq_right (not_or.mp h₀).2, sub_zero] at p
      contradiction
    rcases distinguish h with g | g
    · rcases d with d | d
      · left
        have eq : U = S := by
          ext x
          by_cases hxi : i = x <;> by_cases hxj : j = x <;> first | exact (g x hxi hxj).symm | grind
        exact ⟨eq, by rw [d.2.2, eq, e]⟩
      · right; left
        constructor <;> ext x <;> grind
    · right; right
      rcases d with d | d
      · right
        constructor <;> ext x <;> simp only [Finset.mem_compl] <;>
          by_cases hxi : i = x <;> by_cases hxj : j = x <;> (have := g x; grind)
      · left
        constructor <;> ext x <;> simp only [Finset.mem_compl] <;>
          by_cases hxi : i = x <;> by_cases hxj : j = x <;> (have := g x; grind)
  · contradiction

theorem plane_apply (S T U W : Finset V) : plane S T U W =
    (if U = S ∧ W = T then 1 else 0) - if U = T ∧ W = S then 1 else 0 := by
  have e (U : Finset V) : U \ Finset.univ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ U)
  simp [plane, localRot, unitRot, localUnit, e]

/-- Every Johnson edge can be controlled independently of the others
up to signed complementation. -/
theorem paired_edge (hG : G.Connected) (hB : Branching G) (hn : 3 ≤ Fintype.card V)
    (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (hi : i ∈ S) (hj : j ∉ S) (e : T = insert j (S.erase i)) :
    paired f S T ∈ algebra G := by
  have hij : i ≠ j := by grind
  have hst : S ≠ T := by grind
  have hsc : S ≠ Tᶜ := by
    intro he
    have p := pair_compl_zero hn hij S
    rw [← dressed_zero hij, dressed, Matrix.sub_apply, move, move, he, compl_compl] at p
    have et : Tᶜ = S := he.symm
    rw [et] at p
    simp [hi, hj, e, phase] at p
  obtain ⟨m, hm⟩ := exists_mask hG hij
  let A := phase m (S.erase i) • screen (tests i j) S (dressed i j m)
  have hA : A ∈ algebra G := (algebra G).smul_mem _
    (screen_mem hG hB hij S _ (fun p hp ↦ (Finset.mem_filter.mp hp).2) hm)
  have a : A S T = 1 := by
    simp [A, screen, agrees, dressed, move, hi, hj, e, phase_sq]
  have b : A T S = -1 := by
    have skew : A T S = -A S T := congrFun (congrFun (le_number G hA).1 S) T
    rw [skew, a]
  have c := (upper hn hf hA).1
  have hs : S ≠ Sᶜ := by intro h; have := Finset.ext_iff.mp h i; simp at this
  have ht : T ≠ Tᶜ := by intro h; have := Finset.ext_iff.mp h i; simp at this
  suffices paired f S T = A by rwa [this]
  ext U W
  rw [paired, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, plane_apply, plane_apply]
  have hc : Sᶜ ≠ T := fun h ↦ hsc (by rw [← h, compl_compl])
  have hct : Sᶜ ≠ Tᶜ := fun h ↦ hst (compl_injective h)
  by_cases p : (U = S ∧ W = T) ∨ (U = T ∧ W = S) ∨
      (U = Sᶜ ∧ W = Tᶜ) ∨ (U = Tᶜ ∧ W = Sᶜ)
  · rcases p with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ <;>
      rw [hu, hw] <;> simp [c S T, c T S, a, b, hs, ht, hst, hst.symm, hsc, hc, hct,
        hsc.symm, hc.symm, hs.symm, ht.symm, hct.symm, mul_comm]
  have z : screen (tests i j) S (dressed i j m) U W = 0 := by
    by_contra h
    exact p (support hi hj e h)
  rw [show A U W = 0 by simp [A, z]]
  simp only [not_or] at p
  simp [p.1, p.2.1, p.2.2.1, p.2.2.2]

end ManyBody.Hopping
