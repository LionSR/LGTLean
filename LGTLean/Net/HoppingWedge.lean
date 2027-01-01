/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingOrder
import Mathlib.Data.Matrix.Basis

/-!
# The ordered exterior-power action

A coordinate rotation on the sites acts on increasing occupied monomials by
one exchange with a sign for every intervening occupied site. This is the
occupation-basis form of the adjacent-only result of arXiv:2605.00979v2
(lie_qc.tex lines 274–284). We work on all weights at once.
Move to QICLean with HoppingGraph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {i j k l : V}

namespace Layout

variable (p : Layout G)

/-- Strictly intervening sites. -/
def between (i j x : V) : Bool :=
  decide (p.pos i < p.pos x ∧ p.pos x < p.pos j ∨ p.pos j < p.pos x ∧ p.pos x < p.pos i)

/-- The simultaneous exterior action of an elementary coordinate rotation. -/
def rot (i j : V) := dressed i j (p.between i j)

omit [Fintype V] [DecidableEq V] in
theorem between_swap (i j : V) : p.between j i = p.between i j := by
  funext x
  simp [between, or_comm]

omit [Fintype V] in
theorem rot_swap (i j : V) : p.rot j i = -p.rot i j := by
  rw [rot, rot, between_swap, dressed_swap]

omit [Fintype V] in
@[simp] theorem rot_self (i : V) : p.rot i i = 0 := sub_self _

omit [Fintype V] in
private theorem join_between (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    join i j k (p.between i j) (p.between j k) = p.between i k := by
  have := mt (@p.inj i j) hij
  have := mt (@p.inj j k) hjk
  have := mt (@p.inj i k) hik
  funext x
  have := @p.inj i x
  have := @p.inj j x
  have := @p.inj k x
  unfold join between
  grind

theorem rot_chain (hij : i ≠ j) (hjk : j ≠ k) : ⁅p.rot i j, p.rot j k⁆ = p.rot i k := by
  by_cases hik : i = k
  · subst k
    rw [p.rot_swap i j, lie_neg, lie_self, neg_zero, rot_self]
  rw [rot, rot, rot, dressed_chain hij hjk hik, p.join_between hij hjk hik]

private theorem disjoint_aux (hik : i ≠ k) (hjk : j ≠ k) (hkl : k ≠ l) :
    ⁅p.rot i j, p.rot k l⁆ = -⁅p.rot i k, p.rot j l⁆ - ⁅p.rot i l, p.rot j k⁆ := by
  rw [← p.rot_chain hik hjk.symm, lie_lie, p.rot_swap j k, neg_lie, p.rot_chain hjk hkl,
    p.rot_chain hik hkl, lie_neg, neg_lie, lie_skew (p.rot i l) (p.rot j k)]

/-- Jacobi with the two orientations of the last pair gives commutation
of disjoint rotations, without a separate four-site computation. -/
theorem rot_disjoint (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅p.rot i j, p.rot k l⁆ = 0 := by
  by_cases hkl : k = l
  · subst l; simp
  have a := p.disjoint_aux hik hjk hkl
  have b := p.disjoint_aux hil hjl (Ne.symm hkl)
  rw [p.rot_swap k l, lie_neg] at b
  have e : -⁅p.rot i j, p.rot k l⁆ = ⁅p.rot i j, p.rot k l⁆ := by rw [b, a]; abel
  ext S T
  have := congrFun (congrFun e S) T
  rw [Matrix.neg_apply] at this
  rw [Matrix.zero_apply]
  linarith

theorem rot_adj (h : p.pos j = p.pos i + 1) : p.rot i j = pairRot i j := by
  have e : p.between i j = (fun _ ↦ false) := by
    funext x
    unfold between
    grind
  rw [rot, e, dressed_zero (by intro he; subst j; lia)]

private theorem rot_mem_lt {i j : V} (h : p.pos i < p.pos j) : p.rot i j ∈ algebra G := by
  obtain ⟨k, hk, ek⟩ := p.step h
  have t : p.rot i k ∈ algebra G := by rw [p.rot_adj ek]; exact edge_mem hk
  by_cases e : k = j
  · rwa [← e]
  have := mt (@p.inj k j) e
  rw [← p.rot_chain hk.ne e]
  exact (algebra G).lie_mem t (rot_mem_lt (i := k) (j := j) (by lia))
termination_by p.pos j - p.pos i
decreasing_by lia

theorem rot_mem (i j : V) : p.rot i j ∈ algebra G := by
  rcases lt_trichotomy (p.pos i) (p.pos j) with h | h | h
  · exact p.rot_mem_lt h
  · rw [p.inj h, rot_self]
    exact (algebra G).zero_mem
  · rw [p.rot_swap]
    exact (algebra G).neg_mem (p.rot_mem_lt h)

end Layout

/-- Site-space elementary real skew matrix. -/
def site (i j : V) := unitRot (fun a b ↦ Matrix.single a b (1 : ℝ)) i j

theorem site_skew (i j : V) : (site i j)ᵀ = -site i j := by
  simp [site, unitRot]

theorem site_swap (i j : V) : site j i = -site i j := unitRot_swap _ _ _

private theorem units : IsUnits (fun i j : V ↦ Matrix.single i j (1 : ℝ)) Set.univ := by
  intro i _ j _ k _ l _
  by_cases h : j = k
  · subst k; simp [Matrix.single_mul_single_same]
  · simp [Matrix.single_mul_single_of_ne _ _ _ _ h, h]

theorem site_chain (hij : i ≠ j) (hjk : j ≠ k) : ⁅site i j, site j k⁆ = site i k :=
  units.lie_chain (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hij hjk

theorem site_disjoint (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅site i j, site k l⁆ = 0 :=
  units.lie_disjoint (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    hik hil hjk hjl

variable {A B : Matrix V V ℝ}

/-- Expansion in site rotations in both orientations. -/
theorem sum_site (h : Aᵀ = -A) :
    ∑ i, ∑ j, (2⁻¹ * A i j) • site i j = A := by
  ext i j
  have e : A j i = -A i j := congrFun (congrFun h i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, site, unitRot, Matrix.sub_apply,
    Matrix.single_apply, mul_sub, Finset.sum_sub_distrib, ite_and, mul_ite, mul_one, mul_zero]
  simp [e]
  ring

namespace Layout

variable (p : Layout G)

/-- Infinitesimal action on all ordered occupied monomials. Each summand
replaces `j` by `i` and restores increasing order with the exterior sign. -/
def wedge : Matrix V V ℝ →ₗ[ℝ] Matrix (Finset V) (Finset V) ℝ where
  toFun A := ∑ i, ∑ j, A i j • move i j (p.between i j)
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r A := by simp [Finset.smul_sum, smul_smul]

theorem wedge_site (i j : V) : p.wedge (site i j) = p.rot i j := by
  simp only [wedge, LinearMap.coe_mk, AddHom.coe_mk, site, unitRot, Matrix.sub_apply,
    Matrix.single_apply, sub_smul, Finset.sum_sub_distrib, ite_and, ite_smul, zero_smul, one_smul]
  simp [rot, dressed, p.between_swap i j]

private theorem wedge_overlap (hij : i ≠ j) (hjk : j ≠ k) :
    p.wedge ⁅site i j, site j k⁆ = ⁅p.rot i j, p.rot j k⁆ := by
  rw [site_chain hij hjk, p.rot_chain hij hjk, p.wedge_site]

private theorem wedge_bracket (i j k l : V) :
    p.wedge ⁅site i j, site k l⁆ = ⁅p.rot i j, p.rot k l⁆ := by
  by_cases hij : i = j
  · subst j
    simp [site, unitRot_self]
  by_cases hkl : k = l
  · subst l
    simp [site, unitRot_self]
  by_cases hjk : j = k
  · subst k
    exact p.wedge_overlap hij hkl
  by_cases hik : i = k
  · subst k
    rw [site_swap j i, p.rot_swap j i, neg_lie, neg_lie, map_neg, p.wedge_overlap
      (Ne.symm hij) hkl]
  by_cases hjl : j = l
  · subst l
    rw [site_swap j k, p.rot_swap j k, lie_neg, lie_neg, map_neg, p.wedge_overlap hij hjk]
  by_cases hil : i = l
  · subst l
    rw [← lie_skew, ← lie_skew (p.rot i j), map_neg, p.wedge_overlap hkl hij]
  rw [site_disjoint hik hil hjk hjl, p.rot_disjoint hik hil hjk hjl, map_zero]

/-- The ordered exterior action respects Lie brackets. -/
theorem wedge_lie (ha : Aᵀ = -A) (hb : Bᵀ = -B) :
    p.wedge ⁅A, B⁆ = ⁅p.wedge A, p.wedge B⁆ := by
  rw [← sum_site ha, ← sum_site hb]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, wedge_site, wedge_bracket]

theorem wedge_mem (ha : Aᵀ = -A) : p.wedge A ∈ algebra G := by
  rw [← sum_site ha]
  simp only [map_sum, map_smul, wedge_site]
  exact Submodule.sum_mem (algebra G).toSubmodule fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    (algebra G).smul_mem _ (p.rot_mem i j)

/-- Reading one exterior coefficient on any common spectator set. -/
theorem wedge_entry (A : Matrix V V ℝ) (hij : i ≠ j) {S : Finset V}
    (hi : i ∉ S) (hj : j ∉ S) :
    p.wedge A (insert i S) (insert j S) = A i j * phase (p.between i j) S := by
  change (∑ a, ∑ b, A a b • move a b (p.between a b)) (insert i S) (insert j S) = _
  have unique {a b : V} (h : a ∈ insert i S ∧ b ∉ insert i S ∧
      insert j S = insert b ((insert i S).erase a)) : a = i ∧ b = j := by
    have := Finset.ext_iff.mp h.2.2 i
    have := Finset.ext_iff.mp h.2.2 j
    grind
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, move]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [hi, hj, hij.symm]
  · intro b _ h
    rw [ite_eq_right (fun e ↦ h (unique e).2), mul_zero]
  · simp
  · intro a _ h
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right (fun e ↦ h (unique e).1), mul_zero]
  · simp

end Layout

end ManyBody.Hopping
