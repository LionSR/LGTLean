/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeDualEnergies
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Pairing terminals in two independent expansions

Two copies of an Ising moment may induce different matchings. The choices below
construct the matchings as needed. At each step all but at most two
of the outstanding terminals coincide.

We use the finite expansion of LGT.Ising.sum_chi_mul_weight. In a pair
of histories only the edges belonging to exactly one history need be
labelled. Switching their labels is the finite symmetric-difference
operation of LGT.Ising.bdry_symmDiff.
-/

open Finset
open scoped symmDiff

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V]
  {src dst : E → V} {D : Finset E}

local notation "𝕊" => V → ZMod 2

omit [DecidableEq V] in
@[simp] theorem twice (a : 𝕊) : a + a = 0 := by
  ext v
  rcases Hypercube.zmod_two_eq_zero_or_one (a v) with h | h <;> simp
    [h, show (1 : ZMod 2) + 1 = 0 by decide]

omit [DecidableEq V] in
@[simp] theorem cancel_pair (a b : 𝕊) : a + b + b = a := by rw [add_assoc,twice,add_zero]

omit [DecidableEq V] in
theorem add_eq_zero_iff (a b : 𝕊) : a + b = 0 ↔ a = b :=
  ⟨fun h ↦ by rw [← cancel_pair a b,h,zero_add],fun h ↦ by rw [h,twice]⟩

@[simp] theorem pair_self (x : V) : pairCharge x x = 0 := twice _

theorem pair_comm (x y : V) : pairCharge x y = pairCharge y x := add_comm _ _

theorem pair_left {x y : V} (h : x ≠ y) : pairCharge x y x = 1 := by
  simp [pairCharge,Pi.single_eq_of_ne h]

theorem pair_other {x y z : V} (h : z ≠ x) (h' : z ≠ y) : pairCharge x y z = 0 := by
  simp [pairCharge,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']

theorem pair_add [Finite V] (x y z : V) : pairCharge x y + pairCharge y z = pairCharge x z := by
  let _ := Fintype.ofFinite V
  exact GroupElement.pairCharge_add _ _ _

/-- Every prescribed odd vertex belongs to the terminal set P. -/
def Supported (P : Finset V) (a : 𝕊) : Prop := ∀ x, a x ≠ 0 → x ∈ P

omit [DecidableEq V] in
theorem Supported.add {P : Finset V} {a b : 𝕊} (ha : Supported P a) (hb : Supported P b) :
    Supported P (a + b) := by
  intro x hx
  by_contra h
  exact hx (by simp [not_not.mp (mt (ha x) h),not_not.mp (mt (hb x) h)])

theorem supported_pair {P : Finset V} {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    Supported P (pairCharge x y) := by
  intro z hz
  by_contra h
  exact hz (pair_other (by rintro rfl; contradiction) (by rintro rfl; contradiction))

/-- The subgraphs of D realize precisely the source shifts allowed in a switch. -/
def CanSwitch (src dst : E → V) (D : Finset E) (a : 𝕊) : Prop :=
  ∃ X : Finset E, X ⊆ D ∧ bdry src dst X = a

theorem CanSwitch.add {a b : 𝕊} (ha : CanSwitch src dst D a) (hb : CanSwitch src dst D b) :
    CanSwitch src dst D (a + b) := by
  classical
  obtain ⟨X,hX,rfl⟩ := ha
  obtain ⟨Y,hY,rfl⟩ := hb
  exact ⟨X ∆ Y,symmDiff_le_sup.trans (union_subset hX hY),bdry_symmDiff _ _ _ _⟩

theorem canSwitch_bdry : CanSwitch src dst D (bdry src dst D) :=
  ⟨D,Subset.rfl,rfl⟩

theorem canSwitch_refl (x : V) : CanSwitch src dst D (pairCharge x x) :=
  ⟨∅,empty_subset _,by simp [bdry]⟩

variable [Finite V]

/-- A terminal in a feasible source set has a partner among the remaining
terminals of the same source set. The witness is a set of switchable edges. -/
theorem CanSwitch.partner {a : 𝕊} (ha : CanSwitch src dst D a) {x : V} (hx : a x ≠ 0) :
    ∃ y, x ≠ y ∧ a y ≠ 0 ∧ CanSwitch src dst D (pairCharge x y) := by
  classical
  let _ := Fintype.ofFinite V
  let C := univ.filter fun y ↦ CanSwitch src dst D (pairCharge x y)
  have hC (y : V) : y ∈ C ↔ CanSwitch src dst D (pairCharge x y) := by simp [C]
  have hstep {u v : V} (h : CanSwitch src dst D (pairCharge u v)) (hu : u ∈ C) : v ∈ C := by
    exact (hC v).mpr (pair_add x u v ▸ ((hC u).mp hu).add h)
  have hs : ∑ v ∈ C, a v = 0 := by
    obtain ⟨X,hX,rfl⟩ := ha
    simp only [bdry,Finset.sum_apply]
    rw [sum_comm]
    refine sum_eq_zero fun e he ↦ ?_
    have h : CanSwitch src dst D (pairCharge (src e) (dst e)) :=
      ⟨{e}, singleton_subset_iff.mpr (hX he),by simp [bdry,ends,pairCharge]⟩
    have H : src e ∈ C ↔ dst e ∈ C := ⟨hstep h,hstep (pair_comm (src e) (dst e) ▸ h)⟩
    simp only [ends,Pi.add_apply,sum_add_distrib,sum_pi_single']
    by_cases h' : dst e ∈ C
    · simp [H.mpr h',h',show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [mt H.mp h',h']
  by_contra! h
  have hc : x ∈ C := (hC x).mpr (canSwitch_refl _)
  rw [sum_eq_single_of_mem x hc] at hs
  · exact hx hs
  exact fun y hy hyx ↦ by
    by_contra hn
    exact h y hyx.symm hn ((hC y).mp hy)

end LGT.Ising.Boundary
