/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroDifferences
import LGTLean.Models.SU3Vertex.TerminalKet

/-!
# The four-term formula on each signed ket

Recover the annihilation columns backwards. The rightmost
column is given by the single-triangle calculation. Each earlier
column is obtained from the next by the five-term action.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

def singleColumn (j : ℕ) (i : Fin (n + 1)) : ℂ := entry (Q.zeroRow n t) i j

theorem signed_create (j : Fin (n + 1)) :
    tripleCreate true (alt ℂ (Q.state n (t + 1)) j.val) =
      alt ℂ (Q.state (n + 1) t) j.val - alt ℂ (Q.state (n + 1) t) (j.val + 1) := by
  rw [alt, alt, alt, map_smul, Q.state_create n t (Nat.le_of_lt_succ j.isLt),
    pow_succ, mul_smul, neg_one_smul, smul_neg, sub_neg_eq_add, smul_add, add_comm]

theorem single_difference (j : Fin (n + 1)) :
    Q.synth n (t + 1) (Q.singleColumn n t j) -
        Q.synth n (t + 1) (Q.singleColumn n t (j.val + 1)) =
      (Q.scale true n t : ℂ) • tripleAnnihilate true (alt ℂ (Q.state (n + 1) t) j.val) -
      (Q.scale true n t : ℂ) •
        tripleAnnihilate true (alt ℂ (Q.state (n + 1) t) (j.val + 1)) := by
  have hh : Q.singleColumn n t j - Q.singleColumn n t (j.val + 1) =
      fun i ↦ (Q.mat true n t i j : ℂ) := funext fun i ↦ Q.zeroRow_difference n t i j
  have he := Q.column_action true n t j
  simp only [height, ite_true, block, LinearMap.comp_apply, signed_create, map_sub, smul_sub] at he
  rw [← map_sub, hh, synth_apply]
  exact he

theorem single_action (j : Fin (n + 2)) :
    Q.synth n (t + 1) (Q.singleColumn n t j) = (Q.scale true n t : ℂ) •
      tripleAnnihilate true (alt ℂ (Q.state (n + 1) t) j.val) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [Fin.val_last, show Q.singleColumn n t (n + 1) = Q.edgeColumn n t from
      funext (Q.zeroRow_end n t)]
    exact Q.tip_edge n t
  | cast j ih =>
    rw [Fin.val_succ] at ih
    have hh := Q.single_difference n t j
    rw [ih] at hh
    exact sub_left_inj.mp hh

/-- The integer column reduces to the physical one by the usual embedding. -/
theorem cast_column (j : ℕ) (i : Fin (n + 1)) :
    (Int.castRingHom ℂ) (entry (Q.zeroRow n t) i j) = Q.singleColumn n t j i := by
  simp only [singleColumn, entry, map_sub, map_add, apply_ite (Int.castRingHom ℂ),
    map_row_a, map_row_b, map_row_c, map_row_d, map_zero]

/-- A signed input satisfying the row equations lies in the kernel
of the rightmost factor of Eq. (67) of arXiv:2407.19181v2. -/
theorem single_zero (x : Fin (n + 2) → ℂ)
    (hx : ∀ i, ∑ j : Fin (n + 2), Q.singleColumn n t j i * x j = 0) :
    tripleAnnihilate true (Q.synth (n + 1) t x) = 0 := by
  have hs : (Q.scale true n t : ℂ) ≠ 0 := by
    rw [← Q.map_scale true n t Complex.ofRealHom]
    exact Complex.ofReal_ne_zero.mpr (Q.scale_pos true n t).ne'
  have hz : ∑ j, x j • Q.singleColumn n t j = 0 := by
    funext i
    rw [Finset.sum_apply]
    exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _) (hx i)
  apply smul_right_injective _ hs
  dsimp only
  rw [synth_apply, map_sum, Finset.smul_sum, smul_zero]
  calc
    _ = Q.synth n (t + 1) (∑ j, x j • Q.singleColumn n t j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, single_action, smul_comm]
    _ = 0 := by rw [hz, map_zero]

end LGT.SU3Vertex.LoopChart.LoopChain

end
