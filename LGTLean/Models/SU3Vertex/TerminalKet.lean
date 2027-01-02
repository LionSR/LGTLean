/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BorderFactors

/-!
# The final signed ket and its image

The endpoint computation is also valid when the passive
factor has size one. The coefficient of the putative second
entry then vanishes by the missing forward link.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem synth_terminal (p q : ℂ) (h : n < 1 → q = 0) :
    Q.synth n t (terminal n p q) =
      p • alt ℂ (Q.state n t) n + q • alt ℂ (Q.state n t) (n - 1) := by
  let v := alt ℂ (Q.state n t)
  have h₀ := sum_left v (Fin.last n) 0 p (by omega)
  have h₁ := sum_left v (Fin.last n) 1 q h
  simp only [Fin.val_last, Nat.add_zero, Nat.sub_zero] at h₀ h₁
  rw [synth_apply, ← h₀, ← h₁, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  unfold terminal
  split_ifs <;> first | omega | simp

/-- The last signed ket, before exchanging the species. -/
def tip := alt ℂ (Q.state (n + 1) t) (n + 1)

theorem tip_mem : exchange s (Q.tip n t) ∈ sector (Q.weight (n + 1) t s) := by
  rw [tip, alt, map_smul]
  exact Submodule.smul_mem _ _ (Q.exchange_mem s (n + 1) t le_rfl)

theorem tip_edge : Q.synth n (t + 1) (Q.edgeColumn n t) =
    (Q.scale true n t : ℂ) • tripleAnnihilate true (Q.tip n t) := by
  let x := rise Q.x n
  let u := (volume (counts (x + 1)) : ℂ)
  have hq (h : n < 1) : (volume (counts x) : ℂ) = 0 := by
    obtain ⟨i, hi⟩ := Q.hx
    exact volume_zero x (show x i = 0 by simp [x, show n = 0 by omega, hi])
  have h₁ : (-(u * volume (counts x))) • alt ℂ (Q.state n (t + 1)) (n - 1) =
      (-1 : ℂ) ^ n • u • (volume (counts x) : ℂ) •
        ket (triangle (x - 1) (Q.y + 1)) false (t + 1) := by
    by_cases h : n < 1
    · simp [hq h]
    have hp : (-1 : ℂ) ^ n = (-1) ^ (n - 1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [alt, state, hp, show x - 1 = rise Q.x (n - 1) from rise_pred _ (by omega : 0 < n),
      show n - (n - 1) = 1 by omega, show rise Q.y 1 = Q.y + 1 by rw [← Nat.zero_add 1,
        rise_succ, rise_zero]]
    simp only [smul_smul]
    congr 1
    ring
  rw [edgeColumn, synth_terminal _ _ _ _ _ (fun h ↦ by rw [hq h, mul_zero, neg_zero]), h₁,
    scale_eq Q true n t le_rfl, tip, alt, state, Nat.sub_self, rise_zero,
    alt, state,
    Nat.sub_self, rise_zero, rise_succ, map_smul,
    smul_comm (denominator true _ _ t : ℂ), edge_descent _ _ _ Q.hy]
  rw [pow_succ]
  dsimp only [u, x]
  module

end LGT.SU3Vertex.LoopChart.LoopChain

end
