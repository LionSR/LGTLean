/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OptimalSupport
import LGTLean.Models.SU3Vertex.AccuracyPlan

/-!
# The uniform support problem for a prescribed dimension

Ask for a budget of r original naive kets that works for
every choice of residual counts, species and excess. The
approximating span and the coefficients may depend on all
of these data.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

/-- Whether a uniform support budget suffices at squared infidelity ε. -/
def Suffices (n : ℕ) (ε : ℝ) (r : ℕ) : Prop :=
  ∀ (Q : LoopChain) (s : Bool) (t : ℕ),
    let x := Q.ground s (n + 1) t
    ∃ (S : Finset (Fin (n + 2))) (y : Fock), S.card ≤ r ∧
      y ∈ Submodule.span ℂ ((fun i : Fin (n + 2) ↦ exchange s (Q.state (n + 1) t i)) ''
        (↑S : Set (Fin (n + 2)))) ∧
      y ≠ 0 ∧ 1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)

variable {n r b : ℕ} {ε : ℝ}

theorem Suffices.test (h : Suffices n ε r) :
    let t := 4 * (n + 1) ^ 2
    let x := equalLegs.ground false (n + 1) t
    ∃ (S : Finset (Fin (n + 2))) (y : Fock), S.card ≤ r ∧
      y ∈ EqualLegs.subspace n t S ∧
      y ≠ 0 ∧ 1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) :=
  h equalLegs false _

theorem Suffices.lower (h : Suffices n ε r) (he : 0 < ε) :
    min ((n + 1 : ℝ) / 4) (Real.sqrt ((n + 1 : ℝ) * (-Real.log (4 * ε)) / 12)) ≤ r := by
  obtain ⟨S, y, hs, hy, hn, hf⟩ := h.test
  exact (EqualLegs.support_lower _ _ S (EqualLegs.witness n) hy hn he hf).trans
    (Nat.cast_le.mpr hs)

theorem Suffices.exponential (h : Suffices n ε r) (hr : 4 * r ≤ n + 1) :
    Real.exp (-(12 * (r : ℝ) ^ 2 / (n + 1))) / 4 ≤ ε := by
  obtain ⟨S, y, hs, hy, hn, hf⟩ := h.test
  have hx := EqualLegs.sparse_lower _ _ S (EqualLegs.witness n) hy hn (by omega)
  refine le_trans (b := Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) / 4) ?_ ?_
  · gcongr
  · dsimp only at hx hf
    linarith only [hx, hf]

theorem Suffices.positive (h : Suffices n ε r) : 0 < r := by
  by_contra! hz
  obtain ⟨S, y, hs, hy, hn, _⟩ := h.test
  rw [EqualLegs.subspace, Finset.card_eq_zero.mp (show S.card = 0 by omega)] at hy
  exact hn (by simpa using hy)

theorem integerState_subspace (Q : LoopChain) (s : Bool) (n t w k S : ℕ) :
    Q.integerState s n t w k S ∈ Submodule.span ℂ
      ((fun i : Fin (n + 2) ↦ exchange s (Q.state (n + 1) t i)) ''
        (↑((Q.ratioData n t).selected w) : Set (Fin (n + 2)))) := by
  unfold integerState
  refine sum_mem fun i hi ↦ ?_
  rw [signedKet, InversePositive.alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

theorem suffices_radius (n : ℕ) (he : 0 < ε) (he' : ε < 1) :
    Suffices n ε (min (n + 2) (2 * radius n (ε / 2) + 3)) := by
  intro Q s t
  obtain ⟨hc, _, _, _, hn, hf⟩ := Q.integer_ground s n t he he' le_rfl le_rfl le_rfl
  exact ⟨_, _, hc, Q.integerState_subspace s n t _ _ _, hn, hf⟩

theorem suffices_binary (n : ℕ) (hb : 0 < b) :
    Suffices n (2 ^ b : ℝ)⁻¹ (binarySupport n b) := by
  intro Q s t
  obtain ⟨hc, _, _, _, hn, hf⟩ := plan_spec n b Q s t hb
  exact ⟨_, _, hc, Q.integerState_subspace s n t _ _ _, hn, hf⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
