/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Residual
import LGTLean.Examples.IsingBoundary.BlockClosing
import LGTLean.Examples.Z2Square.CriticalPoint
import LGTLean.Examples.IsingGaugeWeakElectric

/-!
# Closing of the periodic even gap at the sharp point

Failure of the finite criterion and a persistent even gap imply
residual magnetization, by finite-volume inequalities. Below the
transition the converse field bound was proved from the criterion.
Thus the only external assumption in the closing result is the
iterated-limit theorem in Residual. No identification of two
critical couplings is assumed.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {a b β g : ℝ}

/-- If an even gap persists along any subsequence, there is positive
residual magnetization. This is purely a finite-volume implication. -/
theorem residual_of_frequent_gap (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) (hg : 0 < g)
    (hf : ∃ᶠ L : ℕ in atTop, ∀ [NeZero L], HasEvenGap L a b g) : ResidualOrder a b := by
  obtain ⟨ε, hε, he⟩ := uniform_order_of_even_gap ha hβ hno hb hg
  refine residual_of_order ha (by linarith) hε ((hf.and_eventually he).mono ?_)
  rintro L ⟨hgap, hu⟩ _
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  exact ⟨i, hi, spin_lower (a := a) (b := b) (i := i) fun p q ↦ (hu hgap i hi p q).le⟩

/-- Residual magnetization vanishes at the endpoint of the finite
criterion, assuming the iterated-limit theorem in Residual. -/
theorem no_residual_at_onset (ha : 0 ≤ a) (hβ : β < 0)
    (hbelow : ∀ c, 0 ≤ c → c < a → HasFiniteCriterion c β)
    (hb : b = -(2 * β)) (hon : VanishingAtOnset b) : ¬ ResidualOrder a b := by
  intro ho
  obtain ⟨c, hc, hca, hc'⟩ := hon.smaller (by linarith) ha ho
  exact no_residual_of_criterion hc hβ (hbelow c hc hca) hb hc'

/-- At the left endpoint of failure of the finite criterion, the
even gap tends to zero if the residual magnetization vanishes at onset. -/
theorem even_closing (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hbelow : ∀ c, 0 ≤ c → c < a → HasFiniteCriterion c β)
    (hb : b = -(2 * β)) (hon : VanishingAtOnset b) (hg : 0 < g) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ¬ HasEvenGap L a b g := by
  have hn := no_residual_at_onset ha hβ hbelow hb hon
  have hf : ¬ ∃ᶠ L : ℕ in atTop, ∀ [NeZero L], HasEvenGap L a b g := fun h ↦
    hn (residual_of_frequent_gap ha hβ hno hb hg h)
  filter_upwards [not_frequently.mp hf] with L hl _ h
  apply hl
  intro _
  exact h

/-- The finite criterion fails exactly outside the topological phase,
including equality. This step uses no magnetization theorem. -/
theorem sharp_criterion_iff : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (HasFiniteCriterion a β ↔ a < l * |β|) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, ⟨fun hc ↦ ?_, fun hlt ↦ ?_⟩⟩⟩
  · apply (h ha hβ).1.mp
    rw [abs_of_neg hβ, mul_neg]
    exact hasTopologicalOrder_of_criterion ha.le hβ hc
  exact hasFiniteCriterion_of_lt (l := l)
    (fun hx hy hz ↦ ((h hx hy).2.1 hz).2) ha hβ hlt

/-- Vanishing of residual magnetization at its own onset suffices for
closing of the even gap at the critical electric coupling of the gauge
theory. The size limit is along all tori. -/
theorem exists_sharp_even_closing : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a = l * |β| → VanishingAtOnset (2 * |β|) → ∀ g > 0,
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ¬ HasEvenGap L a (2 * |β|) g) := by
  obtain ⟨l, hl, h⟩ := sharp_criterion_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun he hon g hg ↦ ?_⟩⟩
  refine even_closing ha.le hβ (fun hc ↦ he.not_lt ((h ha hβ).2.mp hc))
    (fun c hc hlt ↦ ?_) (by rw [abs_of_neg hβ, mul_neg]) hon hg
  rcases hc.eq_or_lt with he' | hc'
  · subst c
    exact hasFiniteCriterion_of_le le_rfl hβ (by linarith)
  exact (h hc' hβ).2.mpr (hlt.trans_eq he)

end LGT.Ising.Boundary
