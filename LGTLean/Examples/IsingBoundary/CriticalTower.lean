/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.PhysicalCount
import LGTLean.Examples.IsingBoundary.CriticalClosing

/-!
# An unbounded number of physical excitations at criticality

When the finite criterion fails, the counting estimate at a fixed
energy width g > 0 gives a lower bound proportional to the reciprocal
mean equal-time spin correlation. A mean correlation bounded away
from zero on a subsequence forces residual magnetization. At criticality
vanishing of that magnetization is the sole external input. The limit
is taken through all square sizes.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary FieldResponse

variable {L : ℕ} [NeZero L] {a b k g β ε : ℝ} {J R : ℕ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- A finite-size lower bound. If the criterion fails, k excitations
in the same winding and charge sector are certified from one static
spin moment, at scales independent of the side length. -/
theorem hasSectorTower_of_moment_upper (ha : 0 ≤ a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hb : b = -(2 * β))
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (hr : 0 < R) (hl : 4 * R ≤ L)
    (h₁ : 12 * a * J ≤ R) (h₂ : 1728 * a * b * J ^ 2 ≤ R)
    (ht : Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2)
    (hk : (k + 1) * (∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2) ≤
      (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 * ((L : ℝ) ^ 2) ^ 2) :
    HasSectorTower L a b 1 k g := by
  obtain ⟨p, q, hpq⟩ := exists_large_groundTwo ha hβ hno hb hi hJ hr hl h₁ h₂
  have hb' : 0 < b := by linarith
  refine hasSectorTower_of_pair ha hb' hi hJ p q ?_
  have h := pow_le_pow_left₀ (by positivity) hpq.le 2
  rw [show 1 / (1024 * (R : ℝ) ^ 2) = 2 * (1 / (2048 * (R : ℝ) ^ 2)) by field_simp; ring] at h
  have h' : (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 ≤
      groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 - Real.exp (-(g * J)) := by
    linarith only [ht, h, sq_nonneg (1 / (2048 * (R : ℝ) ^ 2))]
  rw [← pair_row_spinTotal hb' hi] at hk
  have := NeZero.pos L
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (L : ℝ) ^ 2 by positivity)
  linarith only [hk, mul_le_mul_of_nonneg_right h' (sq_nonneg ((L : ℝ) ^ 2))]

theorem eventually_spin_moment_small (ha : 0 ≤ a) (hb : 0 < b)
    (hn : ¬ ResidualOrder a b) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∀ i, (∀ j, M.eigenvalues j ≤ M.eigenvalues i) →
        (∑ U, (spinTotal U * M.eigenfunction i U) ^ 2) < ε * ((L : ℝ) ^ 2) ^ 2 := by
  by_contra h
  apply hn
  refine residual_of_order ha hb hε ((not_eventually.mp h).mono ?_)
  intro L hL _
  simp only [not_forall, not_lt] at hL
  obtain ⟨_, i, hi, hu⟩ := hL
  exact ⟨i, hi, hu⟩

/-- Failure of the criterion and absence of residual magnetization
imply divergence of the number of levels in every fixed positive
window, with multiplicity. -/
theorem eventually_hasSectorTower_of_no_residual (ha : 0 ≤ a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hb : b = -(2 * β))
    (hn : ¬ ResidualOrder a b) (hg : 0 < g) (hk : 0 ≤ k) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], HasSectorTower L a b 1 k g := by
  obtain ⟨J, R, hJ, hr, h₁, h₂, ht⟩ := exists_block_scale a b hg
  let c := (1 / (2048 * (R : ℝ) ^ 2)) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hk' : 0 < k + 1 := by positivity
  have hs := eventually_spin_moment_small ha (by linarith) hn (div_pos hc hk')
  filter_upwards [eventually_ge_atTop (4 * R), hs] with L hl hL _
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  refine hasSectorTower_of_moment_upper ha hβ hno hb hi hJ hr hl h₁ h₂ ht ?_
  refine (mul_le_mul_of_nonneg_left (hL i hi).le hk'.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hk'.ne']

/-- The levels counted here have the same gauge charges and winding
as the vacuum. No claims are made on how quickly the count diverges.
VanishingAtOnset is the iterated-limit input stated in Residual. -/
theorem exists_sharp_untwisted_tower :
    ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a = l * |β| → VanishingAtOnset (2 * |β|) →
        ∀ g > 0, ∀ k ≥ 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          HasSectorTower L a (2 * |β|) 1 k g) := by
  obtain ⟨l, hl, h⟩ := sharp_criterion_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun he hon g hg k hk ↦ ?_⟩⟩
  have hb : 2 * |β| = -(2 * β) := by rw [abs_of_neg hβ, mul_neg]
  refine eventually_hasSectorTower_of_no_residual ha.le hβ
    (fun hc ↦ he.not_lt ((h ha hβ).2.mp hc)) hb
    (no_residual_at_onset ha.le hβ (fun c hc hlt ↦ ?_) hb hon) hg hk
  rcases hc.eq_or_lt with he' | hc'
  · subst c
    exact hasFiniteCriterion_of_le le_rfl hβ (by linarith)
  exact (h hc' hβ).2.mpr (hlt.trans_eq he)

end LGT.Z2
