/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeLinear
import LGTLean.Examples.Z2Square.ShellInputs

/-!
# Shells that do not decouple the inside from the outside are rare

The toric code in two fields, `H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e`, is the
limit `m → ∞` of a classical model of spins on the links of a cubic lattice in space and time with
the time step `1/(m + 1)`; see `LGTLean/Examples/Z2Square/ClassicalModel.lean`. In its random
cluster representation plaquettes and links, the cells, are open or closed. Consider a box with
free links, a vertex `x`, and the shell between the sub-boxes with `k` and with `2k` blocks to
each side of `x`; a block has the side one in space and `m + 1` steps in time. The shell is good
if its configuration decouples the inside from the outside (`LGT.CubicCells.goodShells`).

Let the correlations of the dual Ising model of the plaquettes decay exponentially
(`LGT.Z2.HasDualDecay`), and let `b, J > 0`. Then there is `h > 0` such that for all `s ∈ (0, h]`
the shell is not good with a probability that is exponentially small in `k`, whatever the state of
the cells outside of the larger sub-box (`LGT.Z2.HasRareBadShells`). This is Lemma 15 of section
4.5 of `docs/conjectures/z2_phase_diagram.md`. It is an application of
`LGT.CubicCells.exists_notGood_le`. The statement is also proved for a box that is embedded in a
larger system, such as a torus.

## Main definitions

* `LGT.Z2.RareInnerShellsWith`: the estimate for a box in a larger system.

## Main results

* `LGT.Z2.exists_rareBadShells_of_isBox`, `LGT.Z2.exists_rareBadShellsWith`,
  `LGT.Z2.exists_hasRareBadShells`.
-/

open Finset LGT.Ising LGT.CubicCells LGT.SpinClusters LGT.Clusters

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.Z2

/-! ### The probabilities -/

/-- For the coupling `tanh x` the probability of an open cell is `1 - e^{-2x}`. -/
theorem one_sub_couplingProb_tanh (x : ℝ) :
    1 - 2 * Real.tanh x / (1 + Real.tanh x) = Real.exp (-(2 * x)) := by
  have h1 := Real.exp_pos (-(2 * x))
  rw [← LGT.GroupElement.spaceCoupling_eq_tanh, LGT.GroupElement.spaceCoupling]
  field_simp
  ring

/-- For the coupling `e^{-2x}` the probability of an open cell is `1 - tanh x`. -/
theorem couplingProb_exp (x : ℝ) :
    2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) = 1 - Real.tanh x := by
  have h1 := Real.exp_pos (-(2 * x))
  rw [← LGT.GroupElement.spaceCoupling_eq_tanh, LGT.GroupElement.spaceCoupling]
  field_simp
  ring

/-- The probabilities are in `[0, 1]`. -/
theorem boxProb_mem {n : Fin 3 → ℕ} {κ b J s : ℝ} {m : ℕ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hs : 0 ≤ s) : (∀ e, 0 ≤ boxProb n κ b J s m e) ∧ ∀ e, boxProb n κ b J s m e ≤ 1 := by
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hy : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hp := plaqCoupling_mem (κ := 1 / ((m : ℝ) + 1) * κ) (b := 1 / ((m : ℝ) + 1) * b)
    (by positivity) (by positivity)
  have hl := linkCoupling_mem (J := 1 / ((m : ℝ) + 1) * J) (s := 1 / ((m : ℝ) + 1) * s)
    (by positivity) (mul_nonneg hy.le hs)
  have ht0 : ∀ e : BoxPlaq n ⊕ BoxLink n, 0 ≤ freeCoupling n
      (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
      (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) e := fun e ↦ by
    rcases e with p | l
    exacts [(hp _).1, (hl _).1]
  have ht1 : ∀ e : BoxPlaq n ⊕ BoxLink n, freeCoupling n
      (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
      (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) e ≤ 1 := fun e ↦ by
    rcases e with p | l
    exacts [(hp _).2, (hl _).2]
  exact ⟨couplingProb_nonneg ht0 ht1, couplingProb_le_one ht0 ht1⟩

/-! ### The shells -/

/-- **Shells that are not good are rare, for a box inside of a larger system** `S`, for example of a
torus, with any values of everything outside of the larger sub-box: for `m ∈ M`, `s ∈ (0, h]` and
`k ≥ 1` the shell between the sub-boxes with `k` and `2k` blocks is not good with a probability of
at most `min (1, C₀ k³ e^{-c₀ k})`. `LGT.Z2.RareBadShellsWith`, with `s₁ = 1`, is the case that `S`
is the box. -/
def RareInnerShellsWith (C₀ c₀ : ℝ) (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h, ∀ (n : Fin 3 → ℕ) (V E : Type)
      [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (S : E → Finset V)
      (ι : BoxLink n ↪ V) (j : BoxPlaq n ⊕ BoxLink n ↪ E), IsBox (boxSet n) S ι j →
      ∀ P : E → ℝ, (∀ e, 0 ≤ P e) → (∀ e, P e ≤ 1) → (∀ e, P (j e) = boxProb n κ b J s m e) →
      ∀ (x : BoxVertex n) (k : ℕ), 1 ≤ k → IsDeep 2 (m + 1) x (2 * k) → ∀ η : Finset E,
        open scoped Classical in
        SpinClusters.mean S (outerValues ((ballCells 2 (m + 1) x (2 * k)).map j) P η) (fun O ↦
          if innerPart j O ∩ (ballCells 2 (m + 1) x (2 * k) \ ballCells 2 (m + 1) x k) ∈
            goodShells (ballLo 2 (m + 1) x k) (ballHi 2 (m + 1) x k)
              (ballLo 2 (m + 1) x (2 * k)) (ballHi 2 (m + 1) x (2 * k)) then 0 else 1) ≤
          shellBound C₀ c₀ k

/-- **Bad shells are rare**, if the dual correlations decay, for a box inside of a larger system
with any values outside, with constants that depend on `κ` and on the time steps only through those
of the decay. -/
theorem exists_rareBadShells_of_isBox {b J C₁ κ₁ : ℝ} (hb : 0 < b) (hJ : 0 < J) (hC₁ : 0 ≤ C₁)
    (hκ₁ : 0 < κ₁) : ∃ h > 0, ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ (κ : ℝ) (M : Set ℕ), 0 ≤ κ →
      DualDecayWith C₁ κ₁ M κ b → RareInnerShellsWith C₀ c₀ M κ b J h := by
  classical
  obtain ⟨s₀, C, c, hs₀, hC, hc, hmain⟩ :=
    exists_notGood_le_of_isBox hJ (β := 2 * b) (by positivity) hC₁ hκ₁ 5
  refine ⟨s₀, hs₀, C, c, hC.le, hc, fun κ M hκ H m hm s hs n V E _ _ _ _ S ι j
    hbox P hP0' hP1' hP x k hk hx η ↦ ?_⟩
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hy : 0 < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨hP0, hP1⟩ := boxProb_mem (n := n) (m := m) hκ hb.le hJ.le hs.1.le
  refine le_min ?_ ?_
  · refine (SpinClusters.mean_mono (outerValues_nonneg _ hP0' η) (outerValues_le_one _ hP1' η)
      (G := fun _ ↦ 1) fun O ↦ ?_).trans
        (SpinClusters.mean_const (outerValues_nonneg _ hP0' η) (outerValues_le_one _ hP1' η) 1).le
    split_ifs
    exacts [zero_le_one, le_rfl]
  · have hside : ∀ j, 0 < blockSide 2 (m + 1) j := blockSide_pos m.succ_pos
    have hdiv : ∀ j (y N : ℕ), (y + blockSide 2 (m + 1) j * N) / blockSide 2 (m + 1) j =
        y / blockSide 2 (m + 1) j + N := fun j y N ↦ Nat.add_mul_div_left _ _ (hside j)
    have hlo2 : ∀ j, ballLo 2 (m + 1) x (2 * k) j + blockSide 2 (m + 1) j * k =
        ballLo 2 (m + 1) x k j := fun j ↦ by
      have h1 := (hx j).1
      rw [ballLo, ballLo]
      rw [mul_left_comm] at h1 ⊢
      omega
    have hhi2 : ∀ j, ballHi 2 (m + 1) x k j + blockSide 2 (m + 1) j * k =
        ballHi 2 (m + 1) x (2 * k) j := fun j ↦ by
      rw [ballHi, ballHi, mul_left_comm]
      omega
    have hlohi : ∀ j, ballLo 2 (m + 1) x k j + blockSide 2 (m + 1) j * (2 * k) =
        ballHi 2 (m + 1) x k j := fun j ↦ by
      have h1 := (hx j).1
      rw [ballHi, ballLo]
      rw [mul_left_comm] at h1 ⊢
      omega
    have hn : ∀ j, ballHi 2 (m + 1) x (2 * k) j ≤ n j := fun j ↦ (hx j).2.le
    obtain ⟨hF, hW⟩ := H m hm n (ballLo 2 (m + 1) x (2 * k)) (ballHi 2 (m + 1) x (2 * k)) hn
    have hq : ∀ y : ℝ, 0 < y → 0 < 2 * y / (1 + y) := fun y hy ↦ by positivity
    have htanh : 0 < Real.tanh (1 / ((m : ℝ) + 1) * b) := GroupElement.tanh_pos (by positivity)
    refine hmain n _ _ _ _ V E S ι j hbox 2 (m + 1) k m.succ_pos hk
      (fun j ↦ (Nat.le_add_right _ _).trans (hlohi j).le) hn
      (fun j ↦ by rw [← hlo2, hdiv]) (fun j ↦ by rw [← hhi2, hdiv]) (fun j ↦ ?_) s
      ⟨hs.1.le, hs.2⟩ (1 - Real.exp (-(2 * (1 / ((m : ℝ) + 1) * s)))) ?_ ?_ ?_ P hP0' hP1'
      (plaqProb n κ b m) ?_ (fun p ↦ hP1 (.inl p)) (fun p _ ↦ hP _) (fun l _ ↦ (hP _).trans ?_)
      (fun p hp2 ↦ ?_) hF hW η
    · rw [← hhi2, ← hlohi, ← hlo2, hdiv, hdiv, hdiv]
      omega
    · exact sub_nonneg.2 (Real.exp_le_one_iff.2 (by have := mul_nonneg hy.le hs.1.le; linarith))
    · linarith [Real.exp_pos (-(2 * (1 / ((m : ℝ) + 1) * s)))]
    · have := Real.add_one_le_exp (-(2 * (1 / ((m : ℝ) + 1) * s)))
      push_cast
      linarith
    · rintro ⟨⟨y, i⟩, hy'⟩
      refine hq _ ?_
      change 0 < plaqCoupling _ _ i
      fin_cases i
      exacts [Real.exp_pos _, Real.exp_pos _, htanh]
    · obtain ⟨⟨y, i⟩, hy'⟩ := l
      change 2 * linkCoupling _ _ i / (1 + linkCoupling _ _ i) = if i = 2 then _ else _
      push_cast
      fin_cases i
      · exact (sub_sub_cancel _ _).symm.trans (congrArg (1 - ·) (one_sub_couplingProb_tanh _))
      · exact (sub_sub_cancel _ _).symm.trans (congrArg (1 - ·) (one_sub_couplingProb_tanh _))
      · exact couplingProb_exp _
    · obtain ⟨⟨y, i⟩, hy'⟩ := p
      dsimp only at hp2
      subst hp2
      refine le_of_eq ?_
      change _ = 1 - 2 * Real.tanh _ / (1 + Real.tanh _)
      rw [one_sub_couplingProb_tanh]
      push_cast
      ring_nf

/-- **Bad shells are rare**, if the dual correlations decay, with constants that depend on `κ` and
on the time steps only through those of the decay. -/
theorem exists_rareBadShellsWith {b J C₁ κ₁ : ℝ} (hb : 0 < b) (hJ : 0 < J) (hC₁ : 0 ≤ C₁)
    (hκ₁ : 0 < κ₁) : ∃ h > 0, ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ (κ : ℝ) (M : Set ℕ), 0 ≤ κ →
      DualDecayWith C₁ κ₁ M κ b → RareBadShellsWith C₀ c₀ 1 M κ b J h := by
  obtain ⟨h, hh, C₀, c₀, hC₀, hc₀, H⟩ := exists_rareBadShells_of_isBox hb hJ hC₁ hκ₁
  refine ⟨h, hh, C₀, c₀, hC₀, hc₀, fun κ M hκ hM m hm s hs n x k hk hx η ↦ ?_⟩
  obtain ⟨hP0, hP1⟩ := boxProb_mem (n := n) (m := m) hκ hb.le hJ.le hs.1.le
  have h1 := H κ M hκ hM m hm s hs n _ _ (boxSet n) (.refl _) (.refl _) (isBox_refl n) _ hP0 hP1
    (fun _ ↦ rfl) x k hk hx η
  rw [map_refl] at h1
  refine le_trans (le_of_eq ?_) h1
  refine congrArg _ (funext fun O ↦ ?_)
  rw [innerPart_refl]

/-- **Bad shells are rare**, if the dual correlations decay. -/
theorem exists_hasRareBadShells {M : Set ℕ} {κ b J : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hJ : 0 < J)
    (H : HasDualDecay M κ b) : ∃ h > 0, HasRareBadShells M κ b J h := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, H⟩ := H
  obtain ⟨h, hh, C₀, c₀, hC₀, hc₀, h1⟩ := exists_rareBadShellsWith hb hJ hC₁ hκ₁
  exact ⟨h, hh, C₀, c₀, hC₀, hc₀, 1, h1 κ M hκ H⟩

end LGT.Z2
