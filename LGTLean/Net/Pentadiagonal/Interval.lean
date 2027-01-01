/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Complex

/-!
# One set of inequalities for a spectral interval

The inequalities below refer only to the two matrices and an upper bound `M²`.
The position at which to compare the two eigenvector entries may depend on the
eigenvalue. We take the largest position up to which the coupling dominates the
two diagonals, or zero when no positive position has this property.
-/

open Module

noncomputable section

namespace ManyBody.Pentadiagonal

open Test

variable {n : ℕ} {k i : ℤ} {μ M : ℝ} {P : Bool → Rows} {X Y : Rows}

theorem Test.T_nonneg (hX : IsRegular n X) (hY : IsRegular n Y)
    (b : LocalBounds n M X Y) (hi : 0 ≤ i) (hin : i + 2 ≤ n) : 0 ≤ T X Y i :=
  add_nonneg (mul_nonneg (hX.b i (by omega) (by omega)) (hY.a _ (by omega) (by omega)))
    (mul_nonneg (hY.b _ (by omega) (by omega)) (b.h i hi hin).le)

theorem LocalBounds.mono (b : LocalBounds n M X Y) (hX : IsRegular n X) (hY : IsRegular n Y)
    (hu : μ ≤ M) : LocalBounds n μ X Y where
  h := b.h
  K := fun i hi hin ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu
    (hX.b i (by omega) (by omega))) (b.K i hi hin)
  N := b.N
  side := b.side
  W := b.W
  one := fun i hi hin ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (T_nonneg hX hY b (by omega) hin))
    (b.one i hi hin)
  first := b.first

/-- Conditions for an interval of positive eigenvalues. The disjunction permits
some rows to fail the bound with `M`, provided they satisfy a bound using the
preceding diagonals instead. -/
structure IntervalBounds (n : ℕ) (M : ℝ) (P : Bool → Rows) : Prop where
  /-- All rows have the required signs and endpoints. -/
  regular : ∀ b, IsRegular n (P b)
  /-- Local estimates common to the whole interval. -/
  localBounds : ∀ b, LocalBounds n M (P b) (P (!b))
  /-- Alternative for the remaining rows. -/
  alternative : ∀ b (i : ℤ), 1 ≤ i → i + 2 ≤ n →
    T (P b) (P (!b)) i * M ^ 2 < S (P b) (P (!b)) i ∨
      ∀ a (j : ℤ), 0 ≤ j → j ≤ i →
        T (P b) (P (!b)) i * (12 * (P a j).diag) ^ 2 < S (P b) (P (!b)) i

namespace IntervalBounds

variable (h : IntervalBounds n M P)
include h

/-- Find a common position for both orders of the recurrence. -/
theorem exists_certificate (hn : 0 < n) (hp : 0 < μ) (hu : μ ≤ M) :
    ∃ k, Certificate n μ k P := by
  classical
  let early (k : ℤ) := k ≠ 0 → ∀ b (i : ℤ), 0 ≤ i → i ≤ k → 12 * (P b i).diag < μ
  let I := (Finset.Ico 0 (n : ℤ)).filter early
  have hI : I.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
      fun h ↦ False.elim (h rfl)⟩⟩
  let k := I.max' hI
  obtain ⟨hk, he⟩ := Finset.mem_filter.mp (I.max'_mem hI)
  have hk' : 0 ≤ k ∧ k < n := Finset.mem_Ico.mp hk
  refine ⟨k, hp, hk', h.regular, he, fun b ↦ ?_⟩
  have hb := h.localBounds b
  refine ⟨hb.mono (h.regular _) (h.regular _) hu, ?_⟩
  intro i hi hin
  have ht := T_nonneg (h.regular _) (h.regular _) hb (i := i) (by omega) hin
  rcases h.alternative b i (by omega) hin with hs | hs
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) ht) hs
  by_contra! hfail
  have hi' : early i := by
    intro _ a j hj hji
    by_contra! hdiag
    exact (hs a j hj hji).not_ge (hfail.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hdiag 2) ht))
  exact hi.not_ge (Finset.le_max' I i
    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hi'⟩))

/-- All positive real eigenvalues up to `M²` have geometric multiplicity at most one.
The statement also holds in dimension one, without a prescribed position. -/
theorem finrank_eigenspace_le_one (hp : 0 < μ) (hu : μ ≤ M) :
    finrank ℝ (End.eigenspace (operator n (P true) * operator n (P false)) (μ ^ 2)) ≤ 1 := by
  by_cases hn : 0 < n
  · obtain ⟨_, c⟩ := h.exists_certificate hn hp hu
    exact c.finrank_eigenspace_le_one
  have hd : finrank ℝ (Seq n) ≤ 1 := by simp [Seq, show n = 0 by omega]
  exact (Submodule.finrank_le _).trans hd

end IntervalBounds

end ManyBody.Pentadiagonal
