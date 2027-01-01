/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Algebra

/-!
# Compressing two pairs of winding observations

The adjoint of an exact statistical simulation sends every measurable
operator in the storage to a measurable input operator. The converse
obstruction below only needs this algebraic necessary condition, and
even allows any nonzero matrix in place of the encoding isometry.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]
variable {H : Type*} [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
  {β : G → AddChar G ℂ} {γ : H → AddChar H ℂ} {n d : ℕ} {V : Matrix G H ℂ}

/-- The compression takes the pair observation on `G` into the pair observation on `H`. -/
def Respects (β : G → AddChar G ℂ) (γ : H → AddChar H ℂ)
    (n d : ℕ) (V : Matrix G H ℂ) : Prop :=
  ∀ M, Seen β n d M → Seen γ n d (Vᴴ * M * V)

lemma Respects.same_label (h : Respects β γ 0 d V) {i j : G} {x y : H}
    (hi : V i x ≠ 0) (hj : V j y ≠ 0) (he : label β d i = label β d j) :
    label γ d x = label γ d y := by
  have hh : Seen β 0 d (single i j 1) := by
    refine seen_zero_iff.mpr ?_
    intro u v huv
    have hu : i = u ∧ j = v := by simpa [single_apply] using huv
    rwa [← hu.1, ← hu.2]
  apply seen_zero_iff.mp (h _ hh) x y
  have heq : (Vᴴ * single i j (1 : ℂ) * V) x y = star (V i x) * V j y := by
    simp [Matrix.mul_apply, single_apply, ite_and, mul_ite, ite_mul]
  rw [heq]
  exact mul_ne_zero (star_ne_zero.mpr hi) hj

omit [AddCommGroup G] [AddCommGroup H] [Fintype H] [DecidableEq H] in
private lemma diag_entry (V : Matrix G H ℂ) (s : G → Prop) [DecidablePred s] (x : H) :
    (Vᴴ * diagonal (fun i => if s i then (1 : ℂ) else 0) * V) x x =
      ↑(∑ i, if s i then ‖V i x‖ ^ 2 else 0 : ℝ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_diagonal]
  by_cases hs : s i
  · simp [hs, Complex.conj_mul']
  · simp [hs]

lemma Respects.translate (h : Respects β γ n d V)
    {i : G} {x : H} (hi : V i x ≠ 0) (a : Torsion H d) :
    ∃ j, V j (x + n • a.val) ≠ 0 ∧ label β d (j - i) ∈ readings β n d := by
  classical
  let s : G → Prop := fun j => label β d (j - i) ∈ readings β n d
  have he := (h _ (seen_readings (β := β) (d := d) (n := n) i)).const_diagonal a x
  rw [diag_entry V s, diag_entry V s, Complex.ofReal_inj] at he
  have hs : s i := by
    refine ⟨⟨0, smul_zero _⟩, ?_⟩
    simp
  have hp : 0 < ∑ j, if s j then ‖V j x‖ ^ 2 else 0 := by
    refine Finset.sum_pos' (fun j _ => by split <;> positivity) ⟨i, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left hs]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)
  by_contra! hno
  have hz : ∑ j, (if s j then ‖V j (x + n • a.val)‖ ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    · rename_i hj
      have hh : V j (x + n • a.val) = 0 := by
        by_contra hne
        exact hno j hne hj
      simp [hh]
    · rfl
  exact hp.ne (hz.symm.trans he)

/-- Compressing both pairs bounds the number of distinct central labels
reachable from a single one. The bound only uses the two indicated
commutation tests and requires no normalization of the compression. -/
theorem count_le (hV : V ≠ 0) (h₀ : Respects β γ 0 d V)
    (h : Respects β γ n d V) : count γ n d ≤ count β n d := by
  classical
  obtain ⟨i, x, hi⟩ : ∃ i x, V i x ≠ 0 := by
    by_contra! hno
    exact hV (Matrix.ext fun i x => hno i x)
  choose a ha using (show ∀ z : readings γ n d, ∃ a : Torsion H d,
      label γ d (n • a.val) = z.val from fun z => z.property)
  choose j hj hk using fun z => h.translate hi (a z)
  have : Finite (readings β n d) := (Set.finite_range _).to_subtype
  let f : readings γ n d → readings β n d :=
    fun z => ⟨label β d (j z - i), hk z⟩
  apply Nat.card_le_card_of_injective f
  intro u v huv
  have he := label_sub_iff.mp
    (show label β d (j u - i) = label β d (j v - i) from congrArg Subtype.val huv)
  have hxy := label_add_iff.mp (h₀.same_label (hj u) (hj v) he)
  exact Subtype.ext ((ha u).symm.trans (hxy.trans (ha v)))

end LGT.Ribbons
