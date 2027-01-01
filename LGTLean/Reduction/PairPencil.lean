/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairModes
import LGTLean.Reduction.JointMode
import LGTLean.Reduction.BlochMatrixLimit

/-!
# Comparison in each of the five pair sectors

Apply the same characteristic polynomial to a pencil of invariant
matrices. This proves the error estimate for each symmetry type
without any separation hypothesis. This file belongs in QICLean.
-/

open Matrix ManyBody ManyBody.PairMode

noncomputable section

namespace LGT

variable {I : Type*} [LinearOrder I] [Fintype I] {m r δ η : ℝ}

private def mix (a b : ℝ) (p q : PairCoefficients) : PairCoefficients :=
  ⟨a * p.x + b * q.x, a * p.y + b * q.y, a * p.z + b * q.z,
    a * p.u + b * q.u, a * p.v + b * q.v⟩

private theorem mix_energy (a b : ℝ) (p q : PairCoefficients) (d : ℕ) (j : PairMode) :
    energy d (mix a b p q) j = a * energy d p j + b * energy d q j := by
  cases j <;> simp only [energy, mix] <;> ring

private theorem mix_operator (a b : ℝ) (p q : PairCoefficients) :
    pairOperator I (mix a b p q) = (a : ℂ) • pairOperator I p + (b : ℂ) • pairOperator I q := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pairOperator, parityLift,
    Matrix.of_apply, parityMix, pairEven_apply, pairOdd_apply, mix]
  split_ifs <;> push_cast <;> ring

theorem IsFormComparison.pair_mode (hd : 2 ≤ Fintype.card I) {p q : PairCoefficients}
    (h : IsFormComparison (pairOperator I p) (pairOperator I q) m r δ η)
    {j : PairMode} (hj : 0 < multiplicity (Fintype.card I) j) :
    let x := energy (Fintype.card I) p j
    let y := energy (Fintype.card I) q j
    |x - y| ≤ δ ∧ |(x - m) - (y - r)| ≤ η * (y - r) := by
  refine IsJointMode.compare (fun a b ↦ ?_) h
  rw [← mix_operator, ← mix_energy]
  exact mem_spectrum_pairOperator hd _ hj

private theorem sub_energy (p q : PairCoefficients) (d : ℕ) (j : PairMode) :
    energy d (mix 1 (-1) p q) j = energy d p j - energy d q j := by
  rw [mix_energy]
  ring

private theorem sub_operator (p q : PairCoefficients) :
    pairOperator I (mix 1 (-1) p q) = pairOperator I p - pairOperator I q := by
  rw [mix_operator]
  simp [sub_eq_add_neg]

private theorem real_entry (c : PairCoefficients) (i j : ArrowPair I) :
    (pairOperator I c i j).im = 0 := by
  simp only [pairOperator, parityLift, Matrix.of_apply, parityMix, pairEven_apply, pairOdd_apply]
  split_ifs <;> simp

/-- Compare the *changes* in a labelled energy. Only real entries need
to be controlled. The cancelled constant can be arbitrarily large. -/
theorem pair_mode_difference [Nonempty (ArrowPair I)] (hd : 2 ≤ Fintype.card I)
    {p q p' q' : PairCoefficients} {j : PairMode} (hj : 0 < multiplicity (Fintype.card I) j)
    (h : ∀ i k, Fintype.card (ArrowPair I) * |((pairOperator I p - pairOperator I q) i k).re -
      ((pairOperator I p' - pairOperator I q') i k).re| ≤ δ) :
    let d := Fintype.card I
    |(energy d p j - energy d q j) - (energy d p' j - energy d q' j)| ≤ δ := by
  let r := mix 1 (-1) (mix 1 (-1) p q) (mix 1 (-1) p' q')
  let n := (Fintype.card (ArrowPair I) : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hh (i k) : ‖(pairOperator I r - (0 : ℂ) • 1) i k‖ ≤ δ / n := by
    rw [zero_smul, sub_zero, le_div_iff₀ hn, mul_comm]
    have hr : ‖pairOperator I r i k‖ = |(pairOperator I r i k).re| := by
      conv_lhs => rw [← Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (real_entry r i k))]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hr, show pairOperator I r = _ from sub_operator _ _, sub_operator, sub_operator,
      Matrix.sub_apply, Complex.sub_re]
    exact h i k
  obtain ⟨i⟩ := ‹Nonempty (ArrowPair I)›
  have hδ := (norm_nonneg _).trans (hh i i)
  have hb := norm_sub_le_of_mem_spectrum hδ hh (mem_spectrum_pairOperator hd r hj)
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, show Fintype.card (ArrowPair I) = _ from rfl,
    mul_div_cancel₀ _ hn.ne'] at hb
  simpa only [r, sub_energy] using hb

end LGT

end
