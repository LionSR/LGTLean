/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EqualLegs
import LGTLean.Models.SU3Vertex.ChainGram
import LGTLean.Net.Krylov.DiagonalMass

/-!
# The cubic relation on equal legs

The two shifts are controlled even after changing scale
by the ground amplitudes. The diagonal spacing grows at
least quadratically in the excess.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (N n t : ℕ)

def down (i : ℕ) := 4 * (i : ℝ) ^ 3

def up (i : ℕ) := down (N - i)

def diag (i : ℕ) := (chainDiagonal t 0 0 0 N N N i).re

def ketAt := equalLegs.signedKet false N t

theorem residual :
    ResidualBand (n + 1) down (up (n + 1)) (equalLegs.amplitude n t) (down (n + 1)) where
  pos _ := equalLegs.amplitude_pos n t
  nn := by unfold down; positivity
  left := by simp [down]
  right := by simp [up, down]
  down i hi := by unfold down; exact ⟨by positivity, by gcongr⟩
  up i hi := by unfold up down; exact ⟨by positivity, by gcongr; omega⟩
  prev i hi := by
    unfold down
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((equalLegs_profile n t).prev hi) (by norm_num)
  next i hi := by
    unfold up down
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((equalLegs_profile n t).next hi) (by norm_num)

theorem gap (i : ℕ) (hi : i < N) : 4 * (t : ℝ) ^ 2 ≤ diag N t i - diag N t (i + 1) :=
  (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 28)).trans
    (chainDiagonal_charge t 0 0 0 N N N (by simpa [chainLength] using hi))

theorem ketAt_eq (i : ℕ) :
    ketAt N t i = alt ℂ (chainKet false t 0 0 0 N N N) i := by
  simp [ketAt, signedKet, equalLegs, alt, state, chainKet, triangle, rise]

theorem harmonicAt (i : ℕ) : ketAt N t i ∈ harmonic := by
  rw [ketAt_eq, alt]
  exact Submodule.smul_mem _ _ (chainKet_mem_harmonic _ _ _ _ _ _ _ _ _)

theorem action {i : ℕ} (hi : i ≤ N) :
    cubicOperator (ketAt N t i) = (diag N t i : ℂ) • ketAt N t i +
      (down i : ℂ) • ketAt N t (i - 1) - (up N i : ℂ) • ketAt N t (i + 1) := by
  have hd (j : ℕ) : (down j : ℂ) = chainLower 0 0 0 j := by
    simp [down, chainLower]; ring
  have hu (j : ℕ) : (up N j : ℂ) = chainUpper N N N j := by
    simp [up, down, chainUpper]; ring
  simp only [ketAt_eq, diag, chainDiagonal_real, hd, hu, alt, map_smul]
  cases i with
  | zero =>
    rw [cubicOperator_chainKet_zero false t N N N (by decide), chainLower_zero (by decide)]
    module
  | succ i =>
    rw [cubicOperator_chainKet_succ _ _ _ _ _ _ _ _ (by simpa [chainLength] using hi),
      Nat.add_sub_cancel, pow_succ, pow_succ]
    module

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
