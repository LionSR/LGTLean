/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import QICLean.Entropy.Relative.KleinInequality
import QICLean.Analysis.TraceInequality.TraceMulBound

/-!
# Gibbs states and the variational principle

For a Hermitian matrix `H` on a finite basis, `gibbs H = e^{-H} / Tr e^{-H}` is the thermal state of
`H`; the inverse temperature is absorbed in `H`. The free energy is the least value of
`⟨H⟩_σ - S(σ)` over all density matrices `σ`:

`S(σ) - ⟨H⟩_σ ≤ log Tr e^{-H}`, with equality for `σ = gibbs H`.

This is Klein's inequality for the relative entropy of `σ` with respect to `gibbs H`. The file
mentions no gauge theory; it moves to QICLean.

## Main definitions

* `LGT.Thermal.gibbs` — the state `e^{-H} / Tr e^{-H}`.

## Main results

* `LGT.Thermal.entropy_sub_le_log_trace` — the variational principle.
* `LGT.Thermal.entropy_gibbs` — the entropy of the Gibbs state.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace LGT

namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- **The Gibbs state** `e^{-H} / Tr e^{-H}`; the inverse temperature is a factor of `H`. -/
def gibbs (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (NormedSpace.exp (-H)).trace⁻¹ • NormedSpace.exp (-H)

theorem posDef_exp (hH : H.IsHermitian) : (NormedSpace.exp H).PosDef := by
  have h : IsStrictlyPositive (NormedSpace.exp H) :=
    (Matrix.isUnit_exp H).isStrictlyPositive hH.isSelfAdjoint.exp_nonneg
  exact Matrix.isStrictlyPositive_iff_posDef.mp h

variable [Nonempty n]

/-- The partition function `Tr e^{-H}` is a positive number. -/
theorem trace_exp_eq (hH : H.IsHermitian) :
    (NormedSpace.exp (-H)).trace = ((NormedSpace.exp (-H)).trace.re : ℂ) ∧
      0 < (NormedSpace.exp (-H)).trace.re := by
  have h := (posDef_exp hH.neg).trace_pos
  rw [Complex.lt_def] at h
  exact ⟨Complex.ext rfl h.2.symm, h.1⟩

theorem trace_gibbs (hH : H.IsHermitian) : (gibbs H).trace = 1 := by
  have h := trace_exp_eq hH
  rw [gibbs, trace_smul, smul_eq_mul, inv_mul_cancel₀]
  rw [h.1]
  exact_mod_cast h.2.ne'

/-- The Gibbs state is an exponential: the partition function is a constant in the exponent. -/
theorem gibbs_eq_exp (hH : H.IsHermitian) :
    gibbs H = NormedSpace.exp
      (-H + ((-Real.log (NormedSpace.exp (-H)).trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
  have h := trace_exp_eq hH
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), gibbs]
  have h1 (c : ℝ) : NormedSpace.exp ((c : ℂ) • (1 : Matrix n n ℂ)) =
      ((Real.exp c : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  rw [h1, Real.exp_neg, Real.exp_log h.2, mul_smul_comm, mul_one, Complex.ofReal_inv, ← h.1]

theorem posDef_gibbs (hH : H.IsHermitian) : (gibbs H).PosDef := by
  rw [gibbs_eq_exp hH]
  exact posDef_exp (hH.neg.add (isHermitian_one.smul (by simp [isSelfAdjoint_iff])))

theorem log_gibbs (hH : H.IsHermitian) :
    CFC.log (gibbs H) =
      -H + ((-Real.log (NormedSpace.exp (-H)).trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [gibbs_eq_exp hH]
  exact CFC.log_exp _
    (hH.neg.add (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))).isSelfAdjoint

theorem re_trace_mul_log_gibbs (hH : H.IsHermitian) {σ : Matrix n n ℂ} (htr : σ.trace = 1) :
    (σ * CFC.log (gibbs H)).trace.re =
      -(σ * H).trace.re - Real.log (NormedSpace.exp (-H)).trace.re := by
  rw [log_gibbs hH, mul_add, trace_add, mul_neg, trace_neg, mul_smul_comm, mul_one, trace_smul,
    htr, smul_eq_mul, mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  ring

/-- **The variational principle** for the free energy: `S(σ) - ⟨H⟩_σ ≤ log Tr e^{-H}` for every
density matrix `σ`. -/
theorem entropy_sub_le_log_trace (hH : H.IsHermitian) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) :
    vonNeumannEntropy σ hσ.isHermitian ≤
      (σ * H).trace.re + Real.log (NormedSpace.exp (-H)).trace.re := by
  have h := quantumRelativeEntropy_nonneg hσ htr (posDef_gibbs hH).posSemidef (trace_gibbs hH)
    ((isUnit_iff_isUnit_det _).mp (posDef_gibbs hH).isUnit)
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, re_trace_mul_log_gibbs hH htr] at h
  rw [vonNeumannEntropy_eq_neg_trace_mul_log]
  linarith

/-- The entropy of the Gibbs state: equality in the variational principle. -/
theorem entropy_gibbs (hH : H.IsHermitian) :
    vonNeumannEntropy (gibbs H) (posDef_gibbs hH).isHermitian =
      (gibbs H * H).trace.re + Real.log (NormedSpace.exp (-H)).trace.re := by
  rw [vonNeumannEntropy_eq_neg_trace_mul_log, re_trace_mul_log_gibbs hH (trace_gibbs hH)]
  ring

end Thermal

end LGT
