/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.ZNStator
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# The rotation of the control that gives the magnetic evolution

A stator `S = c Σ_m Q^m ⊗ |m̃⟩` of a unitary `Q` with `Q^N = 1`, for instance the product `Q_□` of
the link operators of a plaquette, satisfies `Q̃ S = S Q†`. Hence

`e^{-iθ(Q̃ + Q̃†)} S = S e^{-iθ(Q + Q†)}`

for every `θ` (`LGT.Digital.exp_shift_add_adjoint_mul_stator`). For the magnetic Hamiltonian
`H_B = λ_B (Q_□ + Q_□†)` of a plaquette and the time `τ` the rotation of the control is
`e^{-iλ_Bτ(Q̃ + Q̃†)}`.

**Local fix (angle of the rotation):** arXiv:1607.03656, line 139, uses the rotation
`Ṽ_B = e^{-2iλ_Bτ(Q̃ + Q̃†)}` and states `Ṽ_B S_□ = S_□ e^{-iH_Bτ}` (line 142), with `H_B` as in
line 95. This rotation gives the evolution for the time `2τ`; the statement holds only when
`e^{-iH_Bτ}` is the identity (`LGT.Digital.printed_rotation_mul_stator_iff`), which fails for every
`λ_Bτ` between `0` and `π` when `Q` has the eigenvalue `1`
(`LGT.Digital.printed_rotation_mul_stator_ne`). See
`docs/paper-gaps/zfrc16_letter_magnetic_angle.tex`.

The statements hold for every `N ≥ 1`, in particular for the group `ℤ₂` of the source, where
`Q̃ + Q̃† = 2 Q̃` and the rotation is `e^{-2iλ_BτQ̃}`; line 320 of the source has this form.

## Main results

* `LGT.Digital.isStatorEigenpair_shift_add_adjoint` — `(Q̃ + Q̃†) S = S (Q + Q†)`.
* `LGT.Digital.exp_shift_add_adjoint_mul_stator`, `LGT.Digital.printed_rotation_mul_stator_iff`,
  `LGT.Digital.printed_rotation_mul_stator_ne`.
-/

open Matrix NormedSpace
open scoped Kronecker

noncomputable section

namespace LGT

namespace Digital

variable {a : Type*} [Fintype a] [DecidableEq a] {N : ℕ} [NeZero N]

theorem conjTranspose_zmodShift_mul_self :
    (zmodShift ℂ N)ᴴ * zmodShift ℂ N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, zmodShift, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + 1) (fun k _ hk ↦ by simp [hk]) (by simp)]
  by_cases h : i = j <;> simp [h]

/-- **The control operator `Q̃ + Q̃†` acts on the stator of `Q` as `Q + Q†`.** Source:
arXiv:1607.03656, line 138. -/
theorem isStatorEigenpair_shift_add_adjoint {Q : Matrix a a ℂ} (hU : Qᴴ * Q = 1)
    (hQ : Q ^ N = 1) (c : ℂ) :
    IsStatorEigenpair (stator (ctrlPow Q) (fun _ : ZMod N ↦ c)) (Q + Qᴴ)
      (zmodShift ℂ N + (zmodShift ℂ N)ᴴ) := by
  have h := isStatorEigenpair_ctrlPow_conjTranspose hU hQ c
  have h' : IsStatorEigenpair (stator (ctrlPow Q) (fun _ : ZMod N ↦ c)) Q (zmodShift ℂ N)ᴴ := by
    have h1 := congrArg (fun M ↦ ((1 : Matrix a a ℂ) ⊗ₖ (zmodShift ℂ N)ᴴ) * M * Q) h
    beta_reduce at h1
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, conjTranspose_zmodShift_mul_self, Matrix.one_mul,
      one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Qᴴ, hU,
      Matrix.mul_one] at h1
    exact h1.symm
  rw [add_comm Q]
  exact h.add h'

/-- **The rotation of the control by the angle `θ` evolves the stator with `Q + Q†` for the time
`θ`.** With `Q = Q_□` and `θ = λ_B τ` this is the magnetic evolution of one plaquette. Source:
arXiv:1607.03656, lines 138–143, where the angle is printed as `2 λ_B τ`. -/
theorem exp_shift_add_adjoint_mul_stator {Q : Matrix a a ℂ} (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1)
    (c : ℂ) (θ : ℝ) :
    ((1 : Matrix a a ℂ) ⊗ₖ exp ((-(θ * Complex.I)) • (zmodShift ℂ N + (zmodShift ℂ N)ᴴ))) *
        stator (ctrlPow Q) (fun _ : ZMod N ↦ c) =
      stator (ctrlPow Q) (fun _ : ZMod N ↦ c) * exp ((-(θ * Complex.I)) • (Q + Qᴴ)) :=
  ((isStatorEigenpair_shift_add_adjoint hU hQ c).smul _).exp

/-- A stator with a nonzero initial amplitude can be cancelled on the left. -/
theorem stator_ctrlPow_mul_cancel {Q A B : Matrix a a ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : stator (ctrlPow Q) (fun _ : ZMod N ↦ c) * A =
      stator (ctrlPow Q) (fun _ : ZMod N ↦ c) * B) : A = B := by
  ext i k
  have h1 := congrFun (congrFun h (i, 0)) k
  simp only [Matrix.mul_apply, stator_ctrlPow_apply, ZMod.val_zero, pow_zero, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h1
  exact mul_left_cancel₀ hc h1

/-- **The printed rotation gives the magnetic evolution only when that evolution is the identity.**
Source: arXiv:1607.03656, lines 139–143. -/
theorem printed_rotation_mul_stator_iff {Q : Matrix a a ℂ} (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1)
    {c : ℂ} (hc : c ≠ 0) (θ : ℝ) :
    ((1 : Matrix a a ℂ) ⊗ₖ exp ((-((2 * θ : ℝ) * Complex.I)) •
          (zmodShift ℂ N + (zmodShift ℂ N)ᴴ))) * stator (ctrlPow Q) (fun _ : ZMod N ↦ c) =
        stator (ctrlPow Q) (fun _ : ZMod N ↦ c) * exp ((-(θ * Complex.I)) • (Q + Qᴴ)) ↔
      exp ((-(θ * Complex.I)) • (Q + Qᴴ)) = 1 := by
  have h2 : exp ((-((2 * θ : ℝ) * Complex.I)) • (Q + Qᴴ)) =
      exp ((-(θ * Complex.I)) • (Q + Qᴴ)) * exp ((-(θ * Complex.I)) • (Q + Qᴴ)) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  rw [exp_shift_add_adjoint_mul_stator hU hQ, h2]
  constructor
  · intro h
    have h3 := stator_ctrlPow_mul_cancel hc h
    have h4 := Matrix.isUnit_exp ((-(θ * Complex.I)) • (Q + Qᴴ))
    exact h4.mul_left_cancel (h3.trans (Matrix.mul_one _).symm)
  · intro h
    rw [h, Matrix.mul_one]

/-- **The printed rotation is wrong for every `λ_B τ` between `0` and `π`**, for a unitary `Q` with
the eigenvalue `1`, as the product of the link operators of a plaquette has. -/
theorem printed_rotation_mul_stator_ne {Q : Matrix a a ℂ} (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1)
    {c : ℂ} (hc : c ≠ 0) {ψ : a → ℂ} (hψ : ψ ≠ 0) (h1 : Q *ᵥ ψ = ψ) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < Real.pi) :
    ((1 : Matrix a a ℂ) ⊗ₖ exp ((-((2 * θ : ℝ) * Complex.I)) •
          (zmodShift ℂ N + (zmodShift ℂ N)ᴴ))) * stator (ctrlPow Q) (fun _ : ZMod N ↦ c) ≠
        stator (ctrlPow Q) (fun _ : ZMod N ↦ c) * exp ((-(θ * Complex.I)) • (Q + Qᴴ)) := by
  rw [Ne, printed_rotation_mul_stator_iff hU hQ hc]
  intro h
  have h2 : Qᴴ *ᵥ ψ = ψ := by
    conv_lhs => rw [← h1, mulVec_mulVec, hU, one_mulVec]
  have h3 : ((-(θ * Complex.I)) • (Q + Qᴴ)) *ᵥ ψ = (-(2 * θ * Complex.I)) • ψ := by
    rw [smul_mulVec, add_mulVec, h1, h2, ← two_smul ℂ ψ, smul_smul]
    congr 1
    ring
  have h4 := SpectralFilter.exp_mulVec_of_mulVec_eq_smul _ h3
  rw [h, one_mulVec] at h4
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  have h5 : Complex.exp (-(2 * θ * Complex.I)) = 1 := by
    have h6 := congrFun h4 i
    rw [Pi.smul_apply, smul_eq_mul] at h6
    exact mul_right_cancel₀ hi (h6.symm.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h5
  have h7 : -θ = n * Real.pi := by
    have h8 : ((-θ : ℝ) : ℂ) * (2 * Complex.I) = ((n * Real.pi : ℝ) : ℂ) * (2 * Complex.I) := by
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) h8
  have h9 : (-1 : ℝ) < n := by
    by_contra! h10
    nlinarith [Real.pi_pos]
  have h11 : (n : ℝ) < 0 := by
    by_contra! h10
    nlinarith [Real.pi_pos]
  have h12 : (-1 : ℤ) < n := by exact_mod_cast h9
  have h13 : n < 0 := by exact_mod_cast h11
  omega

end Digital

end LGT

end
