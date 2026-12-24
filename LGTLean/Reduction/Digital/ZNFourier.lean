/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.ZNStator
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import QICLean.Analysis.Real.ComplexSqrt

/-!
# The `ℤ_N` clock and the Fourier transform

For `ℤ_N` the source writes the link operators as the clock `P |m⟩ = e^{2πim/N} |m⟩` and the
cyclic shift `Q |m⟩ = |m + 1⟩`, and uses a unitary `V_D` with `Q = V_D† P V_D` to turn the
Q-stator into the P-stator, which implements the gauge–matter interactions. The source defines
`V_D` only through this relation. Here it is the discrete Fourier transform
`(V_D)_{km} = N^{-1/2} e^{2πikm/N}`: it is unitary and `Q = V_D† P V_D`, so that the P-stator
relation `P̃ S_P = S_P Q†` of `LGT.Digital.isStatorEigenpair_pStator` holds with this `V_D`.

For `ℤ_3` the source writes the interactions through logarithms of the clock:
`log P = (2π/(3√3)) (P - P†)`, which holds for the principal logarithm, and
`𝒰'_i = e^{i (3/2π) log P_i log P̃} = e^{i (2π/9) (P_i - P_i†)(P̃ - P̃†)}`.
These exponentials are the controlled powers of the inverse clock `Σ_m P^{-m} ⊗ |m̃⟩⟨m̃|`, for
every `N` with `N/2π` in place of `3/2π`.

**Local fix (sign of the exponent of `𝒰_i`):** the interaction `𝒰_i = Σ_m Q_i^m ⊗ |m̃⟩⟨m̃|`
of lines 846–849, which gives the stator relation `Q̃ S_Q = S_Q Q†`, is
`e^{-i (3/2π) log Q_i log P̃}`; the source writes `+i` in `Eq:Z3StatorQUqp` and in both displays
`Eq:Z3StatorQUpp`. The library keeps the sum `LGT.Digital.ctrlPow` as the definition, and
`LGT.Digital.exp_log_zmodClock_kronecker` records the sign. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the `ℤ_N`
operators (lines 806–813), the `ℤ_N` interaction (lines 846–849), the `ℤ_3` interaction and
its logarithmic forms (lines 894–909), the transformation `V_D` with `Q = V_D† P V_D` and the
P-stator (lines 899–923).

## Main definitions

* `LGT.Digital.zmodClock` — the clock `P |m⟩ = e^{2πim/N} |m⟩`.
* `LGT.Digital.zmodFourier` — the Fourier transform `(V_D)_{km} = N^{-1/2} e^{2πikm/N}`.

## Main results

* `LGT.Digital.zmodClock_pow` — `P^N = 1`.
* `LGT.Digital.zmodFourier_conjTranspose_mul_self` — `V_D† V_D = 1`.
* `LGT.Digital.zmodFourier_mul_zmodShift` — `V_D Q = P V_D`.
* `LGT.Digital.zmodShift_eq_zmodFourier` — `Q = V_D† P V_D`.
* `LGT.Digital.isStatorEigenpair_pStator_zmodFourier` — `P̃ S_P = S_P Q†` with
  `S_P = Ṽ_D S_Q`.
* `LGT.Digital.log_stdAddChar` — the principal logarithm of the clock.
* `LGT.Digital.zmodClock_three_log` — `log P = (2π/(3√3)) (P - P†)` for `ℤ_3`.
* `LGT.Digital.exp_log_zmodClock_kronecker` — `e^{i (N/2π) log P ⊗ log P̃} = Σ_m P^{-m} ⊗ |m̃⟩⟨m̃|`.
* `LGT.Digital.exp_zmodClock_three_kronecker` —
  `e^{i (2π/9) (P - P†) ⊗ (P̃ - P̃†)} = Σ_m P^{-m} ⊗ |m̃⟩⟨m̃|` for `ℤ_3`.
-/

open Matrix ZMod
open scoped Kronecker ComplexConjugate

noncomputable section

namespace LGT

namespace Digital

variable (N : ℕ) [NeZero N]

/-- **The `ℤ_N` clock** `P |m⟩ = e^{2πim/N} |m⟩`, the diagonal matrix of the standard character
of `ZMod N`. Source: arXiv:1607.08121, lines 806–813. -/
def zmodClock : Matrix (ZMod N) (ZMod N) ℂ :=
  diagonal fun m ↦ stdAddChar m

/-- The diagonal entries of the clock are `e^{2πim/N}`. -/
theorem zmodClock_apply_self (m : ZMod N) :
    zmodClock N m m = Complex.exp (2 * Real.pi * Complex.I * m.val / N) := by
  rw [zmodClock, diagonal_apply_eq, stdAddChar_apply, toCircle_apply]

/-- **`P^N = 1`.** Source: arXiv:1607.08121, line 809. -/
theorem zmodClock_pow : zmodClock N ^ N = 1 := by
  rw [zmodClock, diagonal_pow, ← diagonal_one]
  congr 1
  funext m
  rw [Pi.pow_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- **The `ℤ_N` Fourier transform** `(V_D)_{km} = N^{-1/2} e^{2πikm/N}`, a unitary with
`Q = V_D† P V_D`. Source: arXiv:1607.08121, lines 899–900. -/
def zmodFourier : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun k m ↦ Complex.invSqrt N * stdAddChar (k * m)

theorem conj_stdAddChar (x : ZMod N) : conj (stdAddChar x) = stdAddChar (-x) := by
  rw [stdAddChar_apply, stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem conj_invSqrt (x : ℝ) : conj (Complex.invSqrt x) = Complex.invSqrt x := by
  rw [Complex.invSqrt, map_inv₀, Complex.conj_ofReal]

/-- **The Fourier transform is unitary**: `V_D† V_D = 1`. -/
theorem zmodFourier_conjTranspose_mul_self : (zmodFourier N)ᴴ * zmodFourier N = 1 := by
  ext m m'
  simp only [Matrix.mul_apply, conjTranspose_apply, zmodFourier, of_apply, star_mul',
    RCLike.star_def, conj_invSqrt, conj_stdAddChar]
  have h : ∀ k : ZMod N, Complex.invSqrt N * stdAddChar (-(k * m)) *
      (Complex.invSqrt N * stdAddChar (k * m')) =
      Complex.invSqrt N * Complex.invSqrt N * stdAddChar (k * (m' - m)) := fun k ↦ by
    rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar N),
    Complex.invSqrt_mul_self N.cast_nonneg, Matrix.one_apply, ZMod.card]
  by_cases hm : m = m'
  · simp [hm, NeZero.ne N]
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hm)), ite_eq_right hm, Nat.cast_zero, mul_zero]

theorem zmodFourier_mul_self_conjTranspose : zmodFourier N * (zmodFourier N)ᴴ = 1 :=
  mul_eq_one_comm.mp (zmodFourier_conjTranspose_mul_self N)

/-- **`V_D Q = P V_D`**: the Fourier transform carries the shift to the clock. -/
theorem zmodFourier_mul_zmodShift :
    zmodFourier N * zmodShift ℂ N = zmodClock N * zmodFourier N := by
  ext k m'
  rw [Matrix.mul_apply, zmodClock, diagonal_mul, Finset.sum_eq_single (m' + 1)]
  · simp only [zmodFourier, zmodShift, of_apply, ite_true, mul_one, mul_add,
      AddChar.map_add_eq_mul]
    ring
  · intro m _ hm
    simp [zmodShift, hm]
  · simp

/-- **`Q = V_D† P V_D`.** Source: arXiv:1607.08121, line 899. -/
theorem zmodShift_eq_zmodFourier :
    zmodShift ℂ N = (zmodFourier N)ᴴ * zmodClock N * zmodFourier N := by
  rw [Matrix.mul_assoc, ← zmodFourier_mul_zmodShift, ← Matrix.mul_assoc,
    zmodFourier_conjTranspose_mul_self, Matrix.one_mul]

/-- **The P-stator relation with the Fourier transform**: `P̃ S_P = S_P Q†` for
`S_P = Ṽ_D S_Q`, with `Ṽ_D` the Fourier transform of the control. Source: arXiv:1607.08121,
lines 916–923. -/
theorem isStatorEigenpair_pStator_zmodFourier {a : Type*} [Fintype a] [DecidableEq a]
    {Q : Matrix a a ℂ} (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1) (c : ℂ) :
    IsStatorEigenpair (((1 : Matrix a a ℂ) ⊗ₖ zmodFourier N) * stator (ctrlPow Q) fun _ ↦ c)
      Qᴴ (zmodClock N) :=
  isStatorEigenpair_pStator hU hQ c (zmodFourier_conjTranspose_mul_self N)
    (zmodShift_eq_zmodFourier N)

/-! ### Logarithms of the clock -/

/-- **The principal logarithm of the clock**: `log e^{2πim/N} = 2πi m/N` with `m` the
representative of least absolute value, `-N/2 < m ≤ N/2`. -/
theorem log_stdAddChar (m : ZMod N) :
    Complex.log (stdAddChar m) = 2 * Real.pi * Complex.I * m.valMinAbs / N := by
  have hv := m.valMinAbs_mem_Ioc
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have him : (2 * Real.pi * Complex.I * m.valMinAbs / N : ℂ).im =
      2 * Real.pi * m.valMinAbs / N := by
    have : (2 * Real.pi * Complex.I * m.valMinAbs / N : ℂ) =
        ((2 * Real.pi * m.valMinAbs / N : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  have h1 : (-N : ℝ) < m.valMinAbs * 2 := by exact_mod_cast hv.1
  have h2 : (m.valMinAbs * 2 : ℝ) ≤ N := by exact_mod_cast hv.2
  conv_lhs => rw [← ZMod.coe_valMinAbs m, stdAddChar_coe]
  apply Complex.log_exp <;> rw [him]
  · rw [lt_div_iff₀ hN]
    nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ hN]
    nlinarith [Real.pi_pos]

/-- `e^{iθ} - e^{-iθ} = 2i sin θ`. -/
theorem exp_mul_I_sub_exp_neg_mul_I (θ : ℂ) :
    Complex.exp (θ * Complex.I) - Complex.exp (-θ * Complex.I) = 2 * Complex.sin θ * Complex.I := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- **The `ℤ_3` logarithm**: `log P = (2π/(3√3)) (P - P†)`, entrywise with the principal
logarithm on the diagonal. Source: arXiv:1607.08121, line 905. -/
theorem zmodClock_three_log :
    ((2 * Real.pi / (3 * √3) : ℝ) : ℂ) • (zmodClock 3 - (zmodClock 3)ᴴ) =
      diagonal fun m ↦ Complex.log (stdAddChar m) := by
  rw [zmodClock, diagonal_conjTranspose, diagonal_sub, ← diagonal_smul]
  congr 1
  funext m
  have hv := m.valMinAbs_mem_Ioc
  have hψ : ∀ x : ZMod 3, stdAddChar x =
      Complex.exp (((2 * Real.pi * x.valMinAbs / 3 : ℝ) : ℂ) * Complex.I) := fun x ↦ by
    conv_lhs => rw [← ZMod.coe_valMinAbs x, stdAddChar_coe]
    push_cast
    ring_nf
  have hψ' : stdAddChar (-m) =
      Complex.exp (-((2 * Real.pi * m.valMinAbs / 3 : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs m, ← Int.cast_neg, stdAddChar_coe]
    push_cast
    ring_nf
  simp only [Pi.smul_apply, Pi.star_apply, RCLike.star_def, conj_stdAddChar,
    smul_eq_mul, log_stdAddChar]
  rw [hψ m, hψ', exp_mul_I_sub_exp_neg_mul_I, ← Complex.ofReal_sin]
  have hs : Real.sin (2 * Real.pi * m.valMinAbs / 3) = m.valMinAbs * √3 / 2 := by
    obtain h | h | h : m.valMinAbs = -1 ∨ m.valMinAbs = 0 ∨ m.valMinAbs = 1 := by
      simp only [Set.mem_Ioc] at hv
      push_cast at hv
      omega
    all_goals
      rw [h]
      push_cast
    · rw [show 2 * Real.pi * -1 / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg,
        Real.sin_pi_sub, Real.sin_pi_div_three]
      ring
    · simp
    · rw [show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
      ring
  have h3 : (√3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hs]
  push_cast
  field_simp

/-- **The controlled power of the inverse clock** `Σ_m P^{-m} ⊗ |m⟩⟨m|` is diagonal, with
entries `e^{-2πiam/N}`. -/
theorem ctrlPow_zmodClock_conjTranspose :
    ctrlPow (zmodClock N)ᴴ = diagonal fun p : ZMod N × ZMod N ↦ stdAddChar (-(p.1 * p.2)) := by
  ext p q
  rw [zmodClock, diagonal_conjTranspose, ctrlPow, of_apply, diagonal_pow]
  rcases eq_or_ne p q with rfl | h
  · simp only [diagonal_apply_eq, ite_true, Pi.pow_apply, Pi.star_apply, RCLike.star_def,
      conj_stdAddChar]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_neg, mul_comm]
  · rw [diagonal_apply_ne _ h]
    split_ifs with h2
    · exact diagonal_apply_ne _ fun h1 ↦ h (Prod.ext h1 h2)
    · rfl

/-- **The exponential of the product of the logarithms of the clock is the controlled power of
the inverse clock**: `e^{i (N/2π) log P ⊗ log P̃} = Σ_m P^{-m} ⊗ |m̃⟩⟨m̃|`. The interaction
`𝒰'_i = V_D 𝒰_i V_D† = Σ_m P^m ⊗ |m̃⟩⟨m̃|` is therefore `e^{-i (N/2π) log P ⊗ log P̃}`; the source
writes `e^{+i (3/2π) log P log P̃}` for `N = 3`. Source: arXiv:1607.08121, lines 894–909. -/
theorem exp_log_zmodClock_kronecker :
    NormedSpace.exp ((Complex.I * N / (2 * Real.pi) : ℂ) •
        ((diagonal fun m : ZMod N ↦ Complex.log (stdAddChar m)) ⊗ₖ
          (diagonal fun m : ZMod N ↦ Complex.log (stdAddChar m)))) =
      ctrlPow (zmodClock N)ᴴ := by
  rw [ctrlPow_zmodClock_conjTranspose, diagonal_kronecker_diagonal, ← diagonal_smul,
    Matrix.exp_diagonal]
  congr 1
  funext p
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul, log_stdAddChar,
    log_stdAddChar, ← ZMod.coe_valMinAbs p.1, ← ZMod.coe_valMinAbs p.2, ← Int.cast_mul,
    ← Int.cast_neg, stdAddChar_coe, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The `ℤ_3` interaction in terms of the clock**: `e^{i (2π/9) (P - P†) ⊗ (P̃ - P̃†)}`, the
form of `𝒰'_i` in the source, is the controlled power of the inverse clock
`Σ_m P^{-m} ⊗ |m̃⟩⟨m̃|`; the interaction `Σ_m P^m ⊗ |m̃⟩⟨m̃|` has the opposite sign in the exponent.
Source: arXiv:1607.08121, lines 905–909. -/
theorem exp_zmodClock_three_kronecker :
    NormedSpace.exp ((Complex.I * (2 * Real.pi / 9) : ℂ) •
        ((zmodClock 3 - (zmodClock 3)ᴴ) ⊗ₖ (zmodClock 3 - (zmodClock 3)ᴴ))) =
      ctrlPow (zmodClock 3)ᴴ := by
  have hc : ((2 * Real.pi / (3 * √3) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hL : zmodClock 3 - (zmodClock 3)ᴴ = ((2 * Real.pi / (3 * √3) : ℝ) : ℂ)⁻¹ •
      diagonal fun m : ZMod 3 ↦ Complex.log (stdAddChar m) := by
    rw [← zmodClock_three_log, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [← exp_log_zmodClock_kronecker, hL, smul_kronecker, kronecker_smul, smul_smul, smul_smul]
  congr 2
  have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (√3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp
  rw [h3]
  ring

end Digital

end LGT
