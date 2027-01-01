/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import LGTLean.Realization.SU2Unitarity
import LGTLean.TauCeti.RepresentationTheory.SU2.ClebschGordan.SpecialValues

/-!
# The blocks of the untruncated `SU(2)` link are Clebsch–Gordan coefficients

In the representation basis `|J M M'⟩`, with orthonormal bases of the spaces of spin `J`, the
link variable of the fundamental representation of `SU(2)` is

`U_{mm'} = Σ_{J,K} √(dim J / dim K) ⟨J M ½ m | K N⟩ ⟨J M' ½ m' | K N'⟩ |K N N'⟩⟨J M M'|`,

the sum running over `K = J ± ½` (arXiv:1503.02312v2, `USum`, lines 2235–2244;
arXiv:1409.3085v2, Proposition 3, lines 458–483). This file proves that the normalized coupling
`LGT.SU2Irreps.normCoupling` is this operator, entry by entry, once its blocks are written in the
bases `x^α / √α!`, which are orthonormal for the Fischer inner product
(`LGTLean/Realization/SU2Unitarity.lean`, `LGTLean/Realization/SU2FischerInvariance.lean`).

## Convention

In the Lean statements `J` and `K` are degrees, that is doubled spins: spin `j = J / 2` is
realized in degree `J`, of dimension `dim J = J + 1`. The basis vector `|j μ⟩` is
`x₀^{j - μ} x₁^{j + μ} / √((j - μ)! (j + μ)!)`, the normalized monomial of index `a = j + μ`
(`LGT.SU2Irreps.mono`, `x₀^{J - a} x₁^a`), and the spin-`½` label `m : Fin 2` is `μ = m - ½`:
`m = 0` is `-½` (the variable `x₀`) and `m = 1` is `+½` (the variable `x₁`). These are the
indices of the doubled-spin encoding of `TauCeti.SU2.clebschGordan` (`μ = i - d / 2`), whose
coefficients are those of Edmonds, in the Condon–Shortley phase convention. In this labelling
the identification holds with no sign and no phase, factor by factor:

* the right factor between `J` and `K` is `√(dim J) ⟨J M' ½ m' | K N'⟩`
  (`LGT.SU2Irreps.toOrthonormal_normCoupling_ψ`);
* the left factor is `⟨J M ½ m | K N⟩ / √(dim K)` (`LGT.SU2Irreps.toOrthonormal_normCoupling_φ`);
* their product carries `√(dim J / dim K)`, which is `USum`
  (`LGT.SU2Irreps.toOrthonormal_normCoupling_U_single`).

With the opposite labelling `|j μ⟩ ↔ x₀^{j + μ} x₁^{j - μ}` (and `m = 0` for `+½`) each factor
acquires the sign `(-1)^{j + ½ - k}` of the symmetry `μ ↦ -μ` of the coefficients, which cancels
in the product; `USum` holds in either labelling.

The proof compares closed forms. On the polynomial side, `Ψ_m = x_m + (ε∂)_m` sends `x^α` to
monomials with coefficients `1`, `α₁` and `-α₀` (`LGT.SU2Irreps.mat_psiMap_zero_apply`,
`LGT.SU2Irreps.mat_psiMap_one_apply`), and `Φ_m` is its Fischer adjoint. On the other side
Racah's formula has a single term for `j ⊗ ½` (`LGT.SU2Irreps.clebschGordan_one_zero`,
`LGT.SU2Irreps.clebschGordan_one_one`). The weights `1 / √((J + 1)(J + 2))` of
`LGT.SU2Irreps.weight` are exactly what turns `√(dim J)` on the left factor into `1 / √(dim K)`.

This file closes the last open item of `docs/paper-gaps/su2_monomial_coupling.tex`. Like the
rest of `LGT.SU2Irreps` it mentions no gauge theory, and moves to QICLean with it, once QICLean
can use the Clebsch–Gordan coefficients of Tau Ceti.

## Main definitions

* `LGT.SU2Irreps.monoNorm` — the Fischer norm `√((J - a)! a!)` of the monomial `x₀^{J-a} x₁^a`.
* `LGT.SU2Irreps.toOrthonormal` — a matrix between two degrees in the bases `x^α / √α!`.
* `LGT.SU2Irreps.blockBasis`, `LGT.SU2Irreps.linkBasis` — the orthonormal bases `|J/2, a, b⟩`
  of a block and of the link space: the monomial bases rescaled by the Fischer norms.

## Main results

* `LGT.SU2Irreps.monoNorm_div_mul_mat_psiMap` — the entries of `Ψ_m` in the orthonormal bases
  are `√(dim J)` times the Clebsch–Gordan coefficients.
* `LGT.SU2Irreps.blockInner_eq_trace_toOrthonormal` — the inner product of a block is the
  Hilbert–Schmidt inner product of its orthonormal form.
* `LGT.SU2Irreps.linkInnerHom_eq_basisInner` — the inner product of the link space is
  `ManyBody.basisInner` of `LGT.SU2Irreps.linkBasis`.
* `LGT.SU2Irreps.toOrthonormal_normCoupling_ψ`, `LGT.SU2Irreps.toOrthonormal_normCoupling_φ` —
  the two factors of every block.
* `LGT.SU2Irreps.toOrthonormal_normCoupling_U_single` — the link variable is `USum`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §3.5.
-/

open MvPolynomial TauCeti.SU2
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The Clebsch–Gordan coefficients of `j ⊗ ½` -/

/-- The spins `j` and `k` couple to `½` exactly when `k = j ± ½`. -/
theorem isTriad_one_iff {J K : ℕ} : IsTriad J 1 K ↔ K = J + 1 ∨ J = K + 1 := by
  rw [isTriad_iff, Nat.even_iff]
  omega

private theorem sqrt_mul_one_div {P N : ℝ} (hN : 0 ≤ N) : √P * (1 / N) = √(P / N ^ 2) := by
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hN, mul_one_div]

/-- **Coupling with spin one half** to `j = j₁ + ½` at `m₂ = -½` [Edmonds, §3.5]:
`(j₁ m₁ ½ -½ | j₁ + ½, m) = √((j₁ - m₁ + 1) / (2j₁ + 1))`, with `j₁ - m₁ + 1 = d + 1 - i`. -/
theorem clebschGordan_spinHalf_neg {d i : ℕ} (h : i ≤ d) :
    clebschGordan d 1 (d + 1) i 0 i = √(((d + 1 - i : ℕ) : ℝ) / (d + 1)) := by
  have := clebschGordan_stretched h (Nat.zero_le 1) (d₂ := 1) (i₂ := 0)
  rw [add_zero] at this
  rw [this]
  congr 1
  rw [show d + 1 - i = d - i + 1 by omega]
  simp only [Nat.factorial_succ, Nat.sub_zero, Nat.factorial_zero]
  push_cast
  field_simp

/-- **Coupling with spin one half** to `j = j₁ - ½` at `m₂ = -½` [Edmonds, §3.5]:
`(j₁ m₁ ½ -½ | j₁ - ½, m) = √((j₁ + m₁) / (2j₁ + 1))`, with `j₁ + m₁ = i + 1` and
`2j₁ + 1 = d + 2`. -/
theorem clebschGordan_spinHalf_pred_neg {d i : ℕ} (h : i ≤ d) :
    clebschGordan (d + 1) 1 d (i + 1) 0 i = √(((i + 1 : ℕ) : ℝ) / (d + 2)) := by
  rw [clebschGordan_eq_sqrt_mul_clebschGordanTerm (isTriad_one_iff.2 (Or.inr rfl)) (by omega)
      (by omega) h (by omega) (z₀ := 0) (by omega)
      fun z _ hz ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordanPrefactor_eq (a := 1) (b := d) (c := 0) (s := d + 1) (by omega) (by omega)
      (by omega) (by omega),
    clebschGordanTerm_eq (a := 1) (b := d - i) (c := 0) (e := i) (f := 0) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), pow_zero,
    sqrt_mul_one_div (by positivity)]
  congr 1
  rw [Nat.add_sub_add_right]
  simp only [Nat.factorial_succ, Nat.sub_zero, Nat.factorial_zero]
  push_cast
  field_simp
  ring

/-- **Coupling with spin one half** to `j = j₁ - ½` at `m₂ = ½` [Edmonds, §3.5]:
`(j₁ m₁ ½ ½ | j₁ - ½, m) = -√((j₁ - m₁) / (2j₁ + 1))`, with `j₁ - m₁ = d + 1 - i`; the sign is
that of the Condon–Shortley convention. -/
theorem clebschGordan_spinHalf_pred {d i : ℕ} (h : i ≤ d) :
    clebschGordan (d + 1) 1 d i 1 i = -√(((d + 1 - i : ℕ) : ℝ) / (d + 2)) := by
  rw [clebschGordan_eq_sqrt_mul_clebschGordanTerm (isTriad_one_iff.2 (Or.inr rfl)) (by omega)
      (by omega) (by omega) (by omega) (z₀ := 1) (by omega)
      fun z _ hz ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordanPrefactor_eq (a := 1) (b := d) (c := 0) (s := d + 1) (by omega) (by omega)
      (by omega) (by omega),
    clebschGordanTerm_eq (a := 0) (b := d - i) (c := 0) (e := i) (f := 0) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), pow_one, neg_div, mul_neg,
    sqrt_mul_one_div (by positivity)]
  congr 2
  rw [show d + 1 - i = d - i + 1 by omega]
  simp only [Nat.factorial_succ, Nat.sub_self, Nat.factorial_zero]
  push_cast
  field_simp
  ring

/-- The Clebsch–Gordan coefficients `(j a; ½ -½ | k b)` of `j ⊗ ½`, in doubled spins
`J = 2j`, `K = 2k` and indices `a = j + m₁`, `b = k + m`: nonzero only for `k = j ± ½`. -/
theorem clebschGordan_one_zero {J K a b : ℕ} (ha : a ≤ J) :
    clebschGordan J 1 K a 0 b =
      (if K = J + 1 ∧ b = a then √(((J + 1 - a : ℕ) : ℝ) / (J + 1)) else 0) +
        (if J = K + 1 ∧ a = b + 1 then √((a : ℝ) / (J + 1)) else 0) := by
  split_ifs with h₁ h₂ h₂
  · omega
  · obtain ⟨rfl, rfl⟩ := h₁
    rw [clebschGordan_spinHalf_neg ha, add_zero]
  · obtain ⟨rfl, rfl⟩ := h₂
    rw [clebschGordan_spinHalf_pred_neg (by omega), zero_add]
    push_cast
    ring_nf
  · rw [add_zero]
    refine clebschGordan_eq_zero_of_notMem_support fun h ↦ ?_
    rw [isTriad_one_iff] at h
    omega

/-- The Clebsch–Gordan coefficients `(j a; ½ ½ | k b)` of `j ⊗ ½`, in doubled spins
`J = 2j`, `K = 2k` and indices `a = j + m₁`, `b = k + m`: nonzero only for `k = j ± ½`. -/
theorem clebschGordan_one_one {J K a b : ℕ} (ha : a ≤ J) :
    clebschGordan J 1 K a 1 b =
      (if K = J + 1 ∧ b = a + 1 then √(((a + 1 : ℕ) : ℝ) / (J + 1)) else 0) -
        (if J = K + 1 ∧ b = a then √(((J - a : ℕ) : ℝ) / (J + 1)) else 0) := by
  split_ifs with h₁ h₂ h₂
  · omega
  · obtain ⟨rfl, rfl⟩ := h₁
    rw [clebschGordan_spinHalf ha, sub_zero]
    push_cast
    rfl
  · obtain ⟨rfl, hb⟩ := h₂
    subst hb
    rcases Nat.lt_or_ge b (K + 1) with h | h
    · rw [clebschGordan_spinHalf_pred (by omega), zero_sub]
      push_cast
      ring_nf
    · rw [clebschGordan_eq_zero_of_lt h, show K + 1 - b = 0 by omega]
      simp
  · rw [sub_zero]
    refine clebschGordan_eq_zero_of_notMem_support fun h ↦ ?_
    rw [isTriad_one_iff] at h
    omega

/-! ### The maps `Ψ_m` on monomials -/

theorem expo_eq_iff {K : ℕ} (b : Fin (K + 1)) (s : Fin 2 →₀ ℕ) :
    s = expo K b ↔ s 0 = K - b ∧ s 1 = b := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two, expo_apply_zero, expo_apply_one]

private theorem expo_eq_iff_rev {K : ℕ} (b : Fin (K + 1)) (s : Fin 2 →₀ ℕ) :
    s 0 = K - b ∧ s 1 = b ↔ expo K b = s := (expo_eq_iff b s).symm.trans eq_comm

/-- The matrix of `Ψ₀ = x₀ + ∂₁` in the monomial bases: `x₀^{J-a} x₁^a` goes to
`x₀^{J+1-a} x₁^a + a x₀^{J-a} x₁^{a-1}`. -/
theorem mat_psiMap_zero_apply (J K : ℕ) (a : Fin (J + 1)) (b : Fin (K + 1)) :
    mat K J (psiMap 0) b a =
      (((if K = J + 1 ∧ (b : ℕ) = a then 1 else 0) +
        (if J = K + 1 ∧ (a : ℕ) = b + 1 then (a : ℝ) else 0) : ℝ) : ℂ) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [mat_apply, psiMap_apply, Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one,
    zero_smul, one_smul, zero_add, mono, X, monomial_mul_monomial, one_mul, pderiv_monomial,
    Fin.isValue, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_monomial,
    expo_apply_one]
  push_cast
  split_ifs with h₁ h₂ h₃ h₄ h₄ h₃ h₄ h₄ <;>
    simp only [← expo_eq_iff_rev, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_apply, expo_apply_zero, expo_apply_one, ite_true, Fin.isValue,
      zero_ne_one, one_ne_zero, ite_false] at * <;>
    first
    | (exfalso; omega)
    | (norm_num; done)
    | (norm_num; exact Fin.ext (by simp only [Fin.val_zero]; omega))

/-- The matrix of `Ψ₁ = x₁ - ∂₀` in the monomial bases: `x₀^{J-a} x₁^a` goes to
`x₀^{J-a} x₁^{a+1} - (J - a) x₀^{J-a-1} x₁^a`. -/
theorem mat_psiMap_one_apply (J K : ℕ) (a : Fin (J + 1)) (b : Fin (K + 1)) :
    mat K J (psiMap 1) b a =
      (((if K = J + 1 ∧ (b : ℕ) = a + 1 then 1 else 0) -
        (if J = K + 1 ∧ (b : ℕ) = a then ((J - a : ℕ) : ℝ) else 0) : ℝ) : ℂ) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [mat_apply, psiMap_apply, Fin.sum_univ_two, eps_apply_one_zero, eps_apply_one_one,
    zero_smul, neg_smul, one_smul, add_zero, mono, X, monomial_mul_monomial, one_mul,
    pderiv_monomial, Fin.isValue, ← sub_eq_add_neg]
  simp only [Fin.isValue, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_monomial, expo_apply_zero]
  push_cast
  split_ifs with h₁ h₂ h₃ h₄ h₄ h₃ h₄ h₄ <;>
    simp only [← expo_eq_iff_rev, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_apply, expo_apply_zero, expo_apply_one, ite_true, Fin.isValue,
      zero_ne_one, one_ne_zero, ite_false] at * <;>
    first
    | (exfalso; omega)
    | (norm_num; done)
    | (norm_num; omega)

/-! ### The orthonormal bases `x^α / √α!` -/

/-- The norm `√((J - a)! a!)` of the monomial `x₀^{J-a} x₁^a` for the Fischer inner product
`⟨x^α, x^β⟩ = α! δ_{αβ}`. -/
def monoNorm (J : ℕ) (a : Fin (J + 1)) : ℝ :=
  √(((J - a).factorial * (a : ℕ).factorial : ℕ) : ℝ)

theorem monoNorm_pos (J : ℕ) (a : Fin (J + 1)) : 0 < monoNorm J a :=
  Real.sqrt_pos.2 (by positivity)

/-- The Fischer norms, as complex numbers, do not vanish. -/
theorem monoNorm_ne_zero (J : ℕ) (a : Fin (J + 1)) : ((monoNorm J a : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (monoNorm_pos J a).ne'

private theorem sqrt_div_sqrt_of_eq_mul {p q r : ℕ} (h : p = r * q) (hq : q ≠ 0) :
    √(p : ℝ) / √(q : ℝ) = √(r : ℝ) := by
  subst h
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_div_assoc,
    div_self (Real.sqrt_ne_zero'.2 (by positivity)), mul_one]

private theorem sqrt_div_sqrt_mul_of_eq_mul {p q r : ℕ} (h : q = r * p) (hp : p ≠ 0) :
    √(p : ℝ) / √(q : ℝ) * r = √(r : ℝ) := by
  subst h
  have hp' : √(p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr' : √(r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem sqrt_mul_sqrt_div {n : ℝ} (hn : 0 < n) (r : ℝ) : √n * √(r / n) = √r := by
  rw [← Real.sqrt_mul hn.le, mul_div_cancel₀ _ hn.ne']

/-- **The entries of `Ψ_m` are Clebsch–Gordan coefficients.** In the orthonormal bases
`x^α / √α!`, the matrix element `⟨K b | Ψ_m | J a⟩` is `√(J + 1) (J a; ½ m | K b)`, the
coefficient of `j ⊗ ½ → k` times `√(dim j)`, in the labelling of the module docstring. -/
theorem monoNorm_div_mul_mat_psiMap (m : Fin 2) (J K : ℕ) (a : Fin (J + 1)) (b : Fin (K + 1)) :
    ((monoNorm K b / monoNorm J a : ℝ) : ℂ) * mat K J (psiMap m) b a =
      ((√((J : ℝ) + 1) * clebschGordan J 1 K a m b : ℝ) : ℂ) := by
  have ha := a.isLt
  have hb := b.isLt
  have hJ : (0 : ℝ) < J + 1 := by positivity
  obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  · rw [mat_psiMap_zero_apply, ← Complex.ofReal_mul]
    congr 1
    rw [Fin.val_zero, clebschGordan_one_zero (by omega)]
    split_ifs with h₁ h₂ h₂
    · omega
    · obtain ⟨rfl, hba⟩ := h₁
      rw [add_zero, mul_one, add_zero, sqrt_mul_sqrt_div hJ, monoNorm, monoNorm, hba]
      refine sqrt_div_sqrt_of_eq_mul ?_ (by positivity)
      rw [show J + 1 - a = J - a + 1 by omega, Nat.factorial_succ]
      ring
    · obtain ⟨rfl, hab⟩ := h₂
      rw [zero_add, zero_add, sqrt_mul_sqrt_div hJ, monoNorm, monoNorm]
      refine sqrt_div_sqrt_mul_of_eq_mul ?_ (by positivity)
      rw [show K + 1 - a = K - b by omega, hab, Nat.factorial_succ]
      ring
    · simp
  · rw [mat_psiMap_one_apply, ← Complex.ofReal_mul]
    congr 1
    rw [Fin.val_one, clebschGordan_one_one (by omega)]
    split_ifs with h₁ h₂ h₂
    · omega
    · obtain ⟨rfl, hba⟩ := h₁
      rw [sub_zero, mul_one, sub_zero, sqrt_mul_sqrt_div hJ, monoNorm, monoNorm, hba]
      refine sqrt_div_sqrt_of_eq_mul ?_ (by positivity)
      rw [show J + 1 - (a + 1) = J - a by omega, Nat.factorial_succ]
      ring
    · obtain ⟨rfl, hba⟩ := h₂
      rw [zero_sub, zero_sub, mul_neg, mul_neg, sqrt_mul_sqrt_div hJ, monoNorm, monoNorm]
      congr 1
      refine sqrt_div_sqrt_mul_of_eq_mul ?_ (by positivity)
      rw [show K + 1 - a = K - b + 1 by omega, hba, Nat.factorial_succ]
      ring
    · simp

/-- The Fischer weight of a monomial is the square of its norm. -/
theorem fischerWeight_expo (J : ℕ) (a : Fin (J + 1)) :
    fischerWeight (expo J a) = ((monoNorm J a ^ 2 : ℝ) : ℂ) := by
  rw [fischerWeight, expo_apply_zero, expo_apply_one, monoNorm, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- In the orthonormal bases the matrix of `Φ_m` is the transpose of that of `Ψ_m`, as `Φ_m`
is the Fischer adjoint of `Ψ_m` (`LGT.SU2Irreps.isFischerAdjoint_phiMap`) and both are real. -/
theorem monoNorm_div_mul_mat_phiMap (m : Fin 2) (J K : ℕ) (a : Fin (J + 1)) (b : Fin (K + 1)) :
    ((monoNorm J a / monoNorm K b : ℝ) : ℂ) * mat J K (phiMap m) a b =
      ((monoNorm K b / monoNorm J a : ℝ) : ℂ) * mat K J (psiMap m) b a := by
  have h := congrFun (congrFun (isFischerAdjoint_phiMap m K J) a) b
  simp only [gram, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    fischerWeight_expo] at h
  have hJ : ((monoNorm J a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos J a).ne'
  have hK : ((monoNorm K b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K b).ne'
  push_cast at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hK hJ]
  linear_combination h

/-- A matrix `Y` with rows indexed by the monomials of degree `r` and columns by those of degree
`c`, in the orthonormal bases: `S_r⁻¹ Y S_c` with `S_r = diag(√((r - i)! i!))`. A block `Ψ_J` of
the link space, on which the translations act by `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` and `Ψ_J ↦ Ψ_J D_J(g)ᵀ`,
has the coefficients `⟨J M M' | Ψ⟩` in `toOrthonormal J J Ψ_J`
(`LGT.SU2Irreps.blockInner_eq_trace_toOrthonormal`), and so do the factors `φ` and `ψ` of the
link variable, which multiply blocks on the left and on the right
(`LGT.SU2Irreps.toOrthonormal_mul`). -/
def toOrthonormal (r c : ℕ) (Y : Matrix (Fin (r + 1)) (Fin (c + 1)) ℂ) :
    Matrix (Fin (r + 1)) (Fin (c + 1)) ℂ :=
  Matrix.of fun i j ↦ ((monoNorm c j / monoNorm r i : ℝ) : ℂ) * Y i j

theorem toOrthonormal_apply (r c : ℕ) (Y : Matrix (Fin (r + 1)) (Fin (c + 1)) ℂ)
    (i : Fin (r + 1)) (j : Fin (c + 1)) :
    toOrthonormal r c Y i j = ((monoNorm c j / monoNorm r i : ℝ) : ℂ) * Y i j :=
  rfl

theorem toOrthonormal_zero (r c : ℕ) : toOrthonormal r c 0 = 0 := by
  ext i j
  simp [toOrthonormal_apply]

/-- The orthonormal form is multiplicative. -/
theorem toOrthonormal_mul {r t c : ℕ} (A : Matrix (Fin (r + 1)) (Fin (t + 1)) ℂ)
    (B : Matrix (Fin (t + 1)) (Fin (c + 1)) ℂ) :
    toOrthonormal r c (A * B) = toOrthonormal r t A * toOrthonormal t c B := by
  ext i j
  simp only [toOrthonormal_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((monoNorm t k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos t k).ne'
  have hi : ((monoNorm r i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos r i).ne'
  push_cast
  field_simp

/-- **The orthonormal form is the coefficient matrix**: the inner product of two blocks
(`LGT.SU2Irreps.blockInner`) is the Hilbert–Schmidt inner product `tr(Ỹ† X̃)` of their
orthonormal forms. -/
theorem blockInner_eq_trace_toOrthonormal (J : ℕ) (Y X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockInner J Y X = ((toOrthonormal J J Y)ᴴ * toOrthonormal J J X).trace := by
  simp only [blockInner, gram, gramInv, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, toOrthonormal_apply, fischerWeight_expo]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : ((monoNorm J a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos J a).ne'
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp

/-! ### The orthonormal basis of the link space -/

/-- `LGT.SU2Irreps.toOrthonormal r c` as a linear equivalence: the change from the monomial
bases to the orthonormal bases `x^α / √α!`. -/
def toOrthonormalEquiv (r c : ℕ) :
    Matrix (Fin (r + 1)) (Fin (c + 1)) ℂ ≃ₗ[ℂ] Matrix (Fin (r + 1)) (Fin (c + 1)) ℂ where
  toFun := toOrthonormal r c
  invFun Y := Matrix.of fun i j ↦ ((monoNorm r i / monoNorm c j : ℝ) : ℂ) * Y i j
  map_add' A B := by
    ext i j
    simp [toOrthonormal_apply, mul_add]
  map_smul' z A := by
    ext i j
    simp only [toOrthonormal_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv A := by
    ext i j
    have hi : ((monoNorm r i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos r i).ne'
    have hj : ((monoNorm c j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos c j).ne'
    simp only [Matrix.of_apply, toOrthonormal_apply]
    push_cast
    field_simp
  right_inv A := by
    ext i j
    have hi : ((monoNorm r i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos r i).ne'
    have hj : ((monoNorm c j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos c j).ne'
    simp only [Matrix.of_apply, toOrthonormal_apply]
    push_cast
    field_simp

/-- **The orthonormal basis of a block** `V_J ⊗ V_J^*`: the states `|J/2, a, b⟩`, whose
orthonormal form (`LGT.SU2Irreps.toOrthonormal`) is the matrix unit `E_{ab}`; in the monomial
bases they are the rescaled matrix units `(√α! / √β!) E_{ab}` (`LGT.SU2Irreps.blockBasis_apply`).
-/
def blockBasis (J : ℕ) :
    Module.Basis (Fin (J + 1) × Fin (J + 1)) ℂ (Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :=
  (Matrix.stdBasis ℂ _ _).map (toOrthonormalEquiv J J).symm

/-- The vectors of `LGT.SU2Irreps.blockBasis` are rescaled matrix units. -/
theorem blockBasis_apply (J : ℕ) (a b : Fin (J + 1)) :
    blockBasis J (a, b) = Matrix.single a b ((monoNorm J a / monoNorm J b : ℝ) : ℂ) := by
  rw [blockBasis, Module.Basis.map_apply, Matrix.stdBasis_eq_single]
  ext i j
  change ((monoNorm J i / monoNorm J j : ℝ) : ℂ) * Matrix.single a b 1 i j = _
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- The vectors of `LGT.SU2Irreps.blockBasis` are the matrix units rescaled by quotients of the
complex Fischer norms. -/
theorem blockBasis_eq_single (J : ℕ) (m n : Fin (J + 1)) :
    blockBasis J (m, n) =
      Matrix.single m n (((monoNorm J m : ℝ) : ℂ) / ((monoNorm J n : ℝ) : ℂ)) := by
  rw [blockBasis_apply, Complex.ofReal_div]

/-- The coefficients of a block in `LGT.SU2Irreps.blockBasis` are the entries of its orthonormal
form. -/
theorem blockBasis_repr_apply (J : ℕ) (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ)
    (k : Fin (J + 1) × Fin (J + 1)) :
    (blockBasis J).repr Y k = toOrthonormal J J Y k.1 k.2 := by
  rw [blockBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  change (Matrix.stdBasis ℂ _ _).repr (toOrthonormal J J Y) k = _
  have h := congrArg (fun M : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ ↦ M k.1 k.2)
    ((Matrix.stdBasis ℂ (Fin (J + 1)) (Fin (J + 1))).sum_repr (toOrthonormal J J Y))
  have hb : ∀ x : Fin (J + 1) × Fin (J + 1),
      Matrix.stdBasis ℂ (Fin (J + 1)) (Fin (J + 1)) x = Matrix.single x.1 x.2 1 :=
    fun x ↦ Matrix.stdBasis_eq_single ℂ x.1 x.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, hb, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero] at h
  rw [← h, Finset.sum_eq_single k (fun k' _ hk' ↦ ite_eq_right_iff.2 fun h ↦
    (hk' (Prod.ext h.1 h.2)).elim) (by simp), ite_eq_left ⟨rfl, rfl⟩]

/-- **The inner product of a block is that of its orthonormal basis**:
`LGT.SU2Irreps.blockInner J` is `ManyBody.basisInner (blockBasis J)`. -/
theorem basisInner_blockBasis (J : ℕ) (Y X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    ManyBody.basisInner (blockBasis J) Y X = blockInner J Y X := by
  rw [ManyBody.basisInner_eq_sum _ (Finset.subset_univ _), blockInner_eq_trace_toOrthonormal,
    Matrix.trace, Fintype.sum_prod_type]
  simp only [blockBasis_repr_apply, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- **The orthonormal basis of the link space** `⊕_J V_J ⊗ V_J^*`: the states `|J/2, a, b⟩` of
`LGT.SU2Irreps.blockBasis` in every block, the representation basis `|j m n⟩` of
arXiv:1409.3085v2, lines 92–98, indexed as the Peter–Weyl basis. -/
def linkBasis : Module.Basis (Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ℂ
    (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  DFinsupp.basis blockBasis

theorem linkBasis_apply (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis k = DFinsupp.single k.1
      (Matrix.single k.2.1 k.2.2 ((monoNorm k.1 k.2.1 / monoNorm k.1 k.2.2 : ℝ) : ℂ)) := by
  rw [linkBasis, ManyBody.dfinsuppBasis_apply, blockBasis_apply]

/-- **The inner product of the link space is the one in which the representation basis is
orthonormal**: `LGT.SU2Irreps.linkInnerHom`, the Fischer–Hilbert–Schmidt inner product
`Σ_J tr(Ψ_J† G_J⁻¹ Φ_J G_J)` written in the monomial bases, is `ManyBody.basisInner` of the
rescaled monomial basis `LGT.SU2Irreps.linkBasis`. -/
theorem linkInnerHom_eq_basisInner (Ψ Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkInnerHom Ψ Φ = ManyBody.basisInner linkBasis Ψ Φ := by
  classical
  rw [linkBasis, ManyBody.basisInner_dfinsuppBasis, linkInnerHom, DFinsupp.sumAddHom_apply]
  simp only [basisInner_blockBasis]
  change ∑ J ∈ Φ.support, blockInner J (Ψ J) (Φ J) = ∑ J ∈ Ψ.support, blockInner J (Ψ J) (Φ J)
  have h1 : ∑ J ∈ Φ.support, blockInner J (Ψ J) (Φ J) =
      ∑ J ∈ Ψ.support ∪ Φ.support, blockInner J (Ψ J) (Φ J) :=
    Finset.sum_subset Finset.subset_union_right fun J _ hJ ↦ by
      rw [DFinsupp.notMem_support_iff.1 hJ]
      simp [blockInner]
  have h2 : ∑ J ∈ Ψ.support, blockInner J (Ψ J) (Φ J) =
      ∑ J ∈ Ψ.support ∪ Φ.support, blockInner J (Ψ J) (Φ J) :=
    Finset.sum_subset Finset.subset_union_left fun J _ hJ ↦ by
      rw [DFinsupp.notMem_support_iff.1 hJ]
      simp [blockInner]
  rw [h1, h2]

/-! ### The blocks of the normalized link -/

/-- The weight of a coupled pair of blocks turns `√(dim J)` into `1 / √(dim K)`:
`w_{JK} √(J + 1) = 1 / √(K + 1)` for `K = J ± 1`. -/
theorem weight_mul_sqrt {J K : ℕ} (h : K = J + 1 ∨ J = K + 1) :
    weight J K * ((√((J : ℝ) + 1) : ℝ) : ℂ) = (((√((K : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
  have key : ∀ n : ℕ, (√(((n : ℝ) + 1) * ((n : ℝ) + 2)))⁻¹ =
      (√((n : ℝ) + 1))⁻¹ * (√((n : ℝ) + 2))⁻¹ := fun n ↦ by
    rw [Real.sqrt_mul (by positivity), mul_inv]
  have hs : ∀ x : ℝ, 0 < x → (√x)⁻¹ * √x = 1 := fun x hx ↦
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 hx)
  rcases h with rfl | rfl
  · simp only [weight, ↓reduceIte, pairWeight, Complex.invSqrt]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, key, mul_comm (√((J : ℝ) + 1))⁻¹,
      mul_assoc, hs _ (by positivity), mul_one]
    push_cast
    ring_nf
  · simp only [weight, show K ≠ K + 1 + 1 by omega, ↓reduceIte, pairWeight, Complex.invSqrt]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, key]
    congr 1
    push_cast
    rw [show (K : ℝ) + 1 + 1 = K + 2 by ring, mul_assoc, hs _ (by positivity), mul_one]

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **The right factors of the link are Clebsch–Gordan coefficients**: in the orthonormal bases,
`ψ^{m'}_{JK}[M', N'] = √(dim J) ⟨J M' ½ m' | K N'⟩` (arXiv:1503.02312v2, lines 2235–2238). -/
theorem toOrthonormal_normCoupling_ψ (m : Fin 2) (J K : ℕ) (a : Fin (J + 1)) (b : Fin (K + 1)) :
    toOrthonormal J K ((normCoupling D hD).ψ m J K) a b =
      ((√((J : ℝ) + 1) * clebschGordan J 1 K a m b : ℝ) : ℂ) := by
  rw [toOrthonormal_apply, normCoupling_ψ, Matrix.transpose_apply, monoNorm_div_mul_mat_psiMap]

/-- **The left factors of the link are Clebsch–Gordan coefficients**: in the orthonormal bases,
`φ^m_{JK}[N, M] = ⟨J M ½ m | K N⟩ / √(dim K)` (arXiv:1503.02312v2, lines 2235–2238). -/
theorem toOrthonormal_normCoupling_φ (m : Fin 2) (J K : ℕ) (b : Fin (K + 1)) (a : Fin (J + 1)) :
    toOrthonormal K J ((normCoupling D hD).φ m J K) b a =
      ((clebschGordan J 1 K a m b / √((K : ℝ) + 1) : ℝ) : ℂ) := by
  rw [toOrthonormal_apply, normCoupling_φ, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, mul_left_comm, monoNorm_div_mul_mat_phiMap, monoNorm_div_mul_mat_psiMap]
  by_cases h : IsTriad J 1 K
  · rw [Complex.ofReal_mul, ← mul_assoc, weight_mul_sqrt (isTriad_one_iff.1 h), div_eq_inv_mul,
      Complex.ofReal_mul]
  · simp [clebschGordan_eq_zero_of_not_isTriad h]

/-- **The normalized link variable is `USum`**: in the orthonormal bases, `U_{mm'}` sends the
block `|J M M'⟩` to `Σ_{N N'} √(dim J / dim K) ⟨J M ½ m | K N⟩ ⟨J M' ½ m' | K N'⟩ |K N N'⟩`,
for every pair of spins `J`, `K` (the coefficients vanish unless `K = J ± ½`).
Source: arXiv:1503.02312v2, `USum`, lines 2235–2244; arXiv:1409.3085v2, Proposition 3,
lines 458–483. -/
theorem toOrthonormal_normCoupling_U_single (m m' : Fin 2) (J K : ℕ)
    (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) (N N' : Fin (K + 1)) :
    toOrthonormal K K ((normCoupling D hD).U m m' (DFinsupp.single J X) K) N N' =
      ∑ M : Fin (J + 1), ∑ M' : Fin (J + 1),
        ((√(((J : ℝ) + 1) / ((K : ℝ) + 1)) * clebschGordan J 1 K M m N *
        clebschGordan J 1 K M' m' N' : ℝ) : ℂ) * toOrthonormal J J X M M' := by
  rw [RepBasis.Coupling.U, RepBasis.blockOp_single_apply]
  split_ifs with hK
  · rw [toOrthonormal_mul _ ((normCoupling D hD).ψ m' J K), toOrthonormal_mul]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun M' _ ↦ ?_
    rw [toOrthonormal_normCoupling_φ, toOrthonormal_normCoupling_ψ,
      Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)]
    push_cast
    ring
  · have h : ¬IsTriad J 1 K := fun h ↦ hK (by
      rw [normCoupling_nbr, Finset.mem_insert, Finset.mem_singleton]
      rw [isTriad_one_iff] at h
      omega)
    simp [toOrthonormal_zero, clebschGordan_eq_zero_of_not_isTriad h]

end SU2Irreps

end LGT
