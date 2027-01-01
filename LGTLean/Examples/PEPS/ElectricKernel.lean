/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import Mathlib.Analysis.Complex.Trigonometric
import LGTLean.Net.FermionModes

/-!
# The matrix of the electric estimator

Emonts, Bañuls, Cirac and Zohar compute the expectation value of the electric operator `P` on a link
from the operator `𝒰ω = e^{iΦ r†r} ω` of the two virtual fermions `r` and `l` of the link, `ω` being
the projection onto the paired state `(1 + l†r†)|Ω⟩`. They write it with the Majorana operators
`c₁ = c + c†`, `c₂ = i(c - c†)` and read off a matrix `M(Φ)` that replaces the covariance matrix of
the link.

**Local fix (signs of the matrix `M(Φ)`):** with `t = tan(Φ/2)` the source prints
`M_{r₁r₂} = M_{l₁l₂} = it`; the entries are `-it`. In the operator formula before it the terms
`r₁r₂` and `l₁l₂` have the coefficient `-i m/p` instead of `i m/p`, the second term is `-i r₁l₂`
instead of `-i r₁l₁`, and the first factor of `ω` is `1 + l†r†` instead of `1 + l†l`. See
`docs/paper-gaps/ebcz20_electric_kernel.tex`.

Source: arXiv:2008.00882 (`main.tex`), lines 754–758 (the Majorana operators), lines 814–845 (the
operator and the matrix).

## Main definitions

* `LGT.ElectricKernel.kernel` — the operator `e^{iΦ r†r} (1 + l†r†) r r† l l† (1 + r l)`.
* `LGT.ElectricKernel.gaussian` — the operator with the Grassmann representation
  `C exp((i/2) Σ θ_i M_{ij} θ_j)`.
* `LGT.ElectricKernel.linkMatrix`, `LGT.ElectricKernel.printedMatrix` — `M(Φ)`, corrected and as
  printed.

## Main results

* `LGT.ElectricKernel.kernel_eq` — `𝒰ω = r l + r r† l l† + e^{iΦ} l†l r†r + e^{iΦ} l†r†`.
* `LGT.ElectricKernel.four_smul_kernel` — `𝒰ω` in the Majorana operators.
* `LGT.ElectricKernel.kernel_eq_gaussian` — **`𝒰ω` is the Gaussian operator of the corrected
  matrix.**
* `LGT.ElectricKernel.kernel_ne_gaussian_printedMatrix` — it is not that of the printed matrix.
-/

noncomputable section

namespace LGT

namespace ElectricKernel

open Complex

/-- Two fermionic modes `r` and `l` in an algebra over `ℂ`: the canonical anticommutation relations.
-/
structure IsTwoModes {A : Type*} [Ring A] [Algebra ℂ A] (r r' l l' : A) : Prop where
  r_r' : r * r' = 1 - r' * r
  l_l' : l * l' = 1 - l' * l
  r_r : r * r = 0
  l_l : l * l = 0
  r'_r' : r' * r' = 0
  l'_l' : l' * l' = 0
  l_r : l * r = -(r * l)
  l'_r' : l' * r' = -(r' * l')
  l_r' : l * r' = -(r' * l)
  l'_r : l' * r = -(r * l')

namespace IsTwoModes

variable {A : Type*} [Ring A] [Algebra ℂ A] {r r' l l' : A} (h : IsTwoModes r r' l l') (x : A)
include h

theorem r_r'_mul : r * (r' * x) = x - r' * (r * x) := by
  rw [← mul_assoc, h.r_r', sub_mul, one_mul, mul_assoc]

theorem l_l'_mul : l * (l' * x) = x - l' * (l * x) := by
  rw [← mul_assoc, h.l_l', sub_mul, one_mul, mul_assoc]

theorem r_r_mul : r * (r * x) = 0 := by rw [← mul_assoc, h.r_r, zero_mul]

theorem l_l_mul : l * (l * x) = 0 := by rw [← mul_assoc, h.l_l, zero_mul]

theorem r'_r'_mul : r' * (r' * x) = 0 := by rw [← mul_assoc, h.r'_r', zero_mul]

theorem l'_l'_mul : l' * (l' * x) = 0 := by rw [← mul_assoc, h.l'_l', zero_mul]

theorem l_r_mul : l * (r * x) = -(r * (l * x)) := by rw [← mul_assoc, h.l_r, neg_mul, mul_assoc]

theorem l'_r'_mul : l' * (r' * x) = -(r' * (l' * x)) := by
  rw [← mul_assoc, h.l'_r', neg_mul, mul_assoc]

theorem l_r'_mul : l * (r' * x) = -(r' * (l * x)) := by
  rw [← mul_assoc, h.l_r', neg_mul, mul_assoc]

theorem l'_r_mul : l' * (r * x) = -(r * (l' * x)) := by
  rw [← mul_assoc, h.l'_r, neg_mul, mul_assoc]

end IsTwoModes

/-- Writes products of two fermionic modes in the order `r†, r, l†, l`. -/
local macro "normal_order" h:ident : tactic =>
  `(tactic| simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, ($h).r_r', ($h).l_l', ($h).r_r, ($h).l_l, ($h).r'_r', ($h).l'_l',
    ($h).l_r, ($h).l'_r', ($h).l_r', ($h).l'_r, ($h).r_r'_mul, ($h).l_l'_mul, ($h).r_r_mul,
    ($h).l_l_mul, ($h).r'_r'_mul, ($h).l'_l'_mul, ($h).l_r_mul, ($h).l'_r'_mul, ($h).l_r'_mul,
    ($h).l'_r_mul, mul_neg, neg_mul, neg_neg, mul_zero, zero_mul, smul_add, smul_sub, smul_neg,
    smul_zero, sub_smul, add_smul, one_smul, smul_smul])

variable {A : Type*} [Ring A] [Algebra ℂ A] {r r' l l' : A}

/-- The operator `𝒰ω = e^{iΦ r†r} (1 + l†r†) r r† l l† (1 + r l)`, with
`e^{iΦ r†r} = 1 + (e^{iΦ} - 1) r†r` (`LGT.ElectricKernel.phase_basis`). Source, with the first
factor of `ω` corrected: arXiv:2008.00882, lines 814–818. -/
def kernel (r r' l l' : A) (Φ : ℝ) : A :=
  (1 + (exp (Φ * I) - 1) • (r' * r)) * ((1 + l' * r') * (r * r' * (l * l')) * (1 + r * l))

/-- `𝒰ω = r l + r r† l l† + e^{iΦ} l†l r†r + e^{iΦ} l†r†`. Source: arXiv:2008.00882, lines 814–817.
-/
theorem kernel_eq (h : IsTwoModes r r' l l') (Φ : ℝ) :
    kernel r r' l l' Φ = r * l + r * r' * (l * l') + exp (Φ * I) • (l' * l * (r' * r)) +
      exp (Φ * I) • (l' * r') := by
  rw [kernel]
  normal_order h
  module

/-- The Majorana operators `r₁, r₂, l₁, l₂` with `c₁ = c + c†`, `c₂ = i(c - c†)`. Source:
arXiv:2008.00882, lines 754–758. -/
def majorana (r r' l l' : A) : Fin 4 → A :=
  ![r + r', I • (r - r'), l + l', I • (l - l')]

/-- The operator `C (1 + Σ_{i<j} i M_{ij} γ_i γ_j + q γ_0 γ_1 γ_2 γ_3)`, where `q` is the
coefficient of `θ_0 θ_1 θ_2 θ_3` in `exp((i/2) Σ θ_i M_{ij} θ_j)`: the operator with the Grassmann
representation `C exp((i/2) Σ θ_i M_{ij} θ_j)`. -/
def gaussian (C : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) (γ : Fin 4 → A) : A :=
  C • (1 + ((I * M 0 1) • (γ 0 * γ 1) + (I * M 0 2) • (γ 0 * γ 2) + (I * M 0 3) • (γ 0 * γ 3) +
      (I * M 1 2) • (γ 1 * γ 2) + (I * M 1 3) • (γ 1 * γ 3) + (I * M 2 3) • (γ 2 * γ 3)) +
    (I * M 0 1 * (I * M 2 3) - I * M 0 2 * (I * M 1 3) + I * M 0 3 * (I * M 1 2)) •
      (γ 0 * γ 1 * γ 2 * γ 3))

/-- The matrix `M(Φ)` of the operator `𝒰ω`, `t = tan(Φ/2)`. Source, corrected: arXiv:2008.00882,
lines 833–839. -/
def linkMatrix (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -(I * t), -t, -1; I * t, 0, -1, t; t, 1, 0, -(I * t); 1, -t, I * t, 0]

/-- The matrix `M(Φ)` as printed. Source: arXiv:2008.00882, lines 833–839. -/
def printedMatrix (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, I * t, -t, -1; -(I * t), 0, -1, t; t, 1, 0, I * t; 1, -t, -(I * t), 0]

/-- **`𝒰ω` in the Majorana operators**, with `p = 1 + e^{iΦ}` and `m = e^{iΦ} - 1`:
`4𝒰ω = p - m r₁l₁ - ip r₁l₂ + m r₂l₂ - ip r₂l₁ - im (r₁r₂ + l₁l₂) - p r₁r₂l₁l₂`. Source, corrected:
arXiv:2008.00882, lines 818–824. -/
theorem four_smul_kernel (h : IsTwoModes r r' l l') (Φ : ℝ) (p m : ℂ)
    (hp : p = 1 + exp (Φ * I)) (hm : m = exp (Φ * I) - 1) :
    (4 : ℂ) • kernel r r' l l' Φ =
      p • (1 : A) - m • ((r + r') * (l + l')) - (I * p) • ((r + r') * I • (l - l')) +
        m • (I • (r - r') * I • (l - l')) - (I * p) • (I • (r - r') * (l + l')) -
        (I * m) • ((r + r') * I • (r - r') + (l + l') * I • (l - l')) -
        p • ((r + r') * I • (r - r') * (l + l') * I • (l - l')) := by
  rw [kernel_eq h, hp, hm]
  generalize exp (Φ * I) = E
  normal_order h
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring

/-- `i tan(Φ/2) (1 + e^{iΦ}) = e^{iΦ} - 1`, that is `i tan(Φ/2) = m/p`. -/
theorem I_mul_tan_half (Φ : ℝ) (hp : 1 + exp (Φ * I) ≠ 0) :
    I * tan (Φ / 2) * (1 + exp (Φ * I)) = exp (Φ * I) - 1 := by
  have h1 : exp (Φ * I) = exp (Φ / 2 * I) * exp (Φ / 2 * I) := by
    rw [← exp_add]
    ring_nf
  have h2 : exp (Φ / 2 * I) * exp (-(Φ / 2 * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hc : exp (Φ / 2 * I) + exp (-(Φ / 2 * I)) ≠ 0 := by
    intro h
    refine hp ?_
    rw [h1]
    linear_combination exp (Φ / 2 * I) * h - h2
  rw [h1, tan, sin, cos, neg_mul]
  generalize exp (Φ / 2 * I) = a at *
  generalize exp (-(Φ / 2 * I)) = b at *
  field_simp
  linear_combination (b - a) * (1 + a ^ 2) * I_sq - 2 * a * h2

/-- **`𝒰ω` is the Gaussian operator of the matrix `M(Φ)`**, with `C = (1 + e^{iΦ})/4`,
`t = tan(Φ/2)` and `M_{r₁r₂} = M_{l₁l₂} = -it`. Source, corrected: arXiv:2008.00882,
lines 833–839. -/
theorem kernel_eq_gaussian (h : IsTwoModes r r' l l') (Φ : ℝ) (hp : 1 + exp (Φ * I) ≠ 0) :
    kernel r r' l l' Φ =
      gaussian ((1 + exp (Φ * I)) / 4) (linkMatrix (tan (Φ / 2))) (majorana r r' l l') := by
  have h1 := four_smul_kernel h Φ _ _ rfl rfl
  have ht := I_mul_tan_half Φ hp
  have h4 : kernel r r' l l' Φ = (1 / 4 : ℂ) • ((4 : ℂ) • kernel r r' l l' Φ) := by
    rw [smul_smul]
    norm_num
  rw [h4, h1, ← ht]
  simp only [gaussian, linkMatrix, majorana, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
  match_scalars <;> ring_nf
  simp only [I_sq, I_pow_four]
  ring

section Fock

open FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

omit [Fintype n] [LinearOrder n] in
private theorem eq_zero_of_add_self_eq_zero {T : Module.End ℂ (Fock n)} (h : T + T = 0) : T = 0 :=
  by
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

omit [Fintype n] in
/-- Two different modes of a Fock space. -/
theorem isTwoModes {a b : n} (hab : a ≠ b) : IsTwoModes (c a) (cdag a) (c b) (cdag b) where
  r_r' := eq_sub_of_add_eq (by rw [c_cdag, ite_eq_left rfl])
  l_l' := eq_sub_of_add_eq (by rw [c_cdag, ite_eq_left rfl])
  r_r := eq_zero_of_add_self_eq_zero (c_c a a)
  l_l := eq_zero_of_add_self_eq_zero (c_c b b)
  r'_r' := eq_zero_of_add_self_eq_zero (cdag_cdag a a)
  l'_l' := eq_zero_of_add_self_eq_zero (cdag_cdag b b)
  l_r := eq_neg_of_add_eq_zero_left (c_c b a)
  l'_r' := eq_neg_of_add_eq_zero_left (cdag_cdag b a)
  l_r' := eq_neg_of_add_eq_zero_left (by rw [c_cdag, ite_eq_right hab.symm])
  l'_r := eq_neg_of_add_eq_zero_right (by rw [c_cdag, ite_eq_right hab])

/-- The operator `1 + (e^{iΦ} - 1) r†r` is `e^{iΦ r†r}`: it multiplies a state with the mode
occupied by `e^{iΦ}`. -/
theorem phase_basis (a : n) (Φ : ℝ) (s : Finset n) :
    (1 + (exp (Φ * I) - 1) • (cdag a * c a)) (basis n s) =
      exp (if a ∈ s then Φ * I else 0) • basis n s := by
  have h := number_basis a s
  rw [number] at h
  rw [LinearMap.add_apply, LinearMap.smul_apply, h, one_apply_eq_self]
  split_ifs
  · module
  · rw [smul_zero, add_zero, exp_zero, one_smul]

omit [Fintype n] in
/-- **`𝒰ω` is not the Gaussian operator of the printed matrix**, for every `Φ` with
`e^{iΦ} ≠ ±1`. Source, refuted: arXiv:2008.00882, lines 819–839. -/
theorem kernel_ne_gaussian_printedMatrix {a b : n} (hab : a ≠ b) (Φ : ℝ)
    (hp : 1 + exp (Φ * I) ≠ 0) (hm : exp (Φ * I) - 1 ≠ 0) :
    kernel (c a) (cdag a) (c b) (cdag b) Φ ≠
      gaussian ((1 + exp (Φ * I)) / 4) (printedMatrix (tan (Φ / 2)))
        (majorana (c a) (cdag a) (c b) (cdag b)) := by
  rw [kernel_eq_gaussian (isTwoModes hab) Φ hp]
  have ht : tan (Φ / 2 : ℂ) ≠ 0 := by
    intro h0
    have := I_mul_tan_half Φ hp
    rw [h0, mul_zero, zero_mul] at this
    exact hm this.symm
  generalize tan (Φ / 2 : ℂ) = t at ht
  intro h
  set γ := majorana (c a) (cdag a) (c b) (cdag b) with hγ
  have h1 : ((1 + exp (Φ * I)) / 4 * (2 * t)) • (γ 0 * γ 1 + γ 2 * γ 3) = 0 := by
    rw [← sub_eq_zero] at h
    rw [← h]
    simp only [gaussian, linkMatrix, printedMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring
  have h2 := LinearMap.congr_fun h1 1
  have h3 : (γ 0 * γ 1 + γ 2 * γ 3) (1 : Fock n) = (-2 * I) • (1 : Fock n) := by
    simp only [hγ, majorana, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply, c_one,
      zero_sub, map_smul, map_neg, c_cdag_apply, cdag_cdag_self_apply, map_zero, ite_eq_left]
    module
  rw [LinearMap.smul_apply, h3, smul_smul, LinearMap.zero_apply, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · simp [hp, ht, I_ne_zero] at h2
  · exact one_ne_zero h2

end Fock

end ElectricKernel

end LGT

end
