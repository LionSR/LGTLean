/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.DiagonalPhase

/-!
# One step of the second-order product formula with an unbounded diagonal part

Let `A` be the multiplication by a function `f` on `ℓ²(X)`, unbounded in general, and `B` a
bounded self-adjoint operator. The symmetric product formula replaces `e^{-iτ(A + B)}` by

`S(τ) = e^{-i τ A / 2} e^{-i τ B} e^{-i τ A / 2}`

(`LGT.UniformTrotter.strangStep`). For a solution `u` of `u' = -i (A + B) u` in the domain of `A`,

`d/ds S(s) u(τ - s) = e^{-i s A / 2} e^{-i s B} (-i B χ + i e^{-i s A / 2} B u - (i/2) z)`,

`χ = e^{-i s A / 2} u`, `z = e^{i s B} A e^{-i s B} χ - A χ`
(`LGT.UniformTrotter.hasDerivAt_strangStep`). In this expression the operator `A` appears only
through its translation by `e^{-i s B}`, and the terms of first order in `s` cancel. For an
operator `B = b + Σ_k c_k(x) ψ(σ_k x)` the first two terms and the part `-i s [A, B] χ` of `z`
add up to at most `(s²/8) ‖Σ_k |c_k| (f - f ∘ σ_k)² |u ∘ σ_k|‖`
(`LGT.UniformTrotter.norm_bracket_le`). The bound uses the state `u`, not the norm of an operator.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.expI` — the unitary operator `e^{-i t B}` of a bounded `B`.
* `LGT.UniformTrotter.strangStep` — one step of the product formula.

## Main results

* `LGT.UniformTrotter.norm_strangStep_sub_le` — the error of one step.
* `LGT.UniformTrotter.norm_strangStep_pow_sub_le` — the errors of the steps add up.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

variable {X : Type*}

/-! ### The step -/

/-- The unitary operator `e^{-i t B}` of a bounded self-adjoint operator `B`. -/
def expI (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (t : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  NormedSpace.exp ((-t : ℂ) • (Complex.I • B))

/-- **One step of the second-order product formula**,
`S(τ) = e^{-i τ A / 2} e^{-i τ B} e^{-i τ A / 2}`, `A` the multiplication by `f`. -/
def strangStep (f : X → ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (τ : ℝ) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  phase f (τ / 2) * expI B τ * phase f (τ / 2)

variable {f : X → ℝ} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem strangStep_apply (f : X → ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (τ : ℝ) (ψ : ℓ²(X, ℂ)) :
    strangStep f B τ ψ = phase f (τ / 2) (expI B τ (phase f (τ / 2) ψ)) :=
  rfl

theorem norm_expI_apply (hB : IsSelfAdjoint B) (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    ‖expI B t ψ‖ = ‖ψ‖ := by
  rw [expI, show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, norm_exp_smul_apply hB]

@[simp]
theorem expI_zero (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : expI B 0 = 1 := by
  rw [expI, Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero]

theorem expI_apply (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    expI B t ψ = NormedSpace.exp ((-t : ℂ) • (Complex.I • B)) ψ :=
  rfl

/-- `e^{-i t B} ψ` solves `u' = -i B u`. -/
theorem hasDerivAt_expI_apply (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) (t : ℝ) :
    HasDerivAt (fun t ↦ expI B t ψ) (-Complex.I • B (expI B t ψ)) t := by
  have h := hasDerivAt_exp_apply (-(Complex.I • B)) (hasDerivAt_const t ψ)
  have hc : ∀ s : ℝ, NormedSpace.exp ((s : ℂ) • -(Complex.I • B)) = expI B s := fun s ↦ by
    rw [expI, smul_neg, neg_smul]
  simp only [hc, add_zero] at h
  refine h.congr_deriv ?_
  have hcomm : Commute (expI B t) (-(Complex.I • B)) :=
    (((Commute.refl (Complex.I • B)).smul_left (-t : ℂ)).neg_right).exp_left
  have h2 := congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) hcomm.eq
  simp only [mul_apply_eq_comp] at h2
  rw [h2, neg_apply, smul_apply, neg_smul]

/-- The exponentials of commuting operators multiply. -/
theorem expI_add {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : Commute A B) (t : ℝ) :
    expI (A + B) t = expI A t * expI B t := by
  let : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
  rw [expI, smul_add, smul_add]
  exact NormedSpace.exp_add_of_commute
    ((((h.smul_left _).smul_right _).smul_left _).smul_right _)

theorem expI_smul (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (a t : ℝ) :
    expI ((a : ℂ) • B) t = expI B (a * t) := by
  rw [expI, expI, smul_comm Complex.I (a : ℂ), smul_smul]
  congr 2
  push_cast
  ring

/-- **Duhamel's bound for two unitary groups**: if `A` and `B` differ by at most `c` along
`e^{-i s B} ψ`, `s` between `0` and `t`, then `‖e^{-i t A} ψ - e^{-i t B} ψ‖ ≤ c |t|`. -/
theorem norm_expI_sub_expI_le {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : IsSelfAdjoint A)
    {ψ : ℓ²(X, ℂ)} {c t : ℝ}
    (hc : ∀ s ∈ Set.uIcc 0 t, ‖A (expI B s ψ) - B (expI B s ψ)‖ ≤ c) :
    ‖expI A t ψ - expI B t ψ‖ ≤ c * |t| := by
  have h : ‖expI B t ψ - expI A t (expI B 0 ψ)‖ ≤ c * |t| :=
    norm_sub_exp_le_of_uIcc hA (hasDerivAt_expI_apply B ψ) hc
  rwa [expI_zero, one_apply_eq_self, norm_sub_rev] at h

/-- The product formula preserves the norm. -/
theorem norm_strangStep_apply (hB : IsSelfAdjoint B) (τ : ℝ) (ψ : ℓ²(X, ℂ)) :
    ‖strangStep f B τ ψ‖ = ‖ψ‖ := by
  rw [strangStep_apply, norm_phase_apply, norm_expI_apply hB, norm_phase_apply]

@[simp]
theorem strangStep_zero_apply (f : X → ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    strangStep f B 0 ψ = ψ := by
  rw [strangStep_apply, zero_div, phase_zero, phase_zero, expI_zero]
  rfl

/-- **The derivative of the interpolation** `s ↦ S(s) u(τ - s)` between the exact evolution at
`s = 0` and the product formula at `s = τ`. -/
theorem hasDerivAt_strangStep {u : ℝ → ℓ²(X, ℂ)} {v z : ℓ²(X, ℂ)} {τ s : ℝ}
    (hu : HasDerivAt u (-Complex.I • (v + B (u (τ - s)))) (τ - s)) (hv : IsMul f (u (τ - s)) v)
    (hz : IsMul f (expI B s (phase f (s / 2) (u (τ - s))))
      (expI B s (phase f (s / 2) v + z))) :
    HasDerivAt (fun s ↦ strangStep f B s (u (τ - s)))
      (phase f (s / 2) (expI B s (-Complex.I • B (phase f (s / 2) (u (τ - s))) +
        Complex.I • phase f (s / 2) (B (u (τ - s))) - (Complex.I / 2) • z))) s := by
  have hs : ∀ s : ℝ, s / 2 = 2⁻¹ * s := fun s ↦ by ring
  simp only [strangStep_apply]
  -- the inner phase
  have h1 : HasDerivAt (fun s ↦ phase f (s / 2) (u (τ - s)))
      (phase f (s / 2) ((Complex.I / 2) • v + Complex.I • B (u (τ - s)))) s := by
    simp only [hs]
    refine (hasDerivAt_phase_apply 2⁻¹ (hu.comp_const_sub τ s) hv).congr_deriv ?_
    congr 1
    push_cast
    module
  -- the exponential of the bounded operator
  have h2 : HasDerivAt (fun s ↦ expI B s (phase f (s / 2) (u (τ - s))))
      (expI B s (-Complex.I • B (phase f (s / 2) (u (τ - s))) +
        phase f (s / 2) ((Complex.I / 2) • v + Complex.I • B (u (τ - s))))) s := by
    have he : ∀ s : ℝ, expI B s = NormedSpace.exp ((s : ℂ) • (-Complex.I • B)) := fun s ↦ by
      rw [expI, neg_smul, neg_smul, smul_neg]
    simp only [he]
    exact hasDerivAt_exp_apply (-Complex.I • B) h1
  -- the outer phase
  have h3 := hasDerivAt_phase_apply 2⁻¹ h2 hz
  simp only [← hs] at h3
  refine h3.congr_deriv ?_
  congr 1
  rw [← (expI B s).map_smul, ← (expI B s).map_sub]
  congr 1
  simp only [map_add, map_smul]
  push_cast
  module

/-- **The error of one step.** Let `u` solve `u' = -i (A + B) u` in the domain of `A`, let
`e^{i s B} A e^{-i s B} = A + z(s)` on `e^{-i s A / 2} u(τ - s)`, and let `b(s)` be a primitive of
a bound of `-i B χ + i e^{-i s A / 2} B u - (i/2) z`. Then `‖S(τ) u(0) - u(τ)‖ ≤ b(τ)`. -/
theorem norm_strangStep_sub_le (hB : IsSelfAdjoint B) {u v : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • (v t + B (u t))) t) (hv : ∀ t, IsMul f (u t) (v t))
    {τ : ℝ} (hτ : 0 ≤ τ) {z : ℝ → ℓ²(X, ℂ)}
    (hz : ∀ s, 0 ≤ s → s ≤ τ → IsMul f (expI B s (phase f (s / 2) (u (τ - s))))
      (expI B s (phase f (s / 2) (v (τ - s)) + z s)))
    {b b' : ℝ → ℝ} (hb0 : b 0 = 0) (hb : ∀ s, HasDerivAt b (b' s) s)
    (hbound : ∀ s, 0 ≤ s → s ≤ τ → ‖-Complex.I • B (phase f (s / 2) (u (τ - s))) +
      Complex.I • phase f (s / 2) (B (u (τ - s))) - (Complex.I / 2) • z s‖ ≤ b' s) :
    ‖strangStep f B τ (u 0) - u τ‖ ≤ b τ := by
  have hd := fun s (h0 : 0 ≤ s) (h1 : s ≤ τ) ↦
    (hasDerivAt_strangStep (hu (τ - s)) (hv (τ - s)) (hz s h0 h1)).sub_const (u τ)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := τ) (B := b)
    (fun s hs ↦ (hd s hs.1 hs.2).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s hs.1 hs.2.le).hasDerivWithinAt) (by simp [hb0]) hb
    (fun s hs ↦ by
      rw [norm_phase_apply, norm_expI_apply hB]
      exact hbound s hs.1 hs.2.le) (Set.right_mem_Icc.2 hτ)
  simpa using h

/-- **The errors of the steps add up**: if every step of length `τ` along the solution `u` has an
error of at most `ε`, then `r` steps have an error of at most `r ε`. -/
theorem norm_strangStep_pow_sub_le (hB : IsSelfAdjoint B) {u : ℝ → ℓ²(X, ℂ)} {τ ε : ℝ}
    (h : ∀ t, ‖strangStep f B τ (u t) - u (t + τ)‖ ≤ ε) (r : ℕ) :
    ‖(strangStep f B τ ^ r) (u 0) - u (r * τ)‖ ≤ r * ε := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (strangStep f B τ ^ (r + 1)) (u 0) - u ((r + 1 : ℕ) * τ) =
        strangStep f B τ ((strangStep f B τ ^ r) (u 0) - u (r * τ)) +
          (strangStep f B τ (u (r * τ)) - u (r * τ + τ)) := by
      rw [pow_succ', mul_apply_eq_comp, map_sub,
        show ((r + 1 : ℕ) : ℝ) * τ = r * τ + τ by push_cast; ring]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_strangStep_apply hB, Nat.cast_succ]
    linarith [h (r * τ)]

/-! ### A constant added to the bounded part -/

/-- A constant added to `B` multiplies the step by a phase. -/
theorem strangStep_add_const (f : X → ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (b τ : ℝ) :
    strangStep f (B + (b : ℂ) • 1) τ =
      Complex.exp (-Complex.I * b * τ) • strangStep f B τ := by
  have h : expI (B + (b : ℂ) • 1) τ = Complex.exp (-Complex.I * b * τ) • expI B τ := by
    let : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
    have e : (-τ : ℂ) • (Complex.I • (B + (b : ℂ) • 1)) =
        algebraMap ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (-Complex.I * b * τ) +
          (-τ : ℂ) • (Complex.I • B) := by
      rw [Algebra.algebraMap_eq_smul_one]
      module
    rw [expI, e, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Algebra.smul_def, expI]
  rw [strangStep, strangStep, h, mul_smul_comm, smul_mul_assoc]

/-- A constant added to `B` and to the energies does not change the error of the product
formula. -/
theorem norm_strangStep_add_const_pow_sub (f : X → ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (b τ : ℝ)
    {ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (ε : ι → ℝ) (c : ι → ℂ) (r : ℕ) :
    ‖(strangStep f (B + (b : ℂ) • 1) τ ^ r) (evolution ψ (fun j ↦ ε j + b) c 0) -
        evolution ψ (fun j ↦ ε j + b) c (r * τ)‖ =
      ‖(strangStep f B τ ^ r) (evolution ψ ε c 0) - evolution ψ ε c (r * τ)‖ := by
  have hev : ∀ t : ℝ, evolution ψ (fun j ↦ ε j + b) c t =
      Complex.exp (-Complex.I * b * t) • evolution ψ ε c t := fun t ↦ by
    rw [evolution, evolution, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_left_comm, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  have hp : Complex.exp (-Complex.I * b * τ) ^ r =
      Complex.exp (((-(b * (r * τ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [strangStep_add_const, smul_pow, hev, hev, smul_apply, hp, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul,
    show -Complex.I * b * ((r * τ : ℝ) : ℂ) = ((-(b * (r * τ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, ← smul_sub, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Sums of weighted translations -/

/-- The comparison of norms from a comparison at every configuration. -/
theorem norm_le_of_apply_le {ψ φ : ℓ²(X, ℂ)} (h : ∀ x, ‖ψ x‖ ≤ ‖φ x‖) : ‖ψ‖ ≤ ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← tsum_norm_sq, ← tsum_norm_sq]
  exact Summable.tsum_le_tsum (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
    (summable_norm_sq _) (summable_norm_sq _)

/-- `|e^{i y} - 1 - i y| ≤ y² / 2`. -/
theorem norm_exp_mul_I_sub_one_sub_le (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
  -- for `y ≥ 0`, from the derivative `i (e^{i y} - 1)`
  have key : ∀ y : ℝ, 0 ≤ y → ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I) - 1 - s * Complex.I)
        (Complex.exp (s * Complex.I) * Complex.I - Complex.I) s := fun s ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
      exact ((h1.cexp.sub_const 1).sub h1)
    have hb : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) s s := fun s ↦ by
      have := (hasDerivAt_pow 2 s).div_const 2
      simpa using this
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).hasDerivWithinAt)
      (by simp) hb (fun s hs ↦ ?_) (Set.right_mem_Icc.2 hy)
    rw [← sub_one_mul, norm_mul, Complex.norm_I, mul_one, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg hs.1])
  rcases le_total 0 y with hy | hy
  · exact key y hy
  · have h := key (-y) (neg_nonneg.2 hy)
    rw [neg_sq, ← Complex.norm_conj] at h
    simpa [← Complex.exp_conj, sub_eq_add_neg] using h

/-- **A sum of weighted translations** `(B ψ)(x) = b ψ(x) + Σ_k c_k(x) ψ(σ_k x)`. -/
def IsShiftSum {K : Type*} [Fintype K] (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (b : ℂ) (c : K → X → ℂ)
    (σ : K → X → X) : Prop :=
  ∀ ψ x, B ψ x = b * ψ x + ∑ k, c k x * ψ (σ k x)

section ShiftSum

variable {K : Type*} [Fintype K] {b : ℂ} {c : K → X → ℂ} {σ : K → X → X}

/-- The commutator of the multiplication by `f` with a sum of weighted translations. -/
theorem IsShiftSum.commutator_apply (hB : IsShiftSum B b c σ) {ψ φ η : ℓ²(X, ℂ)}
    (h : IsMul f ψ φ) (hη : IsMul f (B ψ) (B φ + η)) (x : X) :
    η x = ∑ k, c k x * ((f x - f (σ k x) : ℝ) : ℂ) * ψ (σ k x) := by
  have h1 := hη x
  rw [lp.coeFn_add, Pi.add_apply, hB, hB] at h1
  rw [← sub_eq_iff_eq_add'.2 h1.symm, h x, mul_add, Finset.mul_sum]
  rw [show ∀ p q r s : ℂ, p + q - (r + s) = (p - r) + (q - s) from fun p q r s ↦ by ring,
    ← Finset.sum_sub_distrib,
    show (f x : ℂ) * (b * ψ x) - b * (f x * ψ x) = 0 by ring, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h (σ k x)]
  push_cast
  ring

/-- **The terms of first order cancel.** For `χ = e^{-i h A} u` and `η = [A, B] χ`,
`‖-i B χ + i e^{-i h A} B u - h η‖ ≤ (h²/2) ‖D‖` whenever
`Σ_k |c_k(x)| (f(x) - f(σ_k x))² |u(σ_k x)| ≤ |D(x)|`. -/
theorem IsShiftSum.norm_bracket_le (hB : IsShiftSum B b c σ) {u v D η : ℓ²(X, ℂ)}
    (hD : ∀ x, ∑ k, ‖c k x‖ * (f x - f (σ k x)) ^ 2 * ‖u (σ k x)‖ ≤ ‖D x‖) (h : ℝ)
    (hv : IsMul f u v)
    (hη : IsMul f (B (phase f h u)) (B (phase f h v) + η)) :
    ‖-Complex.I • B (phase f h u) + Complex.I • phase f h (B u) - (h : ℂ) • η‖ ≤
      h ^ 2 / 2 * ‖D‖ := by
  have hc : ‖((h ^ 2 / 2 : ℝ) : ℂ) • D‖ = h ^ 2 / 2 * ‖D‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← hc]
  refine norm_le_of_apply_le fun x ↦ ?_
  have hR : ‖(((h ^ 2 / 2 : ℝ) : ℂ) • D) x‖ = h ^ 2 / 2 * ‖D x‖ := by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hL : (-Complex.I • B (phase f h u) + Complex.I • phase f h (B u) - (h : ℂ) • η) x =
      ∑ k, Complex.I * c k x * phase f h u (σ k x) *
        (Complex.exp (((-(h * (f x - f (σ k x))) : ℝ) : ℂ) * Complex.I) - 1 -
          ((-(h * (f x - f (σ k x))) : ℝ) : ℂ) * Complex.I) := by
    rw [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hB.commutator_apply (hv.phase_apply f h) hη, phase_apply f h (B u), hB, hB]
    rw [show ∀ p q r s w e : ℂ, -p * (q + r) + p * (e * (s + w)) =
      p * (e * s - q) + (-p * r + p * (e * w)) from fun p q r s w e ↦ by ring]
    rw [phase_apply f h u x, show ∀ e b u : ℂ, e * (b * u) - b * (e * u) = 0 from
      fun e b u ↦ by ring, mul_zero, zero_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he : Complex.exp (((-(h * f x) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(h * (f x - f (σ k x))) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(h * f (σ k x)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he, phase_apply f h u (σ k x)]
    push_cast
    linear_combination (-c k x * (h * (f x - f (σ k x))) *
      Complex.exp (-(h * f (σ k x)) * Complex.I) * u (σ k x)) * Complex.I_mul_I
  rw [hR, hL]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ k, h ^ 2 / 2 * (‖c k x‖ * (f x - f (σ k x)) ^ 2 * ‖u (σ k x)‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_phase_apply_apply]
        refine (mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_one_sub_le _)
          (by positivity)).trans (le_of_eq ?_)
        ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hD x) (by positivity)

/-- **`B` after the phases**: `‖B e^{-i h A} u‖ ≤ ‖B u‖ + h ‖[A, B] u‖ + (h²/2) ‖D‖`, with `D` as
in `LGT.UniformTrotter.IsShiftSum.norm_bracket_le`. -/
theorem IsShiftSum.norm_apply_phase_le (hB : IsShiftSum B b c σ) {u v D η : ℓ²(X, ℂ)}
    (hD : ∀ x, ∑ k, ‖c k x‖ * (f x - f (σ k x)) ^ 2 * ‖u (σ k x)‖ ≤ ‖D x‖) {h : ℝ} (hh : 0 ≤ h)
    (hv : IsMul f u v) (hη : IsMul f (B u) (B v + η)) :
    ‖B (phase f h u)‖ ≤ ‖B u‖ + h * ‖η‖ + h ^ 2 / 2 * ‖D‖ := by
  have hc : ‖((h ^ 2 / 2 : ℝ) : ℂ) • D‖ = h ^ 2 / 2 * ‖D‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have key : ‖phase f (-h) (B (phase f h u)) - B u - (Complex.I * h) • η‖ ≤ h ^ 2 / 2 * ‖D‖ := by
    rw [← hc]
    refine norm_le_of_apply_le fun x ↦ ?_
    have hR : ‖(((h ^ 2 / 2 : ℝ) : ℂ) • D) x‖ = h ^ 2 / 2 * ‖D x‖ := by
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hL : (phase f (-h) (B (phase f h u)) - B u - (Complex.I * h) • η) x =
        ∑ k, c k x * u (σ k x) *
          (Complex.exp (((h * (f x - f (σ k x)) : ℝ) : ℂ) * Complex.I) - 1 -
            ((h * (f x - f (σ k x)) : ℝ) : ℂ) * Complex.I) := by
      rw [lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hB.commutator_apply hv hη, phase_apply f (-h), hB, hB]
      have h0 : Complex.exp (((-(-h * f x) : ℝ) : ℂ) * Complex.I) *
          (b * phase f h u x) = b * u x := by
        rw [phase_apply, mul_left_comm, ← mul_assoc (Complex.exp _), ← Complex.exp_add,
          ← add_mul, ← Complex.ofReal_add]
        simp
      rw [mul_add, h0, add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he : Complex.exp (((h * (f x - f (σ k x)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(-h * f x) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(h * f (σ k x)) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [he, phase_apply f h u (σ k x)]
      push_cast
      ring
    rw [hR, hL]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k, h ^ 2 / 2 * (‖c k x‖ * (f x - f (σ k x)) ^ 2 * ‖u (σ k x)‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul]
          refine (mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_one_sub_le _)
            (by positivity)).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hD x) (by positivity)
  have hη' : ‖(Complex.I * h) • η‖ = h * ‖η‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh]
  calc ‖B (phase f h u)‖ = ‖phase f (-h) (B (phase f h u))‖ := (norm_phase_apply _ _ _).symm
    _ = ‖(phase f (-h) (B (phase f h u)) - B u - (Complex.I * h) • η) +
          (B u + (Complex.I * h) • η)‖ := by congr 1; abel
    _ ≤ h ^ 2 / 2 * ‖D‖ + (‖B u‖ + h * ‖η‖) := (norm_add_le _ _).trans
        (add_le_add key ((norm_add_le _ _).trans (by rw [hη'])))
    _ = _ := by ring

end ShiftSum

end UniformTrotter

end LGT
