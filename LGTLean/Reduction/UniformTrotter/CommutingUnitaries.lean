/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The magnetic energy bounds the squares of its derivatives

Let `T_p`, `p ∈ P`, be commuting unitary operators, such as the plaquette operators
`U_p = e^{iθ_p}` of a `U(1)` lattice gauge theory, and let

`B = (β/2) Σ_p (2 - T_p - T_p†)`, `J_e = (β/2) Σ_p w_p(e) (T_p - T_p†)`,

`w_p(e)` integers with `|w_p(e)| ≤ 1`, with at most `n` of the `p` at every `e` and at most `q` of
the `e` at every `p`. In the example `B = β Σ_p (1 - cos θ_p)` is the magnetic energy and `J_e` is
its derivative with respect to the angle of the link `e`. A function `β(1 - cos θ)` that is small
has a small derivative, `sin² θ ≤ 2 (1 - cos θ)`, and in the same way

* `Σ_e ‖J_e χ‖² ≤ 2 n q β ⟨χ, B χ⟩` (`LGT.UniformTrotter.sum_norm_sq_current_le`);
* `‖Σ_e J_e² χ‖ ≤ 2 n q β ‖B χ‖` (`LGT.UniformTrotter.norm_sum_current_sq_le`);
* `‖Σ_e J_e χ_e‖² ≤ 2 n q β Σ_e ⟨χ_e, B χ_e⟩`
  (`LGT.UniformTrotter.norm_sq_sum_current_apply_le`).

The norm of `J_e²` is of order `β²`; the bounds see one power of `β` and the energy of the state.
They are what makes the splitting error of a product formula uniform in the coupling.

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.UniformTrotter.magnetic` — the operator `B`.
* `LGT.UniformTrotter.current` — the operators `J_e`.
-/

open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace LGT

namespace UniformTrotter

variable {P E 𝓔 : Type*} [Fintype P] [Fintype E] [NormedAddCommGroup 𝓔] [InnerProductSpace ℂ 𝓔]
  [CompleteSpace 𝓔] (T : P → 𝓔 →L[ℂ] 𝓔) (β : ℝ) (w : P → E → ℤ)

/-- **The magnetic energy** `B = (β/2) Σ_p (2 - T_p - T_p†)`. -/
def magnetic : 𝓔 →L[ℂ] 𝓔 :=
  ((β / 2 : ℝ) : ℂ) • ∑ p, (2 - T p - star (T p))

/-- **The currents** `J_e = (β/2) Σ_p w_p(e) (T_p - T_p†)`. -/
def current (e : E) : 𝓔 →L[ℂ] 𝓔 :=
  ((β / 2 : ℝ) : ℂ) • ∑ p, (w p e : ℂ) • (T p - star (T p))

/-- Commuting unitary operators. -/
structure IsCommutingUnitary : Prop where
  star_mul_self : ∀ p, star (T p) * T p = 1
  mul_star_self : ∀ p, T p * star (T p) = 1
  comm : ∀ p p', Commute (T p) (T p')
  comm_star : ∀ p p', Commute (T p) (star (T p'))

/-- At most `n` of the `p` at every `e`, at most `q` of the `e` at every `p`, and entries in
`{0, 1, -1}`. -/
structure IsSparse (n q : ℕ) : Prop where
  abs_le_one : ∀ p e, |w p e| ≤ 1
  sum_left_le : ∀ e, ∑ p, |w p e| ≤ n
  sum_right_le : ∀ p, ∑ e, |w p e| ≤ q

variable {T β w}

omit [Fintype E] in
theorem star_current (e : E) : star (current T β w e) = -current T β w e := by
  rw [current, star_smul, star_sum, ← smul_neg, ← Finset.sum_neg_distrib, Complex.star_def,
    Complex.conj_ofReal]
  refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [star_smul, star_sub, star_star, ← smul_neg, neg_sub, Complex.star_def, map_intCast]

theorem isSelfAdjoint_magnetic : IsSelfAdjoint (magnetic T β) := by
  rw [IsSelfAdjoint, magnetic, star_smul, star_sum, Complex.star_def, Complex.conj_ofReal]
  refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [star_sub, star_sub, star_star, star_ofNat]
  abel

omit [Fintype E] in
theorem commute_current_current (hT : IsCommutingUnitary T) (e e' : E) :
    Commute (current T β w e) (current T β w e') := by
  have h : ∀ p p', Commute (T p - star (T p)) (T p' - star (T p')) := fun p p' ↦
    ((hT.comm p p').sub_right (hT.comm_star p p')).sub_left
      ((hT.comm_star p' p).symm.sub_right (hT.comm p p').star_star)
  exact (((Commute.sum_right _ _ _ fun p' _ ↦ Commute.sum_left _ _ _ fun p _ ↦
    ((h p p').smul_left _).smul_right _).smul_left _).smul_right _)

omit [Fintype E] in
theorem commute_magnetic_current (hT : IsCommutingUnitary T) (e : E) :
    Commute (magnetic T β) (current T β w e) := by
  have h : ∀ p p', Commute (2 - T p - star (T p)) (T p' - star (T p')) := fun p p' ↦
    (((Commute.ofNat_left 2 _).sub_left
      ((hT.comm p p').sub_right (hT.comm_star p p'))).sub_left
      ((hT.comm_star p' p).symm.sub_right (hT.comm p p').star_star))
  exact (((Commute.sum_right _ _ _ fun p' _ ↦ Commute.sum_left _ _ _ fun p _ ↦
    (h p p').smul_right _).smul_left _).smul_right _)

omit [Fintype E] in
/-- `⟨J_e χ, η⟩ = -⟨χ, J_e η⟩`. -/
theorem inner_current_left (e : E) (χ η : 𝓔) :
    inner ℂ (current T β w e χ) η = -inner ℂ χ (current T β w e η) := by
  rw [← adjoint_inner_right, ← star_eq_adjoint, star_current, neg_apply, inner_neg_right]

omit [CompleteSpace 𝓔] in
theorem two_apply (χ : 𝓔) : (2 : 𝓔 →L[ℂ] 𝓔) χ = (2 : ℂ) • χ := by
  rw [← one_add_one_eq_two, add_apply, one_apply_eq_self, two_smul]

/-- **The magnetic energy is a sum of squares**: `⟨χ, B χ⟩ = (β/2) Σ_p ‖χ - T_p χ‖²`. -/
theorem re_inner_magnetic (hT : IsCommutingUnitary T) (χ : 𝓔) :
    (inner ℂ χ (magnetic T β χ)).re = β / 2 * ∑ p, ‖χ - T p χ‖ ^ 2 := by
  rw [magnetic, smul_apply, inner_smul_right, Complex.re_ofReal_mul, sum_apply, inner_sum,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : ‖T p χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    have h := adjoint_inner_right (T p) χ (T p χ)
    rw [← star_eq_adjoint, ← mul_apply_eq_comp, hT.star_mul_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h.symm
  have h2 : (inner ℂ χ (star (T p) χ)).re = (inner ℂ χ (T p χ)).re := by
    rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
  have h3 : ((2 - T p - star (T p)) χ : 𝓔) = (2 : ℂ) • χ - T p χ - star (T p) χ := by
    rw [sub_apply, sub_apply, two_apply]
  have h4 : (inner ℂ χ χ).re = ‖χ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h3, inner_sub_right, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.sub_re, h2,
    @norm_sub_sq ℂ, h1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, h4]
  simp only [RCLike.re_to_complex]
  ring

theorem re_inner_magnetic_nonneg (hT : IsCommutingUnitary T) (hβ : 0 ≤ β) (χ : 𝓔) :
    0 ≤ (inner ℂ χ (magnetic T β χ)).re := by
  rw [re_inner_magnetic hT]
  positivity

/-- **The squares of the currents are bounded by the magnetic energy**:
`Σ_e ‖J_e χ‖² ≤ 2 n q β ⟨χ, B χ⟩`. -/
theorem sum_norm_sq_current_le (hT : IsCommutingUnitary T) (hβ : 0 ≤ β) {n q : ℕ}
    (hw : IsSparse w n q) (χ : 𝓔) :
    ∑ e, ‖current T β w e χ‖ ^ 2 ≤ 2 * n * q * β * (inner ℂ χ (magnetic T β χ)).re := by
  have hiso : ∀ p (η : 𝓔), ‖star (T p) η‖ = ‖η‖ := fun p η ↦ by
    have h := adjoint_inner_left (T p) (star (T p) η) η
    rw [← star_eq_adjoint, ← mul_apply_eq_comp, hT.mul_star_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    exact_mod_cast h
  have hiso' : ∀ p (η : 𝓔), ‖T p η‖ = ‖η‖ := fun p η ↦ by
    rw [← hiso p (T p η), ← mul_apply_eq_comp, hT.star_mul_self, one_apply_eq_self]
  -- `sin² θ ≤ 2 (1 - cos θ)`
  have hsin : ∀ p, ‖(T p - star (T p)) χ‖ ≤ 2 * ‖χ - T p χ‖ := fun p ↦ by
    have h : (T p - star (T p)) χ = star (T p) (T p (T p χ - χ) + (T p χ - χ)) := by
      have h' : ∀ η, star (T p) (T p η) = η := fun η ↦ by
        rw [← mul_apply_eq_comp, hT.star_mul_self, one_apply_eq_self]
      rw [map_add, h', map_sub (star (T p)), h', sub_apply]
      abel
    rw [h, hiso]
    refine (norm_add_le _ _).trans ?_
    rw [hiso', norm_sub_rev χ]
    linarith
  have h1 : ∀ e, ‖current T β w e χ‖ ^ 2 ≤
      β ^ 2 * (n * ∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖ ^ 2) := fun e ↦ by
    have hle : ‖current T β w e χ‖ ≤ β * ∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖ := by
      rw [current, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), sum_apply]
      have : ‖∑ p, ((w p e : ℂ) • (T p - star (T p))) χ‖ ≤
          2 * ∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖ := by
        rw [Finset.mul_sum]
        refine norm_sum_le_of_le _ fun p _ ↦ ?_
        rw [smul_apply, norm_smul, Complex.norm_intCast]
        have := mul_le_mul_of_nonneg_left (hsin p) (abs_nonneg (w p e : ℝ))
        linarith
      calc β / 2 * _ ≤ β / 2 * (2 * ∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have hcs : (∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖) ^ 2 ≤
        n * ∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖ ^ 2 := by
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun p ↦ (|w p e| : ℝ) * ‖χ - T p χ‖) (f := fun p ↦ (|w p e| : ℝ))
        (g := fun p ↦ (|w p e| : ℝ) * ‖χ - T p χ‖ ^ 2) (fun p _ ↦ abs_nonneg _)
        (fun p _ ↦ by positivity) (fun p _ ↦ by rw [mul_pow, sq, sq, mul_assoc])
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun p _ ↦ by positivity))
      exact_mod_cast hw.sum_left_le e
    calc ‖current T β w e χ‖ ^ 2 ≤ (β * ∑ p, (|w p e| : ℝ) * ‖χ - T p χ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
  refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans ?_
  rw [re_inner_magnetic hT, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ p, ∑ e, (|w p e| : ℝ) * ‖χ - T p χ‖ ^ 2 ≤ q * ∑ p, ‖χ - T p χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hw.sum_right_le p
  calc β ^ 2 * (n * ∑ p, ∑ e, (|w p e| : ℝ) * ‖χ - T p χ‖ ^ 2)
      ≤ β ^ 2 * (n * (q * ∑ p, ‖χ - T p χ‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- **The double commutator is bounded by the magnetic energy**:
`‖Σ_e J_e² χ‖ ≤ 2 n q β ‖B χ‖`. -/
theorem norm_sum_current_sq_le (hT : IsCommutingUnitary T) (hβ : 0 ≤ β) {n q : ℕ}
    (hw : IsSparse w n q) (χ : 𝓔) :
    ‖∑ e, current T β w e (current T β w e χ)‖ ≤ 2 * n * q * β * ‖magnetic T β χ‖ := by
  set J := current T β w with hJ
  set R : 𝓔 →L[ℂ] 𝓔 := ∑ e, J e * J e with hR
  have hRχ : ∀ η, R η = ∑ e, J e (J e η) := fun η ↦ by
    rw [hR, sum_apply]
    rfl
  have hc : ∀ e, Commute R (J e) := fun e ↦ Commute.sum_left _ _ _ fun e' _ ↦
    (commute_current_current hT e' e).mul_left (commute_current_current hT e' e)
  have hswap : ∀ e η η', inner ℂ (J e η) η' = -inner ℂ η (J e η') := inner_current_left
  -- the form of `-R` is the sum of the squares of the currents
  have hform : ∀ η, (inner ℂ η (R η)).re = -∑ e, ‖J e η‖ ^ 2 := fun η ↦ by
    rw [hRχ, inner_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← neg_eq_iff_eq_neg, ← Complex.neg_re, ← hswap, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : ‖R χ‖ ^ 2 ≤ 2 * n * q * β * ∑ e, (inner ℂ (J e χ) (magnetic T β (J e χ))).re := by
    have : ‖R χ‖ ^ 2 = ∑ e, -(inner ℂ (J e χ) (R (J e χ))).re := by
      have h : (inner ℂ (R χ) (R χ)).re = ‖R χ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← h]
      conv_lhs => rw [hRχ χ]
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← hRχ χ, hswap, Complex.neg_re, ← mul_apply_eq_comp, ← (hc e).eq, mul_apply_eq_comp]
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [hform, neg_neg]
    exact sum_norm_sq_current_le hT hβ hw _
  have h2 : ∑ e, (inner ℂ (J e χ) (magnetic T β (J e χ))).re ≤ ‖R χ‖ * ‖magnetic T β χ‖ := by
    have : ∑ e, (inner ℂ (J e χ) (magnetic T β (J e χ))).re =
        -(inner ℂ (R χ) (magnetic T β χ)).re := by
      rw [hRχ, sum_inner, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hswap (η := J e χ), Complex.neg_re, neg_neg]
      exact congrArg (fun A : 𝓔 →L[ℂ] 𝓔 ↦ (inner ℂ (J e χ) (A χ)).re)
        (commute_magnetic_current hT e).eq
    rw [this]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [← hRχ]
  have hc0 : (0 : ℝ) ≤ 2 * n * q * β := by positivity
  rcases (norm_nonneg (R χ)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖R χ‖ * ‖R χ‖ = ‖R χ‖ ^ 2 := (sq _).symm
      _ ≤ 2 * n * q * β * (‖R χ‖ * ‖magnetic T β χ‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hc0)
      _ = _ := by ring

/-- **The scalar product of the currents with a vector field**:
`‖Σ_e J_e χ_e‖² ≤ 2 n q β Σ_e ⟨χ_e, B χ_e⟩`. -/
theorem norm_sq_sum_current_apply_le (hT : IsCommutingUnitary T) (hβ : 0 ≤ β) {n q : ℕ}
    (hw : IsSparse w n q) (χ : E → 𝓔) :
    ‖∑ e, current T β w e (χ e)‖ ^ 2 ≤
      2 * n * q * β * ∑ e, (inner ℂ (χ e) (magnetic T β (χ e))).re := by
  set J := current T β w with hJ
  have hswap : ∀ e η η', inner ℂ (J e η) η' = -inner ℂ η (J e η') := inner_current_left
  have h1 : ‖∑ e, J e (χ e)‖ ^ 2 = ∑ e, ∑ e', (inner ℂ (J e' (χ e)) (J e (χ e'))).re := by
    have h : (inner ℂ (∑ e, J e (χ e)) (∑ e, J e (χ e))).re = ‖∑ e, J e (χ e)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [hswap, hswap]
    exact congrArg (fun A : 𝓔 →L[ℂ] 𝓔 ↦ (-inner ℂ (χ e) (A (χ e'))).re)
      (commute_current_current hT e e').eq
  have h2 : ‖∑ e, J e (χ e)‖ ^ 2 ≤ ∑ e, ∑ e', ‖J e' (χ e)‖ ^ 2 := by
    have h : ∀ e e', (inner ℂ (J e' (χ e)) (J e (χ e'))).re ≤
        ‖J e' (χ e)‖ ^ 2 / 2 + ‖J e (χ e')‖ ^ 2 / 2 := fun e e' ↦ by
      have := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (J e' (χ e)) (J e (χ e')))
      nlinarith [sq_nonneg (‖J e' (χ e)‖ - ‖J e (χ e')‖)]
    rw [h1]
    refine (Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' _ ↦ h e e').trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun e e' ↦ ‖J e (χ e')‖ ^ 2 / 2)]
    simp only [← Finset.sum_div]
    ring
  refine h2.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ ↦ sum_norm_sq_current_le hT hβ hw _

end UniformTrotter

end LGT
