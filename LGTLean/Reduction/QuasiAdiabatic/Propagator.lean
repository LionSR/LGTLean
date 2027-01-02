/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LipschitzODE
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.NoncommRing

/-!
# The evolution of time one under a time-dependent generator

Let `K(s)`, `0 ≤ s ≤ 1`, be a norm-continuous family of elements of a C*-algebra. The propagator
`U` of `K` is the solution of

`U'(s) = i K(s) U(s)`,  `U(0) = 1`.

It exists (`ManyBody.exists_isPropagator`), it is unique (`ManyBody.IsPropagator.eqOn`), and it is
unitary when all `K(s)` are self-adjoint. In the convention `i dU/ds = K U` the generator is `-K`.
Everything that commutes with all `K(s)` commutes with `U(s)`
(`ManyBody.IsPropagator.commute`); for a gauge-invariant generator this is the gauge invariance of
the evolution. The propagators of two generators with `‖K(s) - K'(s)‖ ≤ c` differ by at most `c s`
(`ManyBody.IsPropagator.norm_sub_le`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.PeriodicAverage.flow`.

## Main definitions

* `ManyBody.IsPropagator K U` — `U` is the propagator of `K` on `[0, 1]`.

## Main results

* `ManyBody.exists_isPropagator` — existence.
* `ManyBody.IsPropagator.mem_unitary` — unitarity.
* `ManyBody.IsPropagator.commute` — the elements that commute with the generator.
* `ManyBody.IsPropagator.norm_sub_le` — the dependence on the generator.
-/

open Set
open scoped NNReal

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {K K' U U' : ℝ → 𝒜}

/-- **The propagator** of the generator `K` on `[0, 1]`: `U(0) = 1` and `U'(s) = i K(s) U(s)`. -/
structure IsPropagator (K U : ℝ → 𝒜) : Prop where
  /-- the initial value -/
  zero : U 0 = 1
  /-- the differential equation -/
  hasDerivWithinAt : ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt U (Complex.I • (K s * U s)) (Icc 0 1) s

/-- A solution of a homogeneous linear inequality with the initial value zero vanishes. -/
theorem eq_zero_of_norm_derivWithin_le {𝓕 : Type*} [NormedAddCommGroup 𝓕] [NormedSpace ℝ 𝓕]
    {f f' : ℝ → 𝓕} {c : ℝ} (h0 : f 0 = 0)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f' s‖ ≤ c * ‖f s‖) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : f s = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) h0
    (fun t ht ↦ hb t (Ico_subset_Icc_self ht)) s hs

/-- A function with a derivative bounded by `c` on `[0, 1]`. -/
theorem norm_sub_zero_le_of_norm_derivWithin_le {f f' : ℝ → 𝒜} {c : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f' s‖ ≤ c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖f s - f 0‖ ≤ c * s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun t ht ↦ hb t (Ico_subset_Icc_self ht)) s hs
  rwa [sub_zero] at h

/-- A function with a derivative bounded by `c s^n` on `[0, 1]`. -/
theorem norm_sub_zero_le_of_norm_derivWithin_le_pow {f f' : ℝ → 𝒜} {c : ℝ} {n : ℕ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f' s‖ ≤ c * s ^ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖f s - f 0‖ ≤ c * (s ^ (n + 1) / (n + 1)) := by
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ c * (s ^ (n + 1) / (n + 1))) (c * s ^ n) s :=
    fun s ↦ by
      refine (((hasDerivAt_pow (n + 1) s).div_const ((n : ℝ) + 1)).const_mul c).congr_deriv ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun s ↦ f s - f 0) (B := fun s ↦ c * (s ^ (n + 1) / (n + 1))) (B' := fun s ↦ c * s ^ n)
    (fun t ht ↦ ((hf t ht).sub_const _).continuousWithinAt)
    (fun t ht ↦ ((hf t (Ico_subset_Icc_self ht)).sub_const _).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by simp) hB (fun t ht ↦ hb t (Ico_subset_Icc_self ht)) hs

theorem exists_norm_le_of_continuousOn_Icc (hK : ContinuousOn K (Icc 0 1)) :
    ∃ c : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) 1, ‖K s‖ ≤ c := by
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  exact ⟨c.toNNReal, fun s hs ↦ (hc s hs).trans (Real.le_coe_toNNReal c)⟩

/-- **Existence of the propagator** of a continuous generator. -/
theorem exists_isPropagator (hK : ContinuousOn K (Icc 0 1)) : ∃ U, IsPropagator K U := by
  obtain ⟨c, hc⟩ := exists_norm_le_of_continuousOn_Icc hK
  -- the generator continued by its values at the end points
  set L : ℝ → 𝒜 := fun s ↦ K (projIcc 0 1 zero_le_one s) with hL
  have hLc : Continuous L :=
    (continuousOn_iff_continuous_domRestrict.1 hK).comp continuous_projIcc
  have hLn : ∀ s, ‖L s‖ ≤ c := fun s ↦ hc _ (projIcc 0 1 zero_le_one s).property
  obtain ⟨U, h0, hU⟩ := LGT.exists_forall_hasDerivAt_of_lipschitzWith
    (f := fun s x ↦ Complex.I • (L s * x)) (K := c)
    (fun s ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← mul_sub, norm_smul, Complex.norm_I, one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hLn s) (norm_nonneg _)))
    (fun x ↦ by fun_prop) 0 1
  refine ⟨U, h0, fun s hs ↦ (hU s).hasDerivWithinAt.congr_deriv ?_⟩
  rw [hL]
  simp only [projIcc_of_mem zero_le_one hs]

namespace IsPropagator

theorem continuousOn (h : IsPropagator K U) : ContinuousOn U (Icc 0 1) :=
  fun s hs ↦ (h.hasDerivWithinAt s hs).continuousWithinAt

/-- **Everything that commutes with the generator commutes with the propagator.** -/
theorem commute (h : IsPropagator K U) (hK : ContinuousOn K (Icc 0 1)) {B : 𝒜}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, Commute B (K s)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Commute B (U s) := by
  obtain ⟨c, hc⟩ := exists_norm_le_of_continuousOn_Icc hK
  refine sub_eq_zero.1 (eq_zero_of_norm_derivWithin_le (f := fun s ↦ B * U s - U s * B)
    (f' := fun s ↦ Complex.I • (K s * (B * U s - U s * B))) (c := c) (by simp [h.zero])
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs)
  · refine (((h.hasDerivWithinAt t ht).const_mul B).sub
      ((h.hasDerivWithinAt t ht).mul_const B)).congr_deriv ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, ← mul_assoc, (hB t ht).eq, mul_assoc,
      mul_assoc]
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _))

theorem hasDerivWithinAt_star (h : IsPropagator K U)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K s)) {s : ℝ} (hsI : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ star (U s)) (-(Complex.I • (star (U s) * K s))) (Icc 0 1) s := by
  refine (h.hasDerivWithinAt s hsI).star.congr_deriv ?_
  rw [star_smul, star_mul, (hs s hsI).star_eq, Complex.star_def, Complex.conj_I, neg_smul]

/-- **The propagator of a self-adjoint generator is unitary.** -/
theorem mem_unitary (h : IsPropagator K U) (hK : ContinuousOn K (Icc 0 1))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K s)) {s : ℝ} (hsI : s ∈ Icc (0 : ℝ) 1) :
    U s ∈ unitary 𝒜 := by
  obtain ⟨c, hc⟩ := exists_norm_le_of_continuousOn_Icc hK
  rw [Unitary.mem_iff]
  constructor
  · refine sub_eq_zero.1 (eq_zero_of_norm_derivWithin_le (f := fun s ↦ star (U s) * U s - 1)
      (f' := fun _ ↦ 0) (c := 0) (by simp [h.zero]) (fun t ht ↦ ?_) (fun t _ ↦ by simp) hsI)
    refine (((h.hasDerivWithinAt_star hs ht).mul (h.hasDerivWithinAt t ht)).sub_const
      1).congr_deriv ?_
    rw [neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_add_cancel]
  · refine sub_eq_zero.1 (eq_zero_of_norm_derivWithin_le (f := fun s ↦ U s * star (U s) - 1)
      (f' := fun s ↦ Complex.I • (K s * (U s * star (U s) - 1) - (U s * star (U s) - 1) * K s))
      (c := c + c) (by simp [h.zero]) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hsI)
    · refine (((h.hasDerivWithinAt t ht).mul (h.hasDerivWithinAt_star hs ht)).sub_const
        1).congr_deriv ?_
      rw [smul_mul_assoc, mul_neg, mul_smul_comm, ← sub_eq_add_neg, ← smul_sub]
      congr 1
      noncomm_ring
    · rw [norm_smul, Complex.norm_I, one_mul, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _))) ?_)
      rw [mul_comm (c : ℝ)]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hc t ht) (norm_nonneg _))

/-- **The dependence of the propagator on the generator**: if `‖K(s) - K'(s)‖ ≤ c` on `[0, 1]`, then
`‖U(s) - U'(s)‖ ≤ c s`. -/
theorem norm_sub_le (h : IsPropagator K U) (h' : IsPropagator K' U')
    (hK : ContinuousOn K (Icc 0 1)) (hK' : ContinuousOn K' (Icc 0 1))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K s))
    (hs' : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K' s))
    {c : ℝ} (hc : ∀ s ∈ Icc (0 : ℝ) 1, ‖K s - K' s‖ ≤ c) {s : ℝ} (hsI : s ∈ Icc (0 : ℝ) 1) :
    ‖U s - U' s‖ ≤ c * s := by
  have h1 := norm_sub_zero_le_of_norm_derivWithin_le (f := fun s ↦ star (U' s) * U s)
    (f' := fun s ↦ Complex.I • (star (U' s) * (K s - K' s) * U s)) (c := c) (fun t ht ↦ by
      refine ((h'.hasDerivWithinAt_star hs' ht).mul (h.hasDerivWithinAt t ht)).congr_deriv ?_
      rw [neg_mul, smul_mul_assoc, mul_smul_comm, neg_add_eq_sub, ← smul_sub]
      congr 1
      noncomm_ring) (fun t ht ↦ by
      rw [norm_smul, Complex.norm_I, one_mul,
        CStarRing.norm_mul_mem_unitary _ (h.mem_unitary hK hs ht),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (h'.mem_unitary hK' hs' ht))]
      exact hc t ht) hsI
  have h2 := h'.mem_unitary hK' hs' hsI
  rw [h.zero, h'.zero, star_one, one_mul, ← CStarRing.norm_mem_unitary_mul _ h2, mul_sub,
    ← mul_assoc, Unitary.mul_star_self_of_mem h2, one_mul, mul_one] at h1
  exact h1

/-- **The propagator is unique.** -/
theorem eqOn (h : IsPropagator K U) (h' : IsPropagator K U') (hK : ContinuousOn K (Icc 0 1)) :
    EqOn U U' (Icc 0 1) := fun s hs ↦ by
  obtain ⟨c, hc⟩ := exists_norm_le_of_continuousOn_Icc hK
  refine sub_eq_zero.1 (eq_zero_of_norm_derivWithin_le (f := fun s ↦ U s - U' s)
    (f' := fun s ↦ Complex.I • (K s * (U s - U' s))) (c := c) (by simp [h.zero, h'.zero])
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs)
  · refine ((h.hasDerivWithinAt t ht).sub (h'.hasDerivWithinAt t ht)).congr_deriv ?_
    rw [← smul_sub, mul_sub]
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _))

/-! ### The propagator in a closed subalgebra -/

variable {T : Subalgebra ℂ 𝒜}

/-- **The propagator of a generator with values in a closed subalgebra** has its values in the
subalgebra. -/
theorem mem_of_isClosed (h : IsPropagator K U) (hT : IsClosed (T : Set 𝒜))
    (hK : ContinuousOn K (Icc 0 1)) (hKT : ∀ s ∈ Icc (0 : ℝ) 1, K s ∈ T) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : U s ∈ T := by
  obtain ⟨c, hc⟩ := exists_norm_le_of_continuousOn_Icc hK
  have : IsClosed (T.toSubmodule : Set 𝒜) := hT
  let p : 𝒜 →L[ℂ] 𝒜 ⧸ T.toSubmodule := T.toSubmodule.mkQL
  have hp : ∀ A, p A = 0 ↔ A ∈ T := fun A ↦ Submodule.Quotient.mk_eq_zero _
  have hpn : ∀ A ∈ T, ∀ B, ‖p (A * B)‖ ≤ ‖A‖ * ‖p B‖ := fun A hA B ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨B', hB', hB'n⟩ := Submodule.Quotient.norm_mk_lt (S := T.toSubmodule) (p B)
      (ε := ε / (‖A‖ + 1)) (by positivity)
    have h1 : B - B' ∈ T := (Submodule.Quotient.eq T.toSubmodule).1 hB'.symm
    have h2 : p (A * B) = p (A * B') := by
      rw [← sub_eq_zero, ← map_sub, hp, ← mul_sub]
      exact T.mul_mem hA h1
    rw [h2]
    calc ‖p (A * B')‖ ≤ ‖A * B'‖ := Submodule.Quotient.norm_mk_le _ _
      _ ≤ ‖A‖ * (‖p B‖ + ε / (‖A‖ + 1)) := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hB'n.le (norm_nonneg _))
      _ = ‖A‖ * ‖p B‖ + ‖A‖ / (‖A‖ + 1) * ε := by ring
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_of_le_one_left hε.le ?_)
          rw [div_le_one (by positivity)]
          linarith
  refine (hp _).1 (eq_zero_of_norm_derivWithin_le (f := fun s ↦ p (U s))
    (f' := fun s ↦ p (Complex.I • (K s * U s))) (c := c) ?_ (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs)
  · rw [h.zero, hp]
    exact T.one_mem
  · exact (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt t ht)
  · rw [map_smul, norm_smul, Complex.norm_I, one_mul]
    exact (hpn _ (hKT t ht) _).trans (mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _))

end IsPropagator

/-! ### The time-ordered exponential -/

open Classical in
/-- **The time-ordered exponential** of a generator `K` that is continuous on `[0, 1]`: its
propagator. -/
def timeOrderedExp (K : ℝ → 𝒜) : ℝ → 𝒜 :=
  if h : ∃ U, IsPropagator K U then h.choose else 1

theorem isPropagator_timeOrderedExp (hK : ContinuousOn K (Icc 0 1)) :
    IsPropagator K (timeOrderedExp K) := by
  have h := exists_isPropagator hK
  rw [timeOrderedExp, dite_eq_left h]
  exact h.choose_spec

end ManyBody
