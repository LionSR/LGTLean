/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusSeam

/-!
# Traces of the quantum Ising model with antiperiodic boundary conditions

`H_s = a Σ_e (1 - J_e σ_e σ_e') + b Σ_p (1 - F_p)` on the torus `(ℤ/l)²`, `J` the signs of
antiperiodic boundary conditions in the directions `μ` with `s_μ = -1`. If the finite criterion for
the decay of the correlations holds at `(a, b)` (`LGT.GroupElement.HasFiniteCriterion`), there are
constants such that for all large `l` and `T`

* `(tr e^{-T H_1})^q ≤ e^{q δ} tr e^{-q T H_1}`, `δ = l² (e^{-2bT} + 2 a T 2^{-n})`, `n` the
  integral part of `T/(2 (R + 2))` (`LGT.Ising.exists_twistedTrace_pow_le`);
* `e^{-C l κ^{d-1} T} tr e^{-T H_1} ≤ tr e^{-T H_s}` if `2 (d + 1) ≤ l`, `κ < 1`
  (`LGT.Ising.exists_le_twistedTrace`).

Always `tr e^{-T H_s} ≤ tr e^{-T H_1}` (`LGT.Ising.twistedTrace_le`).

*Proof.* The limits of the bounds for the classical model (`LGT.Ising.circleSum_pow_le`,
`LGT.Ising.exp_mul_le_torusSeam`) for infinitely many small time steps.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

variable {l : ℕ} [NeZero l]

/-- The coupling in time with the step `1/(m + 1)`. -/
def stepTime (b : ℝ) (m : ℕ) : ℝ := Real.exp (-(2 * (b / (m + 1))))

theorem stepTime_pos (b : ℝ) (m : ℕ) : 0 < stepTime b m := Real.exp_pos _

theorem stepTime_lt_one {b : ℝ} (hb : 0 < b) (m : ℕ) : stepTime b m < 1 :=
  Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))

theorem stepPlane_eq (a β : ℝ) (m : ℕ) : stepPlane a β m =
    spaceTime (Real.tanh (a / (m + 1))) (stepTime (-(2 * β)) m) := by
  have h1 : ∀ x : ℝ, Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    fun x ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp
  have h2 : ∀ x : ℝ, Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := fun x ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : ∀ x : ℝ, Real.exp x * Real.exp (-x) = 1 := fun x ↦ by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  funext i
  rcases i with - | i
  · change timeCoupling _ = Real.exp (-(2 * (-(2 * β) / (m + 1))))
    generalize -(2 * β) / ((m : ℝ) + 1) = x
    have p := Real.exp_pos x
    have q := Real.exp_pos (-x)
    rw [timeCoupling, h1, h2, div_eq_iff (by
      have : 1 + (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
        2 * Real.exp x / (Real.exp x + Real.exp (-x)) := by field_simp; ring
      rw [this]
      positivity)]
    field_simp
    linear_combination (-2 * Real.exp (-x)) * h3 x
  · change spaceCoupling _ = Real.tanh _
    generalize a / ((m : ℝ) + 1) = x
    have p := Real.exp_pos x
    have q := Real.exp_pos (-x)
    rw [spaceCoupling, h1, h2, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * Real.exp (-x)) * h3 x

/-- The approximations of the trace at the integral time `T`. -/
def stepTrace (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (T : ℕ) [NeZero T] (m : ℕ) : ℝ :=
  stepFactor l (a / (m + 1)) ^ (T * (m + 1)) *
    signedCircleSum l (T * (m + 1)) J (stepTime b m) (a / (m + 1))

theorem tendsto_stepTrace (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (T : ℕ) [NeZero T] :
    Tendsto (stepTrace J a b T) atTop (𝓝 (twistedTrace J a b T)) := by
  have hT : 1 ≤ T := NeZero.one_le
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have h1 : Tendsto (fun m : ℕ ↦ T * (m + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by
      have : 1 * (m + 1) ≤ T * (m + 1) := Nat.mul_le_mul_right _ hT
      change m ≤ _
      omega) tendsto_id
  refine ((tendsto_twistedTrace J a b T).comp h1).congr fun m ↦ ?_
  have key : ∀ (N : ℕ) [NeZero N], N = T * (m + 1) →
      stepFactor l ((N : ℝ)⁻¹ * (T * a)) ^ N * signedCircleSum l N J
        (Real.exp (-(2 * ((N : ℝ)⁻¹ * (T * b))))) ((N : ℝ)⁻¹ * (T * a)) = stepTrace J a b T m := by
    intro N _ hN
    subst hN
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ∀ x : ℝ, ((T * (m + 1) : ℕ) : ℝ)⁻¹ * (T * x) = x / (m + 1) := fun x ↦ by
      push_cast
      field_simp
    rw [h2, h2, stepTrace, stepTime]
  refine key (T * (m + 1) - 1 + 1) ?_
  have : 1 * 1 ≤ T * (m + 1) := Nat.mul_le_mul hT (by omega)
  omega

/-- **Reversed signs lower the trace.** -/
theorem twistedTrace_le (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (T : ℕ) [NeZero T] : twistedTrace J a b T ≤ twistedTrace (l := l) (fun _ ↦ 1) a b T := by
  refine le_of_tendsto_of_tendsto' (tendsto_stepTrace J a b T) (tendsto_stepTrace _ a b T)
    fun m ↦ ?_
  have hK : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (stepFactor_pos (l := l) _).le _)
  rw [signedCircleSum_one]
  exact sum_signed_coupledWeight_le
    (fun e : Box (sides l (T * (m + 1))) × Option (Fin 2) ↦ (spaceTime_mem
      (stepTime_pos b m).le (stepTime_lt_one hb m) hK e.2).1) _

/-- **One trace at a long time**, for the periodic model. -/
theorem exists_twistedTrace_pow_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : ∃ M R : ℕ, ∀ (l : ℕ) [NeZero l], M + 1 ≤ l →
      ∀ (T : ℕ) [NeZero T], R + 2 ≤ T → ∀ (q : ℕ) [NeZero q],
        twistedTrace (l := l) (fun _ ↦ 1) a (-(2 * β)) T ^ q ≤
          Real.exp (q * (l ^ 2 * (Real.exp (-(2 * (-(2 * β)) * T)) +
            2 * a * T * (1 / 2) ^ (T / (2 * (R + 2)))))) *
              twistedTrace (l := l) (fun _ ↦ 1) a (-(2 * β)) (q * T : ℕ) := by
  obtain ⟨M, R, hfreq⟩ := h
  have hb : 0 < -(2 * β) := by linarith
  refine ⟨M, R, fun l _ hl T _ hT q _ ↦ ?_⟩
  refine le_of_tendsto_of_tendsto_of_frequently
    ((tendsto_stepTrace (fun _ ↦ 1) a (-(2 * β)) T).pow q)
    ((tendsto_stepTrace (fun _ ↦ 1) a (-(2 * β)) (q * T)).const_mul _) (hfreq.mono fun m hm ↦ ?_)
  obtain ⟨S, hS, x₀, hx₀, hexit⟩ := hm
  rw [stepPlane_eq] at hexit
  have hK : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  set n := T / (2 * (R + 2)) with hn
  have hnT : n * (2 * (R + 2)) ≤ T := Nat.div_mul_le_self _ _
  have h1 := circleSum_pow_le (l := l) (N := T * (m + 1)) (N' := q * T * (m + 1))
    (M := sides (M + 1) ((R + 1) * (m + 1))) (stepTime_pos (-(2 * β)) m).le (stepTime_lt_one hb m)
    hK (q := q) (by ring) (Nat.pos_of_ne_zero (NeZero.ne q)) (fun i ↦ by
      rcases i with - | i
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact hl) hS hx₀ hexit n (by
        change 2 * (n * ((R + 1) * (m + 1) + 1)) ≤ T * (m + 1)
        have h2 : (R + 1) * (m + 1) + 1 ≤ (R + 2) * (m + 1) := by nlinarith
        calc _ ≤ 2 * (n * ((R + 2) * (m + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
          _ = n * (2 * (R + 2)) * (m + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hnT) (by nlinarith)
  have hw : stepTime (-(2 * β)) m ^ (T * (m + 1)) = Real.exp (-(2 * (-(2 * β)) * T)) := by
    rw [stepTime, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hNK : ((T * (m + 1) : ℕ) : ℝ) * (a / (m + 1)) = a * T := by
    push_cast
    field_simp
  have he : (q : ℝ) * (l ^ 2 * stepTime (-(2 * β)) m ^ (T * (m + 1)) +
      2 * l ^ 2 * (T * (m + 1) : ℕ) * (a / (m + 1)) * (1 / 2) ^ n) =
        q * (l ^ 2 * (Real.exp (-(2 * (-(2 * β)) * T)) + 2 * a * T * (1 / 2) ^ n)) := by
    rw [hw, mul_assoc (2 * (l : ℝ) ^ 2), hNK]
    ring
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left h1
    (pow_nonneg (stepFactor_pos (l := l) (a / ((m : ℝ) + 1))).le (q * T * (m + 1)))
  rw [stepTrace, stepTrace, signedCircleSum_one, signedCircleSum_one, mul_pow, ← pow_mul,
    show T * (m + 1) * q = q * T * (m + 1) by ring]
  refine h2.trans (le_of_eq ?_)
  ring

/-- The bound for the seam at one time step. -/
theorem exists_step_seam {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (M R : ℕ) :
    ∃ (c : ℝ) (m₀ : ℕ), 0 ≤ c ∧ ∀ m, m₀ ≤ m →
      (∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))), Disjoint S (walls _) ∧
        ∃ x₀ ∈ S, exitWeight _ (stepPlane a β m) S x₀ ≤ 1 / 2) →
      ∀ (l N : ℕ) [NeZero l] [NeZero N], M + 1 ≤ l → (R + 1) * (m + 1) ≤ N →
        ∀ d : ℕ, 1 ≤ d → 2 * (d + 1) ≤ l → ∀ s : Fin 2 → ℤˣ,
          Real.exp (-(4 * (l * N) * (c / (m + 1) * halfRate (M + 1) ^ (d - 1)))) *
            ∑ σ, Ising.weight (bsrc _) (bdst _) (dirCoupling (sides l N) (stepPlane a β m)) σ ≤
          ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
            (fun e ↦ sgnR (spaceSign N (torusSign s) e) *
              dirCoupling (sides l N) (stepPlane a β m) e) σ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := 2 * a * Real.exp (2 * a) with hA
  have hA0 : 0 ≤ A := by positivity
  set Q : ℝ := 2 / (1 - halfRate (M + 1)) with hQ
  have hκ1 := halfRate_lt_one (M + 1)
  have hQ0 : 0 ≤ Q := div_nonneg zero_le_two (by linarith)
  set B : ℝ := 2 + 12 / Real.log 2 * (R + 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set c : ℝ := 24 * A ^ 2 * B * Q ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, ⌈2 * c⌉₊, hc0, fun m hm hS l N _ _ hMl hRN d hd1 hd s ↦ ?_⟩
  obtain ⟨S, hS, x₀, hx₀, hexit⟩ := hS
  have hk : (0 : ℝ) < m + 1 := by positivity
  set t := stepPlane a β m with ht
  have ht0 := stepPlane_nonneg ha hβ.le m
  have ht1 := stepPlane_lt_one (a := a) hβ m
  set κ : Option (Fin 2) → ℝ := fun i ↦ halfRate (sides (M + 1) ((R + 1) * (m + 1)) i) with hκ
  have hdec : ∀ y z : Box (sides l N), mean (bsrc _) (bdst _) (dirCoupling (sides l N) t)
      (pairSpin y z) ≤ 2 * ∏ i, (κ i ^ torusDist (y i) (z i)) ^ 2 := fun y z ↦ by
    have h1 := pair_le_prod (L := sides l N) ht0 (fun i ↦ (ht1 i).le) (fun i ↦ by
      rcases i with - | i
      · exact hRN
      · exact hMl) hS hx₀ hexit y z
    have h2 : (fun σ : Box (sides l N) → ℤˣ ↦ spin {y} σ * spin {z} σ) = pairSpin y z :=
      funext fun σ ↦ by simp [spin, pairSpin]
    rw [h2] at h1
    refine h1.trans_eq (congrArg _ (prod_congr rfl fun i _ ↦ ?_))
    rw [← pow_mul, mul_comm (torusDist _ _) 2, pow_mul, hκ, halfRate_sq]
  have hnone : 2 / (1 - κ none) ≤ B * (m + 1) := by
    refine (two_div_le _).trans ?_
    change 2 + 12 / Real.log 2 * (((R + 1) * (m + 1) : ℕ) + 1 : ℝ) ≤ _
    have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : (0 : ℝ) ≤ 12 / Real.log 2 := by positivity
    have h3 : (((R + 1) * (m + 1) : ℕ) + 1 : ℝ) ≤ (R + 2) * (m + 1) := by
      push_cast
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    rw [hB]
    nlinarith
  have hprod : ∏ i, 2 / (1 - κ i) = 2 / (1 - κ none) * Q ^ 2 := by
    rw [Fintype.prod_option, Fin.prod_univ_two, sq]
    rfl
  have hX : A / (m + 1) * (2 * (A / (m + 1) * 2 * (6 * ∏ i, 2 / (1 - κ i)))) ≤ c / (m + 1) := by
    rw [hprod]
    have h4 := mul_le_mul_of_nonneg_right hnone (sq_nonneg Q)
    calc _ = 24 * (A / (m + 1)) ^ 2 * (2 / (1 - κ none) * Q ^ 2) := by ring
      _ ≤ 24 * (A / (m + 1)) ^ 2 * (B * (m + 1) * Q ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by
        rw [hc]
        field_simp
  have hX1 : c / ((m : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hk]
    have h1 : 2 * c ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hm)
    linarith
  exact exp_mul_le_torusSeam ht0 ht1 (A := A / (m + 1)) (C := 2) (κ := κ)
    (fun _ ↦ openWeight_step_le ha m) zero_le_two (fun i ↦ (Real.exp_pos _).le)
    (fun i ↦ halfRate_lt_one _) (fun _ ↦ le_rfl) hκ1.le hdec hd1 hd hX hX1 s

/-- **Antiperiodic boundary conditions cost an exponentially small energy.** -/
theorem exists_le_twistedTrace {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : ∃ (C : ℝ) (M R : ℕ), 0 ≤ C ∧
      ∀ (l : ℕ) [NeZero l], M + 1 ≤ l → ∀ (T : ℕ) [NeZero T], R + 1 ≤ T →
        ∀ d : ℕ, 1 ≤ d → 2 * (d + 1) ≤ l → ∀ s : Fin 2 → ℤˣ,
          Real.exp (-(C * l * halfRate (M + 1) ^ (d - 1) * T)) *
            twistedTrace (l := l) (fun _ ↦ 1) a (-(2 * β)) T ≤
              twistedTrace (l := l) (torusSign s) a (-(2 * β)) T := by
  obtain ⟨M, R, hfreq⟩ := h
  obtain ⟨c, m₀, hc, hstep⟩ := exists_step_seam ha hβ M R
  refine ⟨4 * c, M, R, by positivity, fun l _ hl T _ hT d hd1 hd s ↦ ?_⟩
  refine le_of_tendsto_of_tendsto_of_frequently
    ((tendsto_stepTrace (fun _ ↦ 1) a (-(2 * β)) T).const_mul _)
    (tendsto_stepTrace (torusSign s) a (-(2 * β)) T)
    ((hfreq.and_eventually (eventually_ge_atTop m₀)).mono fun m hm ↦ ?_)
  have h1 := hstep m hm.2 hm.1 l (T * (m + 1)) hl (Nat.mul_le_mul_right _ hT) d hd1 hd s
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have he : 4 * ((l : ℝ) * (T * (m + 1) : ℕ)) * (c / (m + 1) * halfRate (M + 1) ^ (d - 1)) =
      4 * c * l * halfRate (M + 1) ^ (d - 1) * T := by
    push_cast
    field_simp
  rw [he, stepPlane_eq] at h1
  have h2 := mul_le_mul_of_nonneg_left h1
    (pow_nonneg (stepFactor_pos (l := l) (a / ((m : ℝ) + 1))).le (T * (m + 1)))
  rw [stepTrace, stepTrace, signedCircleSum_one, mul_left_comm]
  exact h2

end LGT.Ising

end
