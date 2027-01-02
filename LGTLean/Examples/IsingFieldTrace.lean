/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTraceBounds
import LGTLean.Net.FieldResponse

/-!
# The quantum Ising model in a field that couples to the order parameter

For `H - h S`, `S = Σ_p σ_p`, the trace is the limit of the partition functions of the classical
model in a field (`LGT.Ising.tendsto_stepField`). The classical partition function in a field `x` is
at least `1 + x²/2 Σ_{u, v} ⟨σ_u σ_v⟩` times that without a field
(`LGT.Ising.one_add_mul_le_fieldSum`). So if the correlations of one spin on `(ℤ/l)² × ℤ/N` with all
others sum up to at least `(m + 1) χ`, for infinitely many time steps `1/(m + 1)`, then
`(1 + T h² l² χ/2) tr e^{-T H} ≤ tr e^{-T (H - h S)}`
(`LGT.Ising.one_add_mul_trace_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open LGT.GroupElement (sgn)
open Finset Matrix Filter LGT.FieldResponse
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l N : ℕ} [NeZero l] [NeZero N]

/-! ### The classical model -/

/-- The partition function in a field. -/
def fieldSum (l N : ℕ) [NeZero l] [NeZero N] (w K x : ℝ) : ℝ :=
  ∑ σ : Box (sides l N) → ℤˣ, Ising.weight (bsrc (sides l N)) (bdst (sides l N))
    (dirCoupling (sides l N) (spaceTime (Real.tanh K) w)) σ * Real.exp (x * ∑ v, spin {v} σ)

/-- The sum of the correlations of one spin with all others. -/
def susceptibility (l N : ℕ) [NeZero l] [NeZero N] (w K : ℝ) (u : Box (sides l N)) : ℝ :=
  ∑ v, mean (bsrc (sides l N)) (bdst (sides l N))
    (dirCoupling (sides l N) (spaceTime (Real.tanh K) w)) fun σ ↦ spin {u} σ * spin {v} σ

theorem susceptibility_eq (w K : ℝ) (u u' : Box (sides l N)) :
    susceptibility l N w K u = susceptibility l N w K u' := by
  rw [susceptibility, susceptibility, ← Equiv.sum_comp (Equiv.addRight (u - u'))]
  refine sum_congr rfl fun v _ ↦ ?_
  have h1 := mean_box_add (spaceTime (Real.tanh K) w) u' v (u - u')
  rw [add_sub_cancel] at h1
  exact h1

theorem one_add_sq_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h1 : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (y / 2)
    have h3 := Real.cosh_sq (y / 2)
    rw [mul_div_cancel₀ y two_ne_zero] at h2
    linarith
  have h2 : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rw [sq_le_sq]
    rcases le_total 0 (y / 2) with h | h
    · rw [abs_of_nonneg h]
      exact (Real.self_le_sinh_iff.2 h).trans (le_abs_self _)
    · rw [abs_of_nonpos h, ← abs_neg, ← Real.sinh_neg]
      exact (Real.self_le_sinh_iff.2 (by linarith)).trans (le_abs_self _)
  rw [h1]
  linarith

/-- **The partition function in a field** is bounded below by the correlations. -/
theorem one_add_mul_le_fieldSum {w K : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hK : 0 ≤ K) (x : ℝ)
    (u : Box (sides l N)) : (1 + x ^ 2 / 2 * (l ^ 2 * N * susceptibility l N w K u)) *
      circleSum l N w K ≤ fieldSum l N w K x := by
  classical
  set W := Ising.weight (bsrc (sides l N)) (bdst (sides l N))
    (dirCoupling (sides l N) (spaceTime (Real.tanh K) w)) with hW
  have hW0 : ∀ σ, 0 ≤ W σ := weight_nonneg
    (fun e : Box (sides l N) × _ ↦ (spaceTime_mem hw hw1 hK e.2).1)
    (fun e : Box (sides l N) × _ ↦ (spaceTime_mem hw hw1 hK e.2).2.le)
  have hZ : 0 < ∑ σ, W σ := circleSum_pos hw hK
  -- the flip of all spins
  have hflip : ∀ v (σ : Box (sides l N) → ℤˣ), spin {v} (-σ) = -spin {v} σ := fun v σ ↦ by
    simp [spin]
  have hWflip : ∀ σ, W (-σ) = W σ := fun σ ↦ by
    simp only [hW, Ising.weight, coupledWeight, ← spin_mul_spin, hflip, neg_mul_neg]
  have h1 : fieldSum l N w K x = ∑ σ, W σ * Real.cosh (x * ∑ v, spin {v} σ) := by
    have h2 : fieldSum l N w K x = ∑ σ, W σ * Real.exp (-(x * ∑ v, spin {v} σ)) := by
      rw [fieldSum, ← Equiv.sum_comp (Equiv.neg (Box (sides l N) → ℤˣ))]
      refine sum_congr rfl fun σ _ ↦ ?_
      change W (-σ) * Real.exp (x * ∑ v, spin {v} (-σ)) = _
      rw [hWflip]
      simp only [hflip, sum_neg_distrib, mul_neg]
    have h3 : ∑ σ, W σ * Real.cosh (x * ∑ v, spin {v} σ) =
        (fieldSum l N w K x + fieldSum l N w K x) / 2 := by
      nth_rw 1 [h2]
      rw [fieldSum, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [Real.cosh_eq]
      ring
    rw [h3]
    ring
  have h4 : ∑ σ, W σ * (∑ v, spin {v} σ) ^ 2 =
      (l ^ 2 * N * susceptibility l N w K u) * ∑ σ, W σ := by
    have h5 : ∀ v v', ∑ σ, W σ * (spin {v} σ * spin {v'} σ) =
        mean (bsrc (sides l N)) (bdst (sides l N)) (dirCoupling (sides l N)
          (spaceTime (Real.tanh K) w)) (fun σ ↦ spin {v} σ * spin {v'} σ) * ∑ σ, W σ :=
      fun v v' ↦ by
        rw [mean, coupledMean]
        change _ = (∑ σ, _ * W σ) / (∑ σ, W σ) * _
        rw [div_mul_cancel₀ _ hZ.ne']
        exact sum_congr rfl fun σ _ ↦ mul_comm _ _
    have h6 : ∑ σ, W σ * (∑ v, spin {v} σ) ^ 2 =
        ∑ v, ∑ v', ∑ σ, W σ * (spin {v} σ * spin {v'} σ) := by
      have h7 : ∀ σ : Box (sides l N) → ℤˣ, (∑ v, spin {v} σ) ^ 2 =
          ∑ v, ∑ v', spin {v} σ * spin {v'} σ := fun σ ↦ by rw [sq, sum_mul_sum]
      simp only [h7, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ ↦ sum_comm
    rw [h6]
    simp only [h5, ← sum_mul]
    congr 1
    have h7 : ∀ v, ∑ v', mean (bsrc (sides l N)) (bdst (sides l N)) (dirCoupling (sides l N)
        (spaceTime (Real.tanh K) w)) (fun σ ↦ spin {v} σ * spin {v'} σ) =
          susceptibility l N w K u := fun v ↦ susceptibility_eq w K v u
    rw [sum_congr rfl fun v _ ↦ h7 v, sum_const, card_univ, card_box_sides, nsmul_eq_mul]
    push_cast
    ring
  rw [h1]
  calc _ = ∑ σ, W σ * (1 + (x * ∑ v, spin {v} σ) ^ 2 / 2) := by
        change _ * ∑ σ, W σ = _
        simp only [mul_add, mul_one, sum_add_distrib, mul_pow]
        have h5 : ∀ σ, W σ * (x ^ 2 * (∑ v, spin {v} σ) ^ 2 / 2) =
            x ^ 2 / 2 * (W σ * (∑ v, spin {v} σ) ^ 2) := fun σ ↦ by ring
        simp only [h5, ← mul_sum, h4]
        ring
    _ ≤ _ := sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (one_add_sq_le_cosh _) (hW0 σ)

/-! ### The trace in a field -/

/-- The sum of the spins. -/
def spinTotal (U : (Fin 2 → ZMod l) → ℤ₂) : ℝ := ∑ p, sgn (U p)

theorem smul_addField_twistedMatrix (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b h u : ℝ) :
    u • addField (twistedMatrix J κ b) spinTotal h =
      GroupFold.realEnergy (ClassHeat.laplace (cyclicWeight 2)) (u * b)
        fun U ↦ isingPotential J (u * κ) U + u * h * spinTotal U := by
  rw [addField, smul_add, smul_twistedMatrix]
  ext U U'
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, twistedMatrix]
  simp only [GroupFold.realEnergy, of_apply, smul_eq_mul, diagonal_apply]
  split_ifs <;> ring

/-- **One circle in time in a field.** -/
theorem trotterTrace_field_eq (κ b y : ℝ) (n : ℕ) :
    GroupFold.trotterTrace (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
      (ClassHeat.laplace (cyclicWeight 2)) b
        (fun U ↦ isingPotential (fun _ ↦ 1) κ U + y * spinTotal U) n 1 (fun _ ↦ 1) =
        ((stepFactor l (((n + 1 : ℕ) : ℝ)⁻¹ * κ) ^ (n + 1) * fieldSum l (n + 1)
          (Real.exp (-(2 * (((n + 1 : ℕ) : ℝ)⁻¹ * b)))) (((n + 1 : ℕ) : ℝ)⁻¹ * κ)
            (((n + 1 : ℕ) : ℝ)⁻¹ * y) : ℝ) : ℂ) := by
  rw [GroupFold.trotterTrace_eq_sum]
  generalize ((n + 1 : ℕ) : ℝ)⁻¹ = t
  rw [fieldSum, mul_sum, Complex.ofReal_sum]
  refine Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ ?_
  rw [one_mul, ← Complex.ofReal_mul]
  congr 1
  have hS : ∑ i : Fin (n + 1), spinTotal (fun e ↦ ω e i) = ∑ v, spin {v} (pathSpins n ω) := by
    rw [← Equiv.sum_comp (columnEquiv l (n + 1)), Fintype.sum_prod_type, sum_comm]
    simp only [spinTotal]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [spin, prod_singleton]
    rfl
  have h2 : Real.exp (t * ∑ i, (isingPotential (fun _ ↦ 1) κ (fun e ↦ ω e i) +
      y * spinTotal fun e ↦ ω e i)) =
      (∏ z : ZMod (n + 1), ∏ e : (Fin 2 → ZMod l) × Fin 2,
        Real.exp (-(t * κ)) * Real.cosh (t * κ) *
          (1 + sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) * Real.tanh (t * κ) *
            pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z))) *
              Real.exp (t * y * ∑ v, spin {v} (pathSpins n ω)) := by
    rw [sum_add_distrib, ← mul_sum, hS, mul_add, Real.exp_add, ← mul_assoc]
    congr 1
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun z _ ↦ exp_isingPotential (fun _ ↦ 1) κ t n ω z
  have h3 : ∏ p, GroupFold.pathWeight (ClassHeat.laplace (cyclicWeight 2)) (t * b) n
      ((1 : Unit → ℤ₂) ()) ((1 : Unit → ℤ₂) ()) (ω p) = ∏ p, ∏ z : ZMod (n + 1),
        (1 + Real.exp (-(2 * (t * b))) * pairValue n ω (p, z) (p, z + 1)) * (1 / 2) :=
    prod_congr rfl fun p _ ↦ pathWeight_eq n (t * b) ω p
  have h4 := coupledWeight_pathSpins (l := l) (fun _ ↦ 1) (Real.exp (-(2 * (t * b)))) (t * κ) n ω
  have h5 : (fun e ↦ sgnR (spaceSign (l := l) (n + 1) (fun _ ↦ 1) e) *
      dirCoupling (sides l (n + 1)) (spaceTime (Real.tanh (t * κ)) (Real.exp (-(2 * (t * b))))) e) =
        dirCoupling (sides l (n + 1))
          (spaceTime (Real.tanh (t * κ)) (Real.exp (-(2 * (t * b))))) := by
    funext ⟨v, i⟩
    rcases i with - | i <;> simp [spaceSign, sgnR]
  rw [h5] at h4
  rw [h3, h2, Ising.weight, h4]
  simp only [prod_mul_distrib, prod_const, card_univ, ZMod.card, stepFactor, mul_pow]
  ring

theorem tendsto_field (κ b h u : ℝ) :
    Tendsto (fun n : ℕ ↦ stepFactor l (((n + 1 : ℕ) : ℝ)⁻¹ * (u * κ)) ^ (n + 1) *
      fieldSum l (n + 1) (Real.exp (-(2 * (((n + 1 : ℕ) : ℝ)⁻¹ * (u * b)))))
        (((n + 1 : ℕ) : ℝ)⁻¹ * (u * κ)) (((n + 1 : ℕ) : ℝ)⁻¹ * (u * h))) atTop
          (𝓝 (NormedSpace.exp (u • addField (twistedMatrix (l := l) (fun _ ↦ 1) κ b)
            spinTotal h)).trace) := by
  have h1 := GroupFold.tendsto_trotter_trace (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
    (ClassHeat.laplace (cyclicWeight 2)) (u * b)
      (fun U ↦ isingPotential (fun _ ↦ 1) (u * κ) U + u * h * spinTotal U) 1 fun _ ↦ 1
  simp only [trotterTrace_field_eq] at h1
  have h2 : Matrix.trace (diagonal (fun _ ↦ (1 : ℂ)) * NormedSpace.exp (GroupFold.energy
      (ClassHeat.laplace (cyclicWeight 2)) (u * b)
        fun U : (Fin 2 → ZMod l) → ℤ₂ ↦
          isingPotential (fun _ ↦ 1) (u * κ) U + u * h * spinTotal U) *
        GroupFold.pull (GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ()) 1)) =
          (((NormedSpace.exp (u • addField (twistedMatrix (l := l) (fun _ ↦ 1) κ b)
            spinTotal h)).trace : ℝ) : ℂ) := by
    have h3 : GroupFold.pull (GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
        (1 : Unit → ℤ₂)) = 1 := by
      ext U U'
      have h4 : GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ()) (1 : Unit → ℤ₂) U = U := by
        funext e
        simp [GroupFold.act]
      rw [GroupFold.pull, of_apply, h4, Matrix.one_apply]
    rw [h3, mul_one, diagonal_one, one_mul, GroupFold.energy_eq_map, exp_map_ofReal,
      smul_addField_twistedMatrix, trace, trace, Complex.ofReal_sum]
    rfl
  rw [h2] at h1
  exact (Complex.continuous_re.tendsto _).comp h1

/-- The approximations at the integral time `T`. -/
def stepField (l : ℕ) [NeZero l] (a b h : ℝ) (T : ℕ) [NeZero T] (m : ℕ) : ℝ :=
  stepFactor l (a / (m + 1)) ^ (T * (m + 1)) *
    fieldSum l (T * (m + 1)) (stepTime b m) (a / (m + 1)) (h / (m + 1))

theorem tendsto_stepField (a b h : ℝ) (T : ℕ) [NeZero T] :
    Tendsto (stepField l a b h T) atTop (𝓝 (NormedSpace.exp ((T : ℝ) •
      addField (twistedMatrix (l := l) (fun _ ↦ 1) a b) spinTotal h)).trace) := by
  have hT : 1 ≤ T := NeZero.one_le
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have h1 : Tendsto (fun m : ℕ ↦ T * (m + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by
      have : 1 * (m + 1) ≤ T * (m + 1) := Nat.mul_le_mul_right _ hT
      change m ≤ _
      omega) tendsto_id
  refine ((tendsto_field a b h T).comp h1).congr fun m ↦ ?_
  have key : ∀ (N : ℕ) [NeZero N], N = T * (m + 1) →
      stepFactor l ((N : ℝ)⁻¹ * (T * a)) ^ N * fieldSum l N
        (Real.exp (-(2 * ((N : ℝ)⁻¹ * (T * b))))) ((N : ℝ)⁻¹ * (T * a)) ((N : ℝ)⁻¹ * (T * h)) =
          stepField l a b h T m := by
    intro N _ hN
    subst hN
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ∀ x : ℝ, ((T * (m + 1) : ℕ) : ℝ)⁻¹ * (T * x) = x / (m + 1) := fun x ↦ by
      push_cast
      field_simp
    rw [h2, h2, h2, stepField, stepTime]
  refine key (T * (m + 1) - 1 + 1) ?_
  have : 1 * 1 ≤ T * (m + 1) := Nat.mul_le_mul hT (by omega)
  omega

/-- **The trace in a field** is bounded below by the correlations. -/
theorem one_add_mul_trace_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (T : ℕ) [NeZero T] {χ : ℝ}
    (hχ : ∃ᶠ m : ℕ in atTop, ∃ u, (m + 1) * χ ≤
      susceptibility l (T * (m + 1)) (stepTime b m) (a / (m + 1)) u) (h : ℝ) :
    (1 + T * h ^ 2 * (l ^ 2 * χ / 2)) *
      (NormedSpace.exp ((T : ℝ) • twistedMatrix (l := l) (fun _ ↦ 1) a b)).trace ≤
        (NormedSpace.exp ((T : ℝ) •
          addField (twistedMatrix (l := l) (fun _ ↦ 1) a b) spinTotal h)).trace := by
  refine le_of_tendsto_of_tendsto_of_frequently
    ((tendsto_stepTrace (l := l) (fun _ ↦ 1) a b T).const_mul _) (tendsto_stepField a b h T)
      (hχ.mono fun m ⟨u, hu⟩ ↦ ?_)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h1 := one_add_mul_le_fieldSum (stepTime_pos b m).le (stepTime_lt_one hb m)
    (by positivity : 0 ≤ a / ((m : ℝ) + 1)) (h / (m + 1)) u
  have hA := pow_pos (stepFactor_pos (l := l) (a / ((m : ℝ) + 1))) (T * (m + 1))
  have hZ := circleSum_pos (l := l) (N := T * (m + 1)) (stepTime_pos b m).le
    (by positivity : 0 ≤ a / ((m : ℝ) + 1))
  have h2 : 1 + T * h ^ 2 * (l ^ 2 * χ / 2) ≤ 1 + (h / (m + 1)) ^ 2 / 2 *
      (l ^ 2 * (T * (m + 1) : ℕ) *
        susceptibility l (T * (m + 1)) (stepTime b m) (a / (m + 1)) u) := by
    have h3 := mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ (h / ((m : ℝ) + 1)) ^ 2 / 2 * (l ^ 2 * (T * (m + 1) : ℕ)))
    have h4 : (h / ((m : ℝ) + 1)) ^ 2 / 2 * (l ^ 2 * (T * (m + 1) : ℕ)) * ((m + 1) * χ) =
        T * h ^ 2 * (l ^ 2 * χ / 2) := by
      push_cast
      field_simp
    rw [h4] at h3
    linarith
  have h5 := (mul_le_mul_of_nonneg_right h2 hZ.le).trans h1
  have h6 := mul_le_mul_of_nonneg_left h5 hA.le
  rw [stepTrace, stepField, signedCircleSum_one]
  refine le_trans (le_of_eq ?_) h6
  ring

end LGT.Ising

end
