/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleTrace
import LGTLean.Net.PathTrace

/-!
# The trace of the quantum Ising model with signs

The quantum Ising model on the torus `(ℤ/l)²` with signs `J = ±1` of the couplings,

`H_J = κ Σ_e (1 - J_e σ_e σ_e') + b Σ_p (1 - F_p)`, `F_p` the flip of the spin at `p`,

as a matrix in the basis in which the couplings are diagonal (`LGT.Ising.twistedMatrix` is `-H_J`).
Its trace `tr e^{-u H_J}` is the limit of the partition functions of the classical Ising model on
`(ℤ/l)² × ℤ/N` with the couplings `J_e tanh(κ u/N)` in space and `e^{-2 b u/N}` in time
(`LGT.Ising.tendsto_twistedTrace`), with a factor `stepFactor ^ N` that depends on `u/N` only.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l N : ℕ} [NeZero l] [NeZero N]

/-- The columns in time and the time. -/
def columnEquiv (l N : ℕ) : (Fin 2 → ZMod l) × ZMod N ≃ Box (sides l N) where
  toFun q := fun
    | none => q.2
    | some μ => q.1 μ
  invFun v := (fun μ ↦ v (some μ), v none)
  left_inv _ := rfl
  right_inv v := by
    funext i
    rcases i with - | μ <;> rfl

theorem columnEquiv_add_time (p : Fin 2 → ZMod l) (z : ZMod N) :
    columnEquiv l N (p, z) + Pi.single none 1 = columnEquiv l N (p, z + 1) := by
  funext i
  rcases i with - | μ
  · rw [Pi.add_apply, Pi.single_eq_same]
    rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ), add_zero]
    rfl

theorem columnEquiv_add_space (p : Fin 2 → ZMod l) (z : ZMod N) (μ : Fin 2) :
    columnEquiv l N (p, z) + Pi.single (some μ) 1 = columnEquiv l N (p + Pi.single μ 1, z) := by
  funext i
  rcases i with - | j
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ).symm, add_zero]
    rfl
  · rw [Pi.add_apply]
    change _ = (p + Pi.single μ 1 : Fin 2 → ZMod l) j
    rw [Pi.add_apply]
    by_cases hj : j = μ
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · have hj' : (some j : Option (Fin 2)) ≠ some μ := fun h ↦ hj (Option.some_injective _ h)
      rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
      rfl

/-- The signs of the links in space, the same at all times. -/
def spaceSign (N : ℕ) (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) :
    Box (sides l N) × Option (Fin 2) → ℤˣ
  | (_, none) => 1
  | (v, some μ) => J (fun j ↦ v (some j), μ)

/-- The partition function with signs. -/
def signedCircleSum (l N : ℕ) [NeZero l] [NeZero N] (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ)
    (w K : ℝ) : ℝ :=
  ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc (sides l N) e} {bdst (sides l N) e})
    (fun e ↦ sgnR (spaceSign N J e) * dirCoupling (sides l N) (spaceTime (Real.tanh K) w) e) σ

theorem signedCircleSum_one (w K : ℝ) :
    signedCircleSum l N (fun _ ↦ 1) w K = circleSum l N w K := by
  have h1 : (fun e ↦ sgnR (spaceSign (l := l) N (fun _ ↦ 1) e) *
      dirCoupling (sides l N) (spaceTime (Real.tanh K) w) e) =
        dirCoupling (sides l N) (spaceTime (Real.tanh K) w) := by
    funext ⟨v, i⟩
    rcases i with - | i <;> simp [spaceSign, sgnR]
  rw [signedCircleSum, h1]
  rfl

/-! ### The matrix -/

/-- The sign of an element of `ℤ₂` as a real number. -/
def signR (g : ℤ₂) : ℝ := (((signEquiv g : ℤˣ) : ℤ) : ℝ)

/-- The couplings of the spins, with signs. -/
def isingPotential (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ : ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) : ℝ :=
  -(κ * ∑ e : (Fin 2 → ZMod l) × Fin 2,
    (1 - sgnR (J e) * (signR (U e.1) * signR (U (e.1 + Pi.single e.2 1)))))

/-- The matrix `-H_J`. -/
def twistedMatrix (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b : ℝ) :
    Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ :=
  GroupFold.realEnergy (ClassHeat.laplace (cyclicWeight 2)) b (isingPotential J κ)

/-- The trace `tr e^{-u H_J}`. -/
def twistedTrace (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b u : ℝ) : ℝ :=
  (NormedSpace.exp (u • twistedMatrix J κ b)).trace

theorem smul_twistedMatrix (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b u : ℝ) :
    u • twistedMatrix J κ b = twistedMatrix J (u * κ) (u * b) := by
  ext U U'
  rw [Matrix.smul_apply]
  simp only [twistedMatrix, GroupFold.realEnergy, of_apply, smul_eq_mul, isingPotential]
  split_ifs <;> ring

/-- The factor of one step in time. -/
def stepFactor (l : ℕ) [NeZero l] (K : ℝ) : ℝ :=
  (1 / 2) ^ Fintype.card (Fin 2 → ZMod l) *
    (Real.exp (-K) * Real.cosh K) ^ Fintype.card ((Fin 2 → ZMod l) × Fin 2)

theorem stepFactor_pos (K : ℝ) : 0 < stepFactor l K :=
  mul_pos (by positivity) (pow_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _)) _)

theorem exp_neg_mul_one_sub (K : ℝ) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    Real.exp (-(K * (1 - x))) = Real.exp (-K) * Real.cosh K * (1 + Real.tanh K * x) := by
  have hc := (Real.cosh_pos K).ne'
  have h1 : Real.cosh K * Real.tanh K = Real.sinh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h2 : Real.exp (-(K * (1 - x))) = Real.exp (-K) * Real.exp (K * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (K * x) = Real.cosh K + Real.sinh K * x := by
    rcases hx with rfl | rfl
    · rw [mul_one, mul_one, Real.cosh_add_sinh]
    · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  rw [h2, h3, ← h1]
  ring

theorem signR_eq (g : ℤ₂) : signR g = 1 ∨ signR g = -1 := by
  rcases Int.units_eq_one_or (signEquiv g) with h | h <;> simp [signR, h]

/-- The spins on the box of a path of configurations. -/
def pathSpins (n : ℕ) : ((Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) ≃ (Box (sides l (n + 1)) → ℤˣ) :=
  (Equiv.curry (Fin 2 → ZMod l) (ZMod (n + 1)) ℤ₂).symm.trans
    ((columnEquiv l (n + 1)).arrowCongr signEquiv)

theorem pathSpins_apply (n : ℕ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) (p : Fin 2 → ZMod l)
    (z : ZMod (n + 1)) : pathSpins n ω (columnEquiv l (n + 1) (p, z)) = signEquiv (ω p z) := rfl

/-- The product of two spins. -/
def pairValue (n : ℕ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂)
    (q q' : (Fin 2 → ZMod l) × ZMod (n + 1)) : ℝ :=
  signR (ω q.1 q.2) * signR (ω q'.1 q'.2)

theorem spin_pathSpins (n : ℕ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂)
    (q q' : (Fin 2 → ZMod l) × ZMod (n + 1)) :
    spin (symmDiff {columnEquiv l (n + 1) q} {columnEquiv l (n + 1) q'}) (pathSpins n ω) =
      pairValue n ω q q' := by
  rw [← spin_mul_spin, spin, spin, prod_singleton, prod_singleton]
  rfl

theorem weight_two (s : ℝ) (g g' : ℤ₂) :
    ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) s (g * g'⁻¹) =
      (1 + Real.exp (-(2 * s)) * (signR g * signR g')) * (1 / 2) := by
  have h3 : g'⁻¹ = g' := by
    revert g'
    decide
  rw [weight_cyclicWeight_two, h3, signEquiv_mul, signR, signR]
  push_cast
  ring

/-- The links in time. -/
theorem pathWeight_eq (n : ℕ) (s : ℝ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂)
    (p : Fin 2 → ZMod l) :
    GroupFold.pathWeight (ClassHeat.laplace (cyclicWeight 2)) s n 1 1 (ω p) =
      ∏ z : ZMod (n + 1), (1 + Real.exp (-(2 * s)) * pairValue n ω (p, z) (p, z + 1)) *
        (1 / 2) := by
  have h4 : ∀ z : Fin (n + 1), ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) s
      (ω p z * (ω p (z + 1))⁻¹) =
        (1 + Real.exp (-(2 * s)) * pairValue n ω (p, z) (p, (z + 1 : Fin (n + 1)))) * (1 / 2) :=
    fun z ↦ weight_two s _ _
  change _ = ∏ z : Fin (n + 1), _
  refine Eq.trans ?_ (prod_congr rfl fun z _ ↦ h4 z)
  rw [Fin.prod_univ_castSucc, GroupFold.pathWeight, Fin.last_add_one, one_mul, inv_one, mul_one]
  congr 1
  exact prod_congr rfl fun i _ ↦ by rw [Fin.coeSucc_eq_succ]

/-- The links in space at one time. -/
theorem exp_isingPotential (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ t : ℝ) (n : ℕ)
    (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) (z : ZMod (n + 1)) :
    Real.exp (t * isingPotential J κ fun e ↦ ω e z) = ∏ e : (Fin 2 → ZMod l) × Fin 2,
      Real.exp (-(t * κ)) * Real.cosh (t * κ) * (1 + sgnR (J e) * Real.tanh (t * κ) *
        pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z)) := by
  have h3 : t * isingPotential J κ (fun e ↦ ω e z) = ∑ e : (Fin 2 → ZMod l) × Fin 2,
      -(t * κ * (1 - sgnR (J e) * pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z))) := by
    rw [sum_neg_distrib, ← mul_sum, isingPotential]
    simp only [pairValue]
    ring
  rw [h3, Real.exp_sum]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [exp_neg_mul_one_sub]
  · ring
  · rw [pairValue]
    rcases sgnR_eq (J e) with h | h <;> rcases signR_eq (ω e.1 z) with h' | h' <;>
      rcases signR_eq (ω (e.1 + Pi.single e.2 1) z) with h'' | h'' <;> rw [h, h', h''] <;>
        norm_num

/-- The weight of the spins on the box. -/
theorem coupledWeight_pathSpins (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (w K : ℝ) (n : ℕ)
    (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) :
    coupledWeight (fun e ↦ symmDiff {bsrc (sides l (n + 1)) e} {bdst (sides l (n + 1)) e})
      (fun e ↦ sgnR (spaceSign (n + 1) J e) * dirCoupling (sides l (n + 1))
        (spaceTime (Real.tanh K) w) e) (pathSpins n ω) =
      (∏ p, ∏ z : ZMod (n + 1), (1 + w * pairValue n ω (p, z) (p, z + 1))) *
        ∏ z : ZMod (n + 1), ∏ e : (Fin 2 → ZMod l) × Fin 2, (1 + sgnR (J e) * Real.tanh K *
          pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z)) := by
  rw [coupledWeight, Fintype.prod_prod_type_right, Fintype.prod_option]
  congr 1
  · rw [← Equiv.prod_comp (columnEquiv l (n + 1)), Fintype.prod_prod_type]
    refine prod_congr rfl fun p _ ↦ prod_congr rfl fun z _ ↦ ?_
    have h4 : sgnR (spaceSign (n + 1) J (columnEquiv l (n + 1) (p, z), none)) = 1 := by
      simp [spaceSign, sgnR]
    have h5 : bdst (sides l (n + 1)) (columnEquiv l (n + 1) (p, z), none) =
        columnEquiv l (n + 1) (p, z + 1) := columnEquiv_add_time p z
    rw [h4, one_mul, h5, bsrc, spin_pathSpins]
    rfl
  · symm
    rw [Finset.prod_comm, Fintype.prod_prod_type_right]
    symm
    refine prod_congr rfl fun μ _ ↦ ?_
    rw [← Equiv.prod_comp (columnEquiv l (n + 1)), Fintype.prod_prod_type]
    refine prod_congr rfl fun p _ ↦ prod_congr rfl fun z _ ↦ ?_
    have h5 : bdst (sides l (n + 1)) (columnEquiv l (n + 1) (p, z), some μ) =
        columnEquiv l (n + 1) (p + Pi.single μ 1, z) := columnEquiv_add_space p z μ
    rw [h5, bsrc, spin_pathSpins]
    rfl

/-- **One circle in time**: the approximation of the trace is a classical partition function. -/
theorem trotterTrace_eq (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b : ℝ) (n : ℕ) :
    GroupFold.trotterTrace (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
      (ClassHeat.laplace (cyclicWeight 2)) b (isingPotential J κ) n 1 (fun _ ↦ 1) =
        ((stepFactor l (((n + 1 : ℕ) : ℝ)⁻¹ * κ) ^ (n + 1) * signedCircleSum l (n + 1) J
          (Real.exp (-(2 * (((n + 1 : ℕ) : ℝ)⁻¹ * b)))) (((n + 1 : ℕ) : ℝ)⁻¹ * κ) : ℝ) : ℂ) := by
  rw [GroupFold.trotterTrace_eq_sum]
  generalize ((n + 1 : ℕ) : ℝ)⁻¹ = t
  rw [signedCircleSum, mul_sum, Complex.ofReal_sum]
  refine Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ ?_
  rw [one_mul, ← Complex.ofReal_mul]
  congr 1
  have h2 : Real.exp (t * ∑ i, isingPotential J κ fun e ↦ ω e i) =
      ∏ z : ZMod (n + 1), ∏ e : (Fin 2 → ZMod l) × Fin 2, Real.exp (-(t * κ)) * Real.cosh (t * κ) *
        (1 + sgnR (J e) * Real.tanh (t * κ) *
          pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z)) := by
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun z _ ↦ exp_isingPotential J κ t n ω z
  have h3 : ∏ p, GroupFold.pathWeight (ClassHeat.laplace (cyclicWeight 2)) (t * b) n
      ((1 : Unit → ℤ₂) ()) ((1 : Unit → ℤ₂) ()) (ω p) = ∏ p, ∏ z : ZMod (n + 1),
        (1 + Real.exp (-(2 * (t * b))) * pairValue n ω (p, z) (p, z + 1)) * (1 / 2) :=
    prod_congr rfl fun p _ ↦ pathWeight_eq n (t * b) ω p
  rw [h3, h2, coupledWeight_pathSpins]
  simp only [prod_mul_distrib, prod_const, card_univ, ZMod.card, stepFactor, mul_pow]
  ring

/-- **The trace is a limit of classical partition functions.** -/
theorem tendsto_twistedTrace (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b u : ℝ) :
    Tendsto (fun n : ℕ ↦ stepFactor l (((n + 1 : ℕ) : ℝ)⁻¹ * (u * κ)) ^ (n + 1) *
      signedCircleSum l (n + 1) J (Real.exp (-(2 * (((n + 1 : ℕ) : ℝ)⁻¹ * (u * b)))))
        (((n + 1 : ℕ) : ℝ)⁻¹ * (u * κ))) atTop (𝓝 (twistedTrace J κ b u)) := by
  have h1 := GroupFold.tendsto_trotter_trace (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
    (ClassHeat.laplace (cyclicWeight 2)) (u * b) (isingPotential J (u * κ)) 1 fun _ ↦ 1
  simp only [trotterTrace_eq] at h1
  have h2 : (diagonal (fun _ ↦ (1 : ℂ)) * NormedSpace.exp (GroupFold.energy
      (ClassHeat.laplace (cyclicWeight 2)) (u * b) (isingPotential J (u * κ))) *
        GroupFold.pull (GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ()) 1)).trace =
          ((twistedTrace J κ b u : ℝ) : ℂ) := by
    have h3 : GroupFold.pull (GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
        (1 : Unit → ℤ₂)) = 1 := by
      ext U U'
      have h4 : GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ()) (1 : Unit → ℤ₂) U = U := by
        funext e
        simp [GroupFold.act]
      rw [GroupFold.pull, of_apply, h4, Matrix.one_apply]
    rw [h3, mul_one, diagonal_one, one_mul, GroupFold.energy_eq_map, exp_map_ofReal, twistedTrace,
      smul_twistedMatrix, twistedMatrix, trace, trace, Complex.ofReal_sum]
    rfl
  rw [h2] at h1
  have h3 := (Complex.continuous_re.tendsto _).comp h1
  exact h3

end LGT.Ising

end
