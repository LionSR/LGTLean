/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingSpinMoments
import LGTLean.Net.ColumnInfrared
import LGTLean.Net.KernelTorusOrder

/-!
# An infrared bound for the ground state of the quantum Ising model

`H = a Σ_e (1 - σ_e σ_e') + b Σ_p (1 - F_p)`, `a, b > 0`, on the torus `(ℤ/L)²`, `L` even, with the
ground state `ψ`. For a function `f` of the links let `A = Σ_e f_e (σ_e - σ_e') = Σ_p μ_p σ_p`. Then

`a ⟨ψ, A² ψ⟩² ≤ b Σ_e f_e² Σ_p μ_p² ⟨F_p⟩` (`LGT.Ising.infrared_weightedSpin`).

We keep the leading constant in the time step and the exact first moment
of `A ψ`. A version with the factor `8` and without the transverse spins,
`LGT.Ising.infrared_ground`, is retained for the block estimates. The sharper
inequality is used in Section 1 of `docs/conjectures/z2_phase_diagram.md`.

*Proof.* The classical model on `(ℤ/L)² × ℤ/N` is reflection positive for the reflections of space.
With the columns in time as letters the infrared bound `LGT.IsLinearKernel.infrared_bound` gives a
bound for the mean square of the sum of `A` over all times. In the limit of small time steps this
is an upper bound for the trace in the field `h A`, so a bound for `⟨A ψ, (H - E₀)⁻¹ A ψ⟩`. The
energy `⟨A ψ, (H - E₀) A ψ⟩` is `2 b Σ μ_p² ⟨F_p⟩` by the sum rule. The inequality of Cauchy
and Schwarz gives the claim (`LGT.FieldResponse.sq_sum_sq_le`).

Infrared bounds from reflection positivity are due to J. Fröhlich, B. Simon and T. Spencer; the
combination with a double commutator for quantum systems to F. J. Dyson, E. H. Lieb and B. Simon.
Neither paper was read for this file.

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

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### Columns in time as letters -/

section Column

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_two (f : ℤ₂ → ℝ) (g : ℝ → ℝ) (h : ∀ u, f u = g (sgn u)) :
    ∑ u, f u = g 1 + g (-1) := by
  have h1 : (univ : Finset ℤ₂) = {1, Multiplicative.ofAdd 1} := by decide
  have h2 : sgn 1 = 1 := by simp [sgn, signEquiv]
  have h3 : sgn (Multiplicative.ofAdd 1) = -1 := by simp [sgn, signEquiv]
  rw [h1, sum_pair (by decide), h, h, h2, h3]

/-- The coupling of two columns is linear for the sum of the spins. -/
theorem isLinearKernel_column {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    IsLinearKernel (fun x y : ι → ℤ₂ ↦ ∏ t, (1 + τ * (sgn (x t) * sgn (y t))))
      (fun x u : ι → ℤ₂ ↦ ∏ t, ((1 + Real.sqrt τ * (sgn (x t) * sgn (u t))) / Real.sqrt 2))
      (fun x ↦ ∑ t, sgn (x t)) (fun u ↦ ∑ t, 1 * ((1 + τ) / Real.sqrt τ * sgn (u t)))
      (Fintype.card ι * ((1 + τ) ^ 2 / τ)) := by
  have hr : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have hr0 : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h20 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : ∀ g, sgn g * sgn g = 1 := fun g ↦ by
    rcases GroupElement.sgn_eq g with h | h <;> rw [h] <;> norm_num
  -- one time
  set p : ∀ (x y : ι → ℤ₂), ι → ℤ₂ → ℝ := fun x y t u ↦
    (1 + Real.sqrt τ * (sgn (x t) * sgn u)) / Real.sqrt 2 *
      ((1 + Real.sqrt τ * (sgn (y t) * sgn u)) / Real.sqrt 2) with hp
  have hpe : ∀ x y t u, p x y t u = (1 + τ * (sgn (x t) * sgn (y t)) +
      Real.sqrt τ * (sgn (x t) + sgn (y t)) * sgn u) / 2 := fun x y t u ↦ by
    simp only [hp]
    rw [div_mul_div_comm, h2]
    congr 1
    linear_combination (sgn (x t) * sgn (y t) * (sgn u * sgn u)) * hr +
      τ * sgn (x t) * sgn (y t) * hsq u
  have hk : ∀ x y t, ∑ u, p x y t u = 1 + τ * (sgn (x t) * sgn (y t)) := fun x y t ↦ by
    rw [sum_two _ (fun s ↦ (1 + τ * (sgn (x t) * sgn (y t)) +
      Real.sqrt τ * (sgn (x t) + sgn (y t)) * s) / 2) fun u ↦ hpe x y t u]
    ring
  have hdiv : (1 + τ) / Real.sqrt τ * Real.sqrt τ = 1 + τ := div_mul_cancel₀ _ hr0.ne'
  have hm : ∀ x y t, ∑ u, p x y t u * ((1 + τ) / Real.sqrt τ * sgn u) =
      (sgn (x t) + sgn (y t)) * (1 + τ * (sgn (x t) * sgn (y t))) := fun x y t ↦ by
    rw [sum_two _ (fun s ↦ (1 + τ * (sgn (x t) * sgn (y t)) +
      Real.sqrt τ * (sgn (x t) + sgn (y t)) * s) / 2 * ((1 + τ) / Real.sqrt τ * s))
        fun u ↦ by rw [hpe x y t u]]
    have h3 : (sgn (x t) + sgn (y t)) * ((1 + τ) / Real.sqrt τ * Real.sqrt τ) =
        (sgn (x t) + sgn (y t)) * (1 + τ * (sgn (x t) * sgn (y t))) := by
      rw [hdiv]
      linear_combination (-τ * sgn (y t)) * hsq (x t) - τ * sgn (x t) * hsq (y t)
    rw [← h3]
    ring
  have hv : ∀ x y t, ∑ u, p x y t u * ((1 + τ) / Real.sqrt τ * sgn u) ^ 2 =
      ((sgn (x t) + sgn (y t)) ^ 2 + ((1 + τ) ^ 2 / τ - (sgn (x t) + sgn (y t)) ^ 2)) *
        (1 + τ * (sgn (x t) * sgn (y t))) := fun x y t ↦ by
    rw [sum_two _ (fun s ↦ (1 + τ * (sgn (x t) * sgn (y t)) +
      Real.sqrt τ * (sgn (x t) + sgn (y t)) * s) / 2 * ((1 + τ) / Real.sqrt τ * s) ^ 2)
        fun u ↦ by rw [hpe x y t u]]
    have h3 : ((1 + τ) / Real.sqrt τ) ^ 2 = (1 + τ) ^ 2 / τ := by
      rw [div_pow, sq (Real.sqrt τ), hr]
    rw [add_sub_cancel, ← h3]
    ring
  have hprod : ∀ x y u : ι → ℤ₂,
      (∏ t, ((1 + Real.sqrt τ * (sgn (x t) * sgn (u t))) / Real.sqrt 2)) *
        ∏ t, ((1 + Real.sqrt τ * (sgn (y t) * sgn (u t))) / Real.sqrt 2) =
          ∏ t, p x y t (u t) := fun x y u ↦ prod_mul_distrib.symm
  refine ⟨fun x y ↦ prod_nonneg fun t _ ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rcases GroupElement.sgn_eq (x t) with h | h <;> rcases GroupElement.sgn_eq (y t) with h' | h'
      <;> rw [h, h'] <;>
      linarith
  · simp only [hprod]
    exact sum_prod_eq (hk x y)
  · simp only [hprod]
    rw [sum_prod_mul_linear (hk x y) (ζ := fun _ u ↦ (1 + τ) / Real.sqrt τ * sgn u) (hm x y)]
    simp only [one_mul, sum_add_distrib]
  · refine ⟨∑ t, 1 ^ 2 * ((1 + τ) ^ 2 / τ - (sgn (x t) + sgn (y t)) ^ 2), ?_, ?_⟩
    · have h3 : ∀ t ∈ (univ : Finset ι), 1 ^ 2 * ((1 + τ) ^ 2 / τ -
          (sgn (x t) + sgn (y t)) ^ 2) ≤ (1 + τ) ^ 2 / τ := fun t _ ↦ by
        nlinarith [sq_nonneg (sgn (x t) + sgn (y t))]
      refine (sum_le_sum h3).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    · simp only [hprod]
      rw [sum_prod_mul_sq (hk x y) (ζ := fun _ u ↦ (1 + τ) / Real.sqrt τ * sgn u) (hm x y)
        (hv x y)]
      simp only [one_mul, sum_add_distrib]

end Column

variable {l : ℕ} [NeZero l]

/-! ### Paths of configurations with a function of the configurations -/

/-- The weight of a path of configurations. -/
def pathWeight (l n : ℕ) [NeZero l] (w y : ℝ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) : ℝ :=
  coupledWeight (fun e ↦ symmDiff {bsrc (sides l (n + 1)) e} {bdst (sides l (n + 1)) e})
    (dirCoupling (sides l (n + 1)) (spaceTime (Real.tanh y) w)) (pathSpins n ω)

theorem sum_pathWeight (n : ℕ) (w y : ℝ) : ∑ ω, pathWeight l n w y ω = circleSum l (n + 1) w y :=
  Equiv.sum_comp (pathSpins n) fun σ ↦ Ising.weight (bsrc (sides l (n + 1)))
    (bdst (sides l (n + 1))) (dirCoupling (sides l (n + 1)) (spaceTime (Real.tanh y) w)) σ

theorem signOne_coupling (N : ℕ) [NeZero N] (w y : ℝ) :
    (fun e ↦ sgnR (spaceSign (l := l) N (fun _ ↦ 1) e) *
      dirCoupling (sides l N) (spaceTime (Real.tanh y) w) e) =
        dirCoupling (sides l N) (spaceTime (Real.tanh y) w) := by
  funext ⟨v, i⟩
  rcases i with - | i <;> simp [spaceSign, sgnR]

theorem pathWeight_eq_prod (n : ℕ) (w y : ℝ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) :
    pathWeight l n w y ω =
      (∏ p, ∏ z : ZMod (n + 1), (1 + w * pairValue n ω (p, z) (p, z + 1))) *
        ∏ z : ZMod (n + 1), ∏ e : (Fin 2 → ZMod l) × Fin 2, (1 + Real.tanh y *
          pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z)) := by
  have h1 := coupledWeight_pathSpins (l := l) (fun _ ↦ 1) w y n ω
  rw [signOne_coupling] at h1
  rw [pathWeight, h1]
  simp [sgnR]

/-- The function `A = Σ_e f_e (σ_e - σ_e')`. -/
def gradSpin (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) : ℝ :=
  ∑ e, f e * (sgn (U e.1) - sgn (U (e.1 + Pi.single e.2 1)))

/-- **The infrared bound for the paths.** -/
theorem sum_pathWeight_sq_le (hl : Even l) (n : ℕ) {w y : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)
    (hy : 0 < y) (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) :
    ∑ ω, pathWeight l n w y ω * (∑ z, gradSpin f fun p ↦ ω p z) ^ 2 ≤
      (n + 1 : ℕ) * ((1 + Real.tanh y) ^ 2 / Real.tanh y) * (∑ e, f e ^ 2) *
        ∑ ω, pathWeight l n w y ω := by
  classical
  have hτ : 0 < Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hy) (Real.cosh_pos y)
  have hK := isLinearKernel_column (ι := ZMod (n + 1)) hτ (Real.tanh_lt_one y)
  have h1 := hK.infrared_bound (w := fun x : ZMod (n + 1) → ℤ₂ ↦
      ∏ z, (1 + w * (sgn (x z) * sgn (x (z + 1)))))
    (src := torusSrc (D := 2) (L := l)) (dst := torusDst)
    (fun x ↦ prod_nonneg fun z _ ↦ by
      rcases GroupElement.sgn_eq (x z) with h | h <;> rcases GroupElement.sgn_eq (x (z
          + 1)) with h' | h' <;>
        rw [h, h'] <;> linarith)
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (ι := Fin 2 × ZMod l)
    (fun p ↦ isLinkReflection_torus hl p.1 p.2) (fun e ↦ ⟨(e.2, e.1 e.2), by
      obtain ⟨x, i⟩ := e
      have hL0 := NeZero.pos l
      obtain ⟨k, hk⟩ := hl
      have h1 : (x i - (x i + 1)).val = l - 1 := by
        have h2 : x i - (x i + 1) = ((l - 1 : ℕ) : ZMod l) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self]
          ring_nf
        rw [h2, ZMod.val_natCast_of_lt (by omega)]
      have h3 : ((x + Pi.single i 1 : Fin 2 → ZMod l) i - (x i + 1)).val = 0 := by
        rw [Pi.add_apply, Pi.single_eq_same, sub_self, ZMod.val_zero]
      change ¬ ((x i - (x i + 1)).val < l / 2 ↔
        ((x + Pi.single i 1 : Fin 2 → ZMod l) i - (x i + 1)).val < l / 2)
      rw [h1, h3]
      omega⟩) f
  have h2 : ∀ ω : (Fin 2 → ZMod l) → ZMod (n + 1) → ℤ₂,
      IsLinearKernel.weight (fun x y' : ZMod (n + 1) → ℤ₂ ↦
        ∏ t, (1 + Real.tanh y * (sgn (x t) * sgn (y' t))))
        (fun x ↦ ∏ z, (1 + w * (sgn (x z) * sgn (x (z + 1))))) torusSrc torusDst ω =
          pathWeight l n w y ω := fun ω ↦ by
    refine Eq.trans ?_ (pathWeight_eq_prod n w y ω).symm
    rw [IsLinearKernel.weight]
    congr 1
    rw [Finset.prod_comm]
    rfl
  have h3 : ∀ ω : (Fin 2 → ZMod l) → ZMod (n + 1) → ℤ₂,
      ∑ e, f e * ((∑ t, sgn (ω (torusSrc e) t)) - ∑ t, sgn (ω (torusDst e) t)) =
        ∑ z : ZMod (n + 1), gradSpin f fun p ↦ ω p z := fun ω ↦ by
    simp only [gradSpin]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_sub_distrib, mul_sum]
  simp only [h2, h3, ZMod.card] at h1
  exact h1.trans (le_of_eq (mul_right_comm _ _ _))

/-! ### The limit of small time steps -/

/-- The sum over paths with an observable `Φ` at the time zero and a field `x A`. -/
def pathSum (l n : ℕ) [NeZero l] (w y x : ℝ) (Φ A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : ℝ :=
  ∑ ω, pathWeight l n w y ω * (Φ (fun p ↦ ω p 0) * Real.exp (x * ∑ z, A fun p ↦ ω p z))

theorem trotterTrace_path_eq (κ b y : ℝ) (Φ A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (n : ℕ) :
    GroupFold.trotterTrace (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
      (ClassHeat.laplace (cyclicWeight 2)) b
        (fun U ↦ isingPotential (fun _ ↦ 1) κ U + y * A U) n 1 (fun U ↦ (Φ U : ℂ)) =
        ((stepFactor l (((n + 1 : ℕ) : ℝ)⁻¹ * κ) ^ (n + 1) * pathSum l n
          (Real.exp (-(2 * (((n + 1 : ℕ) : ℝ)⁻¹ * b)))) (((n + 1 : ℕ) : ℝ)⁻¹ * κ)
            (((n + 1 : ℕ) : ℝ)⁻¹ * y) Φ A : ℝ) : ℂ) := by
  rw [GroupFold.trotterTrace_eq_sum]
  generalize ((n + 1 : ℕ) : ℝ)⁻¹ = t
  rw [pathSum, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have h2 : Real.exp (t * ∑ i, (isingPotential (fun _ ↦ 1) κ (fun e ↦ ω e i) +
      y * A fun e ↦ ω e i)) =
      (∏ z : ZMod (n + 1), ∏ e : (Fin 2 → ZMod l) × Fin 2,
        Real.exp (-(t * κ)) * Real.cosh (t * κ) *
          (1 + sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) * Real.tanh (t * κ) *
            pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z))) *
              Real.exp (t * y * ∑ z, A fun p ↦ ω p z) := by
    rw [sum_add_distrib, ← mul_sum, mul_add, Real.exp_add, ← mul_assoc]
    congr 1
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun z _ ↦ exp_isingPotential (fun _ ↦ 1) κ t n ω z
  have h3 : ∏ p, GroupFold.pathWeight (ClassHeat.laplace (cyclicWeight 2)) (t * b) n
      ((1 : Unit → ℤ₂) ()) ((1 : Unit → ℤ₂) ()) (ω p) = ∏ p, ∏ z : ZMod (n + 1),
        (1 + Real.exp (-(2 * (t * b))) * pairValue n ω (p, z) (p, z + 1)) * (1 / 2) :=
    prod_congr rfl fun p _ ↦ pathWeight_eq n (t * b) ω p
  have h4 := coupledWeight_pathSpins (l := l) (fun _ ↦ 1) (Real.exp (-(2 * (t * b)))) (t * κ) n ω
  rw [signOne_coupling] at h4
  rw [h3, h2, pathWeight, h4]
  simp only [prod_mul_distrib, prod_const, card_univ, ZMod.card, stepFactor, mul_pow]
  ring

theorem smul_addField_eq (κ b h u : ℝ) (A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    u • addField (periodicMatrix l κ b) A h =
      GroupFold.realEnergy (ClassHeat.laplace (cyclicWeight 2)) (u * b)
        fun U ↦ isingPotential (fun _ ↦ 1) (u * κ) U + u * h * A U := by
  rw [addField, smul_add, smul_twistedMatrix]
  ext U U'
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, twistedMatrix]
  simp only [GroupFold.realEnergy, of_apply, smul_eq_mul, diagonal_apply]
  split_ifs <;> ring

/-- The trace with an observable in a field. -/
def fieldTrace (l : ℕ) [NeZero l] (a b h u : ℝ) (Φ A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : ℝ :=
  (diagonal Φ * NormedSpace.exp (u • addField (periodicMatrix l a b) A h)).trace

theorem tendsto_fieldTrace (κ b h u : ℝ) (Φ A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    Tendsto (fun n : ℕ ↦ stepFactor l (((n + 1 : ℕ) : ℝ)⁻¹ * (u * κ)) ^ (n + 1) *
      pathSum l n (Real.exp (-(2 * (((n + 1 : ℕ) : ℝ)⁻¹ * (u * b)))))
        (((n + 1 : ℕ) : ℝ)⁻¹ * (u * κ)) (((n + 1 : ℕ) : ℝ)⁻¹ * (u * h)) Φ A) atTop
          (𝓝 (fieldTrace l κ b h u Φ A)) := by
  have h1 := GroupFold.tendsto_trotter_trace (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
    (ClassHeat.laplace (cyclicWeight 2)) (u * b)
      (fun U ↦ isingPotential (fun _ ↦ 1) (u * κ) U + u * h * A U) 1 fun U ↦ (Φ U : ℂ)
  simp only [trotterTrace_path_eq] at h1
  have h2 : Matrix.trace (diagonal (fun U ↦ (Φ U : ℂ)) * NormedSpace.exp (GroupFold.energy
      (ClassHeat.laplace (cyclicWeight 2)) (u * b)
        fun U : (Fin 2 → ZMod l) → ℤ₂ ↦
          isingPotential (fun _ ↦ 1) (u * κ) U + u * h * A U) *
        GroupFold.pull (GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ()) 1)) =
          ((fieldTrace l κ b h u Φ A : ℝ) : ℂ) := by
    have h3 : GroupFold.pull (GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ())
        (1 : Unit → ℤ₂)) = 1 := by
      ext U U'
      have h4 : GroupFold.act (fun _ : Fin 2 → ZMod l ↦ ()) (fun _ ↦ ()) (1 : Unit → ℤ₂) U = U := by
        funext e
        simp [GroupFold.act]
      rw [GroupFold.pull, of_apply, h4, Matrix.one_apply]
    rw [h3, mul_one, GroupFold.energy_eq_map, exp_map_ofReal, fieldTrace, smul_addField_eq,
      trace, trace, Complex.ofReal_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, diagonal_mul, diagonal_mul, Matrix.map_apply]
    push_cast
    rfl
  rw [h2] at h1
  exact (Complex.continuous_re.tendsto _).comp h1

/-- The approximations at the integral time `T`. -/
def stepPath (l : ℕ) [NeZero l] (a b h : ℝ) (Φ A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (T m : ℕ) : ℝ :=
  stepFactor l (a / (m + 1)) ^ (T * (m + 1) - 1 + 1) *
    pathSum l (T * (m + 1) - 1) (stepTime b m) (a / (m + 1)) (h / (m + 1)) Φ A

theorem time_eq {T : ℕ} (hT : 0 < T) (m : ℕ) : T * (m + 1) - 1 + 1 = T * (m + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos hT (Nat.succ_pos m))

theorem tendsto_stepPath (a b h : ℝ) (Φ A : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) {T : ℕ} (hT : 0 < T) :
    Tendsto (stepPath l a b h Φ A T) atTop (𝓝 (fieldTrace l a b h T Φ A)) := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  have h1 : Tendsto (fun m : ℕ ↦ T * (m + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by
      have : 1 * (m + 1) ≤ T * (m + 1) := Nat.mul_le_mul_right _ hT
      change m ≤ _
      omega) tendsto_id
  refine ((tendsto_fieldTrace a b h T Φ A).comp h1).congr fun m ↦ ?_
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ∀ x : ℝ, ((T * (m + 1) - 1 + 1 : ℕ) : ℝ)⁻¹ * (T * x) = x / (m + 1) := fun x ↦ by
    rw [time_eq hT]
    push_cast
    field_simp
  simp only [Function.comp_apply]
  rw [h2, h2, h2, stepPath, stepTime]

/-! ### The trace in the field `h A` -/

theorem gradSpin_flipAll (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) :
    gradSpin f (flipAll U) = -gradSpin f U := by
  rw [gradSpin, gradSpin, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  have h : ∀ p, sgn (flipAll U p) = -sgn (U p) := fun p ↦ signR_ofAdd_mul _
  rw [h, h]
  ring

theorem abs_gradSpin_le (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) :
    |gradSpin f U| ≤ ∑ e, 2 * |f e| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases GroupElement.sgn_eq (U e.1) with h | h <;>
    rcases GroupElement.sgn_eq (U (e.1 + Pi.single e.2 1)) with h' | h' <;> rw [h, h'] <;> norm_num

theorem pathWeight_nonneg' (n : ℕ) {w y : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y)
    (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) : 0 ≤ pathWeight l n w y ω :=
  weight_nonneg (src := bsrc (sides l (n + 1))) (dst := bdst (sides l (n + 1)))
    (fun e : Box (sides l (n + 1)) × _ ↦ (spaceTime_mem hw hw1 hy e.2).1)
    (fun e : Box (sides l (n + 1)) × _ ↦ (spaceTime_mem hw hw1 hy e.2).2.le) _

theorem cosh_le_one_add (x : ℝ) : Real.cosh x ≤ 1 + x ^ 2 / 2 * Real.cosh x := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2)
    have h3 := Real.cosh_sq (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero] at h2
    linarith
  have h2 : |Real.sinh (x / 2)| ≤ |x / 2| * Real.cosh (x / 2) := by
    have h3 : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := fun z hz ↦ by
      have h4 := tanh_le_self hz
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos z)] at h4
      exact h4
    rw [Real.abs_sinh, ← Real.cosh_abs]
    exact h3 _ (abs_nonneg _)
  have h3 : Real.sinh (x / 2) ^ 2 ≤ (x / 2) ^ 2 * Real.cosh (x / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (x / 2), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : Real.cosh (x / 2) ^ 2 ≤ Real.cosh x := by
    rw [h1, Real.cosh_sq]
    nlinarith [sq_nonneg (Real.sinh (x / 2))]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (x / 2))
  nlinarith

/-- **The sum over paths in the field.** -/
theorem pathSum_field_le (hl : Even l) (n : ℕ) {w y : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 < y)
    (x : ℝ) (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) : pathSum l n w y x (fun _ ↦ 1) (gradSpin f) ≤
      (1 + x ^ 2 / 2 * ((n + 1 : ℕ) * ((1 + Real.tanh y) ^ 2 / Real.tanh y) * ∑ e, f e ^ 2) *
        Real.cosh (|x| * ((n + 1 : ℕ) * ∑ e, 2 * |f e|))) *
          pathSum l n w y 0 (fun _ ↦ 1) (gradSpin f) := by
  classical
  set W := pathWeight l n w y with hW
  have hW0 : ∀ ω, 0 ≤ W ω := pathWeight_nonneg' n hw hw1 hy.le
  set X : ((Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) → ℝ := fun ω ↦ ∑ z, gradSpin f fun p ↦ ω p z
    with hX
  set B : ℝ := (n + 1 : ℕ) * ∑ e, 2 * |f e| with hB
  have hXB : ∀ ω, |X ω| ≤ B := fun ω ↦ by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ ↦ abs_gradSpin_le f _).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the flip of all spins
  set π : ((Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) ≃ ((Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) :=
    Equiv.mulLeft fun _ _ ↦ Multiplicative.ofAdd 1 with hπ
  have hXπ : ∀ ω, X (π ω) = -X ω := fun ω ↦ by
    simp only [hX]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun z _ ↦ gradSpin_flipAll f fun p ↦ ω p z
  have hWπ : ∀ ω, W (π ω) = W ω := fun ω ↦ by
    have h1 : ∀ q q', pairValue n (π ω) q q' = pairValue n ω q q' := fun q q' ↦ by
      have h2 : ∀ p z, sgn (π ω p z) = -sgn (ω p z) := fun p z ↦ signR_ofAdd_mul _
      exact (congrArg₂ (· * ·) (h2 q.1 q.2) (h2 q'.1 q'.2)).trans (neg_mul_neg _ _)
    rw [hW, pathWeight_eq_prod, pathWeight_eq_prod]
    simp only [h1]
  have h1 : pathSum l n w y x (fun _ ↦ 1) (gradSpin f) = ∑ ω, W ω * Real.cosh (x * X ω) := by
    have h2 : pathSum l n w y x (fun _ ↦ 1) (gradSpin f) = ∑ ω, W ω * Real.exp (-(x * X ω)) := by
      rw [pathSum, ← Equiv.sum_comp π]
      refine sum_congr rfl fun ω _ ↦ ?_
      change W (π ω) * (1 * Real.exp (x * X (π ω))) = _
      rw [hWπ, hXπ, one_mul, mul_neg]
    have h3 : ∑ ω, W ω * Real.cosh (x * X ω) = (pathSum l n w y x (fun _ ↦ 1) (gradSpin f) +
        pathSum l n w y x (fun _ ↦ 1) (gradSpin f)) / 2 := by
      nth_rw 1 [h2]
      rw [pathSum, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [Real.cosh_eq, one_mul]
      ring
    rw [h3]
    ring
  have h0 : pathSum l n w y 0 (fun _ ↦ 1) (gradSpin f) = ∑ ω, W ω := by
    simp only [pathSum, zero_mul, Real.exp_zero, mul_one]
    rfl
  have h2 := sum_pathWeight_sq_le hl n hw hw1 hy f
  rw [h1, h0]
  set c := Real.cosh (|x| * B) with hc
  have hc0 : 0 < c := Real.cosh_pos _
  have h3 : ∀ ω, W ω * Real.cosh (x * X ω) ≤ W ω + x ^ 2 / 2 * c * (W ω * X ω ^ 2) := fun ω ↦ by
    have h4 := cosh_le_one_add (x * X ω)
    have h5 : Real.cosh (x * X ω) ≤ c := by
      rw [hc, Real.cosh_le_cosh, abs_mul, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left ((hXB ω).trans (le_abs_self B)) (abs_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (x * X ω) ^ 2 / 2)
    have h7 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right h6 1)) (hW0 ω)
    refine h7.trans (le_of_eq ?_)
    ring
  refine (sum_le_sum fun ω _ ↦ h3 ω).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x ^ 2 / 2 * c)
  refine (add_le_add_right h4 _).trans (le_of_eq ?_)
  ring

/-- The trace in the field `h A`, with the coefficient from the limit of vanishing
step size. See `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem trace_gradField_sharp (hl : Even l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (T : ℕ) (hT : 0 < T) (h : ℝ) (hh : 0 ≤ h) :
    (NormedSpace.exp ((T : ℝ) • addField (periodicMatrix l a b) (gradSpin f) h)).trace ≤
      (1 + (∑ e, f e ^ 2) / (2 * a) * T * h ^ 2 * Real.cosh (h * T * ∑ e, 2 * |f e|)) *
        (NormedSpace.exp ((T : ℝ) • periodicMatrix l a b)).trace := by
  have h1 := tendsto_stepPath (l := l) a b h (fun _ ↦ 1) (gradSpin f) hT
  have h2 := tendsto_stepPath (l := l) a b 0 (fun _ ↦ 1) (gradSpin f) hT
  have e1 : fieldTrace l a b h T (fun _ ↦ 1) (gradSpin f) =
      (NormedSpace.exp ((T : ℝ) • addField (periodicMatrix l a b) (gradSpin f) h)).trace := by
    rw [fieldTrace, diagonal_one, one_mul]
  have e2 : fieldTrace l a b 0 T (fun _ ↦ 1) (gradSpin f) =
      (NormedSpace.exp ((T : ℝ) • periodicMatrix l a b)).trace := by
    rw [fieldTrace, diagonal_one, one_mul, addField, zero_smul, add_zero]
  rw [e1] at h1
  rw [e2] at h2
  -- Pass to the limit before estimating the hyperbolic functions by constants.
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he : Tendsto (fun m : ℕ ↦ Real.exp (a / (m + 1)) ^ 2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero, one_pow] using
      ((Real.continuous_exp.tendsto _).comp (ht.const_div_atTop a)).pow 2
  let c := (∑ e, f e ^ 2) / (2 * a) * T * h ^ 2 * Real.cosh (h * T * ∑ e, 2 * |f e|)
  have hh' := ((he.mul_const c).const_add 1).mul h2
  rw [one_mul] at hh'
  refine le_of_tendsto_of_tendsto h1 hh' (Eventually.of_forall fun m ↦ ?_)
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set y := a / ((m : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hq : (1 + Real.tanh y) ^ 2 / Real.tanh y ≤ Real.exp y ^ 2 / y := by
    have hc := Real.cosh_pos y
    have hs := Real.sinh_pos_iff.mpr hy0
    have hl := Real.self_le_sinh_iff.mpr hy0.le
    have hcs : y ≤ Real.cosh y * Real.sinh y :=
      hl.trans (le_mul_of_one_le_left hs.le (Real.one_le_cosh y))
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (sq_nonneg _) hy0 hcs)
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have h3 := pathSum_field_le hl (T * (m + 1) - 1) (stepTime_pos b m).le (stepTime_lt_one hb m) hy0
    (h / (m + 1)) f
  have hN : ((T * (m + 1) - 1 + 1 : ℕ) : ℝ) = T * (m + 1) := by rw [time_eq hT]; push_cast; rfl
  rw [hN, abs_of_nonneg (by positivity)] at h3
  have h4 : h / ((m : ℝ) + 1) * (T * (m + 1) * ∑ e, 2 * |f e|) = h * T * ∑ e, 2 * |f e| := by
    field_simp
  rw [h4] at h3
  have hF : 0 ≤ ∑ e, f e ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : (h / ((m : ℝ) + 1)) ^ 2 / 2 * (T * (m + 1) *
      ((1 + Real.tanh y) ^ 2 / Real.tanh y) * ∑ e, f e ^ 2) ≤
        Real.exp y ^ 2 * ((∑ e, f e ^ 2) / (2 * a) * T * h ^ 2) := by
    calc _ ≤ (h / ((m : ℝ) + 1)) ^ 2 / 2 *
          (T * (m + 1) * (Real.exp y ^ 2 / y) * ∑ e, f e ^ 2) := by gcongr
      _ = _ := by rw [hy]; field_simp
  have hP : 0 ≤ pathSum l (T * (m + 1) - 1) (stepTime b m) y 0 (fun _ ↦ 1) (gradSpin f) :=
    sum_nonneg fun ω _ ↦ mul_nonneg (pathWeight_nonneg' _ (stepTime_pos b m).le
      (stepTime_lt_one hb m) hy0.le ω) (by positivity)
  have h6 := h3.trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_right h5 (Real.cosh_pos _).le) 1) hP)
  have h7 := mul_le_mul_of_nonneg_left h6
    (pow_nonneg (stepFactor_pos (l := l) y).le (T * (m + 1) - 1 + 1))
  simp only [c, stepPath, zero_div, ← hy]
  refine h7.trans (le_of_eq ?_)
  ring

/-- **The trace in the field `h A`.** -/
theorem trace_gradField_le (hl : Even l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (T : ℕ) (hT : 0 < T) (h : ℝ) (hh : 0 ≤ h) :
    (NormedSpace.exp ((T : ℝ) • addField (periodicMatrix l a b) (gradSpin f) h)).trace ≤
      (1 + (4 * ∑ e, f e ^ 2) / a * T * h ^ 2 * Real.cosh (h * T * ∑ e, 2 * |f e|)) *
        (NormedSpace.exp ((T : ℝ) • periodicMatrix l a b)).trace := by
  refine (trace_gradField_sharp hl ha hb f T hT h hh).trans ?_
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have ht : 0 ≤ (NormedSpace.exp ((T : ℝ) • periodicMatrix l a b)).trace := by
    rw [hM.trace_exp_smul]
    exact sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hf : 0 ≤ ∑ e, f e ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq : (∑ e, f e ^ 2) / (2 * a) ≤ (4 * ∑ e, f e ^ 2) / a := by
    field_simp
    linarith
  gcongr

/-! ### The ground state -/

/-- The infrared bound retaining the exact transverse spin at each site.
Use the equality `gradSpin f = weightedSpin μ` to specify the divergence.
See `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem infrared_weightedSpin (hl : Even l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (μ : (Fin 2 → ZMod l) → ℝ)
    (hμ : gradSpin f = weightedSpin μ) :
    let v := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀
    a * (∑ U, (weightedSpin μ U * v U) ^ 2) ^ 2 ≤
      b * (∑ e, f e ^ 2) * ∑ p, μ p ^ 2 * transverseMean v p := by
  intro v
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  obtain ⟨hlt, heven⟩ := twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ i, i ≠ i₀ →
      hM.eigenvalues i ≤ hM.eigenvalues i₀ - G := by
    by_cases hne : (univ.erase i₀).Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image (univ.erase i₀) hM.eigenvalues hne
      refine ⟨_, sub_pos.2 (hlt j (ne_of_mem_erase hj)), fun i hi ↦ ?_⟩
      rw [sub_sub_cancel]
      exact hmax i (mem_erase.2 ⟨hi, mem_univ i⟩)
    · exact ⟨1, one_pos, fun i hi ↦ (hne ⟨i, mem_erase.2 ⟨hi, mem_univ i⟩⟩).elim⟩
  have hD := energy_weightedSpin (hM.mulVec_eigenfunction i₀) μ
  have hn := form_le_top (l := l) (a := a) (b := b) (Λ := hM.eigenvalues i₀)
    ⟨⟨i₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi₀ i⟩ (fun U ↦ weightedSpin μ U * v U)
  have hnn : 0 ≤ 2 * b * ∑ p, μ p ^ 2 * transverseMean v p :=
    hD ▸ sub_nonneg.mpr hn
  have htr := trace_gradField_sharp hl ha hb f
  have hodd := gradSpin_flipAll f
  rw [hμ] at htr hodd
  have he := sq_sum_sq_le hM rfl hG0 hG (π := flipAll) heven hodd
    (s := ∑ e, 2 * |f e|) (F := (∑ e, f e ^ 2) / (2 * a)) hnn hD.le htr
  refine (mul_le_mul_of_nonneg_left he ha.le).trans_eq ?_
  field_simp

/-- **The infrared bound for the ground state**: `A = Σ_e f_e (σ_e - σ_e') = Σ_p μ_p σ_p`. -/
theorem infrared_ground (hl : Even l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    (f : (Fin 2 → ZMod l) × Fin 2 → ℝ) (μ : (Fin 2 → ZMod l) → ℝ)
    (hμ : ∀ U, gradSpin f U = ∑ p, μ p * sgn (U p)) :
    (∑ U, (gradSpin f U * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a
      b).eigenfunction i₀ U) ^ 2) ^ 2 ≤ 8 * b / a * (∑ e, f e ^ 2) * ∑ p, μ p ^ 2 := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have hv1 : ∑ U, hM.eigenfunction i₀ U ^ 2 = 1 := by
    have h1 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have he : gradSpin f = weightedSpin μ := funext hμ
  have h := infrared_weightedSpin hl ha hb hi₀ f μ he
  rw [he]
  apply le_of_mul_le_mul_left _ ha
  refine h.trans ?_
  have hbound : ∑ p, μ p ^ 2 * transverseMean (hM.eigenfunction i₀) p ≤ ∑ p, μ p ^ 2 :=
    sum_le_sum fun p _ ↦ mul_le_of_le_one_right (sq_nonneg _) (transverseMean_le_one hv1 p)
  have hc : 0 ≤ b * ∑ e, f e ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hbound hc).trans ?_
  field_simp
  linarith only [show 0 ≤ (∑ e, f e ^ 2) * ∑ p, μ p ^ 2 by positivity]

end LGT.Ising

end
