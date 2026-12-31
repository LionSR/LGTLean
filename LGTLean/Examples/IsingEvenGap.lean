/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingFluxTension
import LGTLean.Examples.IsingLongTime

/-!
# A gap of the even states orders the dual spins where the finite criterion fails

The quantum Ising model on `(ℤ/L)²`, `L` odd, with a gap `g` of the states that are even under the
flip of all spins (`LGT.Ising.HasEvenGap`). If the finite criterion fails at the same couplings,
then all pairs of spins are correlated in the ground state, with a constant that is a power of
`e^{-2bJ}/L⁴` if `e^{-gJ}` is small against `L^{-4}` (`LGT.Ising.pow_le_groundPair`).

*Proof.* Let `G(y, J)` be the correlation of two spins at the distance `y` and the time distance
`J`. By the inequality of Griffiths `G(y, J)²` is at most the correlation of `s_p s_q` at the time
zero with `s_{p+y} s_{q+y}` at the time `J`. These functions are even, so this is at most
`⟨s_p s_q⟩ + e^{-gJ}` (`LGT.Ising.groundTwo_le`). So either all pairs `p, q` are correlated, or
`G(y, J)` is small for all `y`, and then by `LGT.Ising.exists_side_or_long_time` there is for every
`r < L/2` a point `y` with a coordinate `± r` whose spin is correlated with that at `0`. Reflections
and the inequality of Griffiths give the correlation for the distance `2 r` along an axis, and if
`L` is odd for all distances.

This file mentions no gauge theory; it belongs in QICLean.
-/

open LGT.GroupElement (sgn)
open Finset Matrix Filter LGT.FieldResponse
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l : ℕ} [NeZero l]

/-- **A gap of the even states**: with the ground state `v` of `H` and the largest eigenvalue `Λ` of
`-H`, the energy of all even states that are orthogonal to `v` is at least `g` above `-Λ`. -/
def HasEvenGap (l : ℕ) [NeZero l] (a b g : ℝ) : Prop :=
  ∀ i₀, (∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀) →
    ∀ f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, (∀ U, f (flipAll U) = f U) →
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient f i₀ = 0 →
        form (periodicMatrix l a b) f ≤
          ((isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀ - g) *
            ∑ U, f U ^ 2

theorem sum_flipAll (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : ∑ U, f (flipAll U) = ∑ U, f U :=
  Equiv.sum_comp flipAll f

theorem mulVec_flipAll (a b : ℝ) (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) :
    (periodicMatrix l a b *ᵥ fun U ↦ f (flipAll U)) U =
      (periodicMatrix l a b *ᵥ f) (flipAll U) := by
  rw [mulVec, mulVec, dotProduct, dotProduct, ← sum_flipAll]
  refine sum_congr rfl fun U' _ ↦ ?_
  have h1 := twistedMatrix_flipAll (L := l) (fun _ ↦ 1) a b U (flipAll U')
  rw [flipAll_flipAll] at h1 ⊢
  exact congrArg (· * f U') h1.symm

/-- The energies of the levels that an even function contains. -/
theorem HasEvenGap.coefficient_eq_zero_or {a b g : ℝ} (h : HasEvenGap l a b g) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    {f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ} (hf : ∀ U, f (flipAll U) = f U)
    {i : (Fin 2 → ZMod l) → ℤ₂} (hi : i ≠ i₀) :
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient f i = 0 ∨
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀ - g := by
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have heven := (twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀).2
  set e := hM.eigenfunction i with he
  set o : ((Fin 2 → ZMod l) → ℤ₂) → ℝ := fun U ↦ e U + e (flipAll U) with ho
  have ho1 : ∀ U, o (flipAll U) = o U := fun U ↦ by
    simp only [ho, flipAll_flipAll, add_comm]
  have ho2 : hM.realCoefficient o i₀ = 0 := by
    have h1 : ∑ U, hM.eigenfunction i₀ U * e U = 0 := by
      have h2 := hM.sum_eigenfunction_mul i₀ i
      rwa [ite_eq_right (Ne.symm hi)] at h2
    have h2 : ∑ U, hM.eigenfunction i₀ U * e (flipAll U) = 0 := by
      rw [← sum_flipAll]
      simp only [flipAll_flipAll, heven]
      exact h1
    rw [Matrix.IsHermitian.realCoefficient]
    simp only [ho, mul_add, sum_add_distrib, h1, h2, add_zero]
  have ho3 : periodicMatrix l a b *ᵥ o = hM.eigenvalues i • o := by
    funext U
    have h1 : o = e + fun U ↦ e (flipAll U) := rfl
    have h2 := hM.mulVec_eigenfunction i
    rw [h1, mulVec_add, Pi.add_apply, mulVec_flipAll]
    change (twistedMatrix _ a b *ᵥ e) U + (twistedMatrix _ a b *ᵥ e) (flipAll U) = _
    rw [he, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have h1 := h i₀ hi₀ o ho1 ho2
  have h2 : form (periodicMatrix l a b) o = hM.eigenvalues i * ∑ U, o U ^ 2 := by
    rw [form, ho3, mul_sum]
    exact sum_congr rfl fun U _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [h2] at h1
  have h3 : 2 * hM.realCoefficient f i = ∑ U, o U * f U := by
    have h4 : ∑ U, e (flipAll U) * f U = ∑ U, e U * f U := by
      rw [← sum_flipAll]
      simp only [flipAll_flipAll, hf]
    rw [Matrix.IsHermitian.realCoefficient]
    simp only [ho, add_mul, sum_add_distrib, h4]
    ring
  rcases (sum_nonneg fun U _ ↦ sq_nonneg (o U) : 0 ≤ ∑ U, o U ^ 2).eq_or_lt with h4 | h4
  · left
    have h5 : ∀ U, o U = 0 := fun U ↦ by
      have h6 := (sum_eq_zero_iff_of_nonneg fun U _ ↦ sq_nonneg (o U)).1 h4.symm U (mem_univ U)
      exact pow_eq_zero_iff two_ne_zero |>.1 h6
    simp only [h5, zero_mul, sum_const_zero] at h3
    linarith
  · right
    exact le_of_mul_le_mul_right h1 h4

/-- The energy of an even function. -/
theorem HasEvenGap.form_even_le {a b g : ℝ} (h : HasEvenGap l a b g) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)
    {f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ} (hf : ∀ U, f (flipAll U) = f U) :
    form (periodicMatrix l a b) f ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀ * ∑ U, f U ^ 2 -
        g * (∑ U, f U ^ 2 -
          (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient f i₀ ^ 2) := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  rw [form, hM.sum_mul_mulVec, hM.sum_sq, ← add_sum_erase _ _ (mem_univ i₀),
    ← add_sum_erase univ (fun i ↦ hM.realCoefficient f i ^ 2) (mem_univ i₀)]
  have h1 : ∑ i ∈ univ.erase i₀, hM.eigenvalues i * hM.realCoefficient f i ^ 2 ≤
      (hM.eigenvalues i₀ - g) * ∑ i ∈ univ.erase i₀, hM.realCoefficient f i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rcases h.coefficient_eq_zero_or hb hi₀ hf (ne_of_mem_erase hi) with h1 | h1
    · rw [h1]
      simp
    · exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  linarith

theorem sum_eigenfunction_sq (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂) :
    ∑ U, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2 = 1 := by
  have h1 := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).sum_eigenfunction_mul i₀ i₀
  rw [ite_eq_left rfl] at h1
  rw [← h1]
  exact sum_congr rfl fun U _ ↦ sq _

/-- **Even functions at two times** are almost independent. -/
theorem HasEvenGap.groundTwo_le {a b g : ℝ} (h : HasEvenGap l a b g) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀) {J : ℝ} (hJ : 0 ≤ J)
    {Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ} (hΦ : ∀ U, Φ (flipAll U) = Φ U)
    (hΦ1 : ∀ U, Φ U ^ 2 ≤ 1) (hΨ1 : ∀ U, Ψ U ^ 2 ≤ 1) :
    groundTwo l a b i₀ J Φ Ψ ≤
      (∑ U, Φ U * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2) *
        (∑ U, Ψ U * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2) +
          Real.exp (-(g * J)) := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have heven := (twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀).2
  set v := hM.eigenfunction i₀ with hv
  set A := hM.realCoefficient (fun U ↦ Φ U * v U) with hA
  set B := hM.realCoefficient (fun U ↦ Ψ U * v U) with hB
  have hnorm : ∀ Φ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, (∀ U, Φ U ^ 2 ≤ 1) →
      ∑ i, hM.realCoefficient (fun U ↦ Φ U * v U) i ^ 2 ≤ 1 := fun Φ h1 ↦ by
    rw [← hM.sum_sq, ← sum_eigenfunction_sq a b i₀]
    refine sum_le_sum fun U _ ↦ ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (h1 U)
  have htop : ∀ Φ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ,
      hM.realCoefficient (fun U ↦ Φ U * v U) i₀ = ∑ U, Φ U * v U ^ 2 := fun Φ ↦
    sum_congr rfl fun U _ ↦ by rw [← hv]; ring
  have hE0 : 0 ≤ Real.exp (-(g * J)) := (Real.exp_pos _).le
  rw [groundTwo, ← add_sum_erase _ _ (mem_univ i₀)]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [sub_self, mul_zero, Real.exp_zero, one_mul, htop, htop]
  · have h1 : ∀ i ∈ univ.erase i₀, Real.exp (J * (hM.eigenvalues i - hM.eigenvalues i₀)) *
        (A i * B i) ≤ Real.exp (-(g * J)) * ((A i ^ 2 + B i ^ 2) / 2) := fun i hi ↦ by
      rcases h.coefficient_eq_zero_or hb hi₀ (f := fun U ↦ Φ U * v U)
        (fun U ↦ by rw [hΦ, heven U]) (ne_of_mem_erase hi) with h2 | h2
      · have h3 : A i = 0 := h2
        rw [h3, zero_mul, mul_zero]
        positivity
      · have h3 : Real.exp (J * (hM.eigenvalues i - hM.eigenvalues i₀)) ≤ Real.exp (-(g * J)) :=
          Real.exp_le_exp.2 (by nlinarith)
        calc _ ≤ Real.exp (J * (hM.eigenvalues i - hM.eigenvalues i₀)) *
              ((A i ^ 2 + B i ^ 2) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              nlinarith [sq_nonneg (A i - B i)]
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, ← sum_div, sum_add_distrib]
    refine mul_le_of_le_one_right hE0 ?_
    have h2 : ∀ C : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, ∑ i ∈ univ.erase i₀, C i ^ 2 ≤ ∑ i, C i ^ 2 :=
      fun C ↦ sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h3 := (h2 A).trans (hnorm Φ hΦ1)
    have h4 := (h2 B).trans (hnorm Ψ hΨ1)
    linarith

/-! ### Two spins in the ground state -/

section Pair

variable {a b : ℝ} {i₀ : (Fin 2 → ZMod l) → ℤ₂}

theorem sq_pairSign (p q : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) :
    pairSign p q U ^ 2 = 1 := by
  rw [pairSign]
  rcases GroupElement.sgn_eq (U p) with h | h <;> rcases GroupElement.sgn_eq (U q) with h' | h' <;>
      rw [h, h'] <;>
    norm_num

theorem pairSign_flipAll (p q : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) :
    pairSign p q (flipAll U) = pairSign p q U := by
  have h : ∀ p, sgn (flipAll U p) = -sgn (U p) := fun p ↦ signR_ofAdd_mul _
  rw [pairSign, pairSign, h, h]
  ring

theorem groundPair_comm (p q : Fin 2 → ZMod l) :
    groundPair l a b i₀ p q = groundPair l a b i₀ q p := by
  simp only [groundPair, pairSign, mul_comm]

theorem groundPair_self (p : Fin 2 → ZMod l) : groundPair l a b i₀ p p = 1 := by
  rw [groundPair, ← sum_eigenfunction_sq a b i₀]
  refine sum_congr rfl fun U _ ↦ ?_
  have h1 := sq_pairSign p p U
  rcases GroupElement.sgn_eq (U p) with h | h <;> simp [pairSign, h]

theorem groundPair_le_one (p q : Fin 2 → ZMod l) : groundPair l a b i₀ p q ≤ 1 := by
  rw [groundPair, ← sum_eigenfunction_sq a b i₀]
  refine sum_le_sum fun U _ ↦ mul_le_of_le_one_left (sq_nonneg _) ?_
  have h1 := sq_pairSign p q U
  nlinarith [sq_nonneg (pairSign p q U - 1)]

variable (ha : 0 ≤ a) (hb : 0 < b)
  (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)

include ha hb hi₀

theorem groundPair_nonneg (p q : Fin 2 → ZMod l) : 0 ≤ groundPair l a b i₀ p q := by
  refine ge_of_tendsto (tendsto_thermalPair hb hi₀ p q) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact ge_of_tendsto' (tendsto_timePair a b hT p q) fun m ↦
    timePair_nonneg (stepTime_pos b m).le (stepTime_lt_one hb m) (by positivity) _ _

theorem groundPair_mul_le (p q r : Fin 2 → ZMod l) :
    groundPair l a b i₀ p q * groundPair l a b i₀ q r ≤ groundPair l a b i₀ p r := by
  refine le_of_tendsto_of_tendsto ((tendsto_thermalPair hb hi₀ p q).mul
    (tendsto_thermalPair hb hi₀ q r)) (tendsto_thermalPair hb hi₀ p r) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact le_of_tendsto_of_tendsto' ((tendsto_timePair a b hT p q).mul (tendsto_timePair a b hT q r))
    (tendsto_timePair a b hT p r) fun m ↦
      timePair_mul_le (stepTime_pos b m).le (stepTime_lt_one hb m) (by positivity) _ _ _

omit ha in
/-- **The symmetries of the lattice.** -/
theorem groundPair_symm (π : Equiv.Perm (Fin 2 → ZMod l))
    (hπ : ∀ U : (Fin 2 → ZMod l) → ℤ₂, isingPotential (fun _ ↦ 1) a (fun p ↦ U (π p)) =
      isingPotential (fun _ ↦ 1) a U) (p q : Fin 2 → ZMod l) :
    groundPair l a b i₀ (π p) (π q) = groundPair l a b i₀ p q := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  set P : Equiv.Perm ((Fin 2 → ZMod l) → ℤ₂) := π.symm.arrowCongr (Equiv.refl _) with hP
  have hPa : ∀ U, P U = fun p ↦ U (π p) := fun U ↦ rfl
  have h1 := hM.top_comp_eq (twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀).1
    (twistedMatrix_nonneg _ a hb.le) P fun U U' ↦ by
      rw [hPa, hPa]
      simp only [twistedMatrix, GroupFold.realEnergy, Matrix.of_apply, hπ]
      have h2 : ((fun p ↦ U (π p)) = fun p ↦ U' (π p)) ↔ U = U' :=
        ⟨fun h ↦ P.injective h, fun h ↦ by rw [h]⟩
      have h3 : ∑ e, (if ∀ e' ≠ e, U (π e') = U' (π e') then
          ClassHeat.laplace (cyclicWeight 2) (U (π e) * (U' (π e))⁻¹) else 0) =
          ∑ e, if ∀ e' ≠ e, U e' = U' e' then
            ClassHeat.laplace (cyclicWeight 2) (U e * (U' e)⁻¹) else 0 := by
        rw [← Equiv.sum_comp π (fun e ↦ if ∀ e' ≠ e, U e' = U' e' then
          ClassHeat.laplace (cyclicWeight 2) (U e * (U' e)⁻¹) else 0)]
        refine sum_congr rfl fun e _ ↦ ?_
        have h4 : (∀ e' ≠ e, U (π e') = U' (π e')) ↔ ∀ e' ≠ π e, U e' = U' e' := by
          refine ⟨fun h e' he' ↦ ?_, fun h e' he' ↦ h (π e') fun h1 ↦ he' (π.injective h1)⟩
          have h5 := h (π.symm e') fun h1 ↦ he' (by rw [← h1, π.apply_symm_apply])
          rwa [π.apply_symm_apply] at h5
        simp only [h4]
      rw [h3]
      simp only [h2]
  rw [groundPair, groundPair, ← Equiv.sum_comp P fun U ↦ pairSign p q U *
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U ^ 2]
  refine sum_congr rfl fun U _ ↦ ?_
  exact congrArg₂ (· * ·) rfl (congrArg (· ^ 2) (h1 U).symm)

end Pair

/-! ### The symmetries of the square lattice -/

theorem isingPotential_eq (a : ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) :
    isingPotential (fun _ ↦ 1) a U = -(a * ∑ ν : Fin 2, ∑ x : Fin 2 → ZMod l,
      (1 - sgn (U x) * sgn (U (x + Pi.single ν 1)))) := by
  rw [isingPotential, Fintype.sum_prod_type, sum_comm]
  simp [sgnR]

theorem sum_links_comp (π : Equiv.Perm (Fin 2 → ZMod l)) (U : (Fin 2 → ZMod l) → ℤ₂) {ν μ : Fin 2}
    (h : ∀ x, π (x + Pi.single ν 1) = π x + Pi.single μ 1) :
    ∑ x : Fin 2 → ZMod l, (1 - sgn (U (π x)) * sgn (U (π (x + Pi.single ν 1)))) =
      ∑ x : Fin 2 → ZMod l, (1 - sgn (U x) * sgn (U (x + Pi.single μ 1))) := by
  exact Fintype.sum_equiv π _ _ fun x ↦ by rw [h]

theorem isingPotential_add (a : ℝ) (d : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) :
    isingPotential (fun _ ↦ 1) a (fun p ↦ U (Equiv.addRight d p)) =
      isingPotential (fun _ ↦ 1) a U := by
  rw [isingPotential_eq, isingPotential_eq]
  congr 2
  exact sum_congr rfl fun ν _ ↦ sum_links_comp _ U fun x ↦ add_right_comm _ _ _

/-- The reflection of the coordinate `ν`. -/
def reflectAxis (ν : Fin 2) : Equiv.Perm (Fin 2 → ZMod l) :=
  Function.Involutive.toPerm (fun p ↦ Function.update p ν (-p ν)) fun p ↦ by simp

theorem reflectAxis_apply (ν : Fin 2) (p : Fin 2 → ZMod l) :
    reflectAxis ν p = Function.update p ν (-p ν) := rfl

theorem isingPotential_reflectAxis (a : ℝ) (ν : Fin 2) (U : (Fin 2 → ZMod l) → ℤ₂) :
    isingPotential (fun _ ↦ 1) a (fun p ↦ U (reflectAxis ν p)) =
      isingPotential (fun _ ↦ 1) a U := by
  rw [isingPotential_eq, isingPotential_eq]
  congr 2
  refine sum_congr rfl fun μ _ ↦ ?_
  by_cases h : μ = ν
  · subst h
    have h1 : ∀ x : Fin 2 → ZMod l, reflectAxis μ (x + Pi.single μ 1) + Pi.single μ 1 =
        reflectAxis μ x := fun x ↦ by
      funext i
      by_cases hi : i = μ
      · rw [Pi.add_apply, reflectAxis_apply, reflectAxis_apply, hi, Function.update_self,
          Function.update_self, Pi.add_apply, Pi.single_eq_same]
        ring
      · rw [Pi.add_apply, reflectAxis_apply, reflectAxis_apply, Function.update_of_ne hi,
          Function.update_of_ne hi, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, add_zero]
    refine Eq.trans ?_ (Equiv.sum_comp ((Equiv.addRight (Pi.single μ 1)).trans (reflectAxis μ))
      fun x ↦ 1 - sgn (U x) * sgn (U (x + Pi.single μ 1)))
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.trans_apply, Equiv.coe_addRight, h1, mul_comm (sgn (U (reflectAxis μ x)))]
  · have h1 : ∀ x : Fin 2 → ZMod l, reflectAxis ν (x + Pi.single μ 1) =
        reflectAxis ν x + Pi.single μ 1 := fun x ↦ by
      funext i
      rw [Pi.add_apply, reflectAxis_apply, reflectAxis_apply]
      by_cases hi : i = ν
      · rw [hi, Function.update_self, Function.update_self, Pi.add_apply,
          Pi.single_eq_of_ne (Ne.symm h), add_zero, add_zero]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.add_apply]
    exact sum_links_comp _ U h1

/-- The exchange of the axes. -/
def swapAxes : Equiv.Perm (Fin 2 → ZMod l) :=
  Function.Involutive.toPerm (fun p i ↦ p (i + 1)) fun p ↦ funext fun i ↦
    congrArg p ((by decide : ∀ i : Fin 2, i + 1 + 1 = i) i)

theorem swapAxes_apply (p : Fin 2 → ZMod l) (i : Fin 2) : swapAxes p i = p (i + 1) := rfl

theorem isingPotential_swapAxes (a : ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) :
    isingPotential (fun _ ↦ 1) a (fun p ↦ U (swapAxes p)) = isingPotential (fun _ ↦ 1) a U := by
  rw [isingPotential_eq, isingPotential_eq]
  congr 2
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Fin 2)) fun ν ↦ ∑ x : Fin 2 → ZMod l,
    (1 - sgn (U x) * sgn (U (x + Pi.single ν 1))))
  refine sum_congr rfl fun ν _ ↦ ?_
  have h1 : ∀ x : Fin 2 → ZMod l, swapAxes (x + Pi.single ν 1) =
      swapAxes x + Pi.single (ν + 1) 1 := fun x ↦ by
    funext i
    rw [swapAxes_apply, Pi.add_apply, Pi.add_apply, swapAxes_apply]
    have h2 : ∀ ν i : Fin 2, i + 1 = ν ↔ i = ν + 1 := by decide
    simp only [Pi.single_apply, h2]
  exact sum_links_comp _ U h1

/-! ### All pairs of spins -/

/-- **All distances from the even ones**, on a circle of odd length. -/
theorem le_of_even_distances {K : ℕ} (hK : 2 ≤ K) {D : ZMod (2 * K + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hneg : ∀ z, D (-z) = D z) (hadd : ∀ z z', D z * D z' ≤ D (z + z'))
    (heven : ∀ r < K, η ≤ D ((2 * r : ℕ) : ZMod (2 * K + 1))) (z : ZMod (2 * K + 1)) :
    η ^ 2 ≤ D z := by
  have h1 : ∀ n : ℕ, Even n → n ≤ 2 * K → η ^ 2 ≤ D (n : ZMod (2 * K + 1)) := by
    rintro n ⟨r, rfl⟩ hn
    rw [← two_mul]
    by_cases hr : r < K
    · exact (pow_le_of_le_one hη hη1 two_ne_zero).trans (heven r hr)
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      have h2 : r = K' + 1 := by omega
      have h3 := heven K' (by omega)
      have h4 := heven 1 (by omega)
      have h5 := hadd ((2 * K' : ℕ) : ZMod (2 * (K' + 1) + 1)) ((2 * 1 : ℕ) : ZMod _)
      rw [← Nat.cast_add] at h5
      rw [h2, sq]
      exact (mul_le_mul h3 h4 hη (hη.trans h3)).trans h5
  have hlt := ZMod.val_lt z
  have hz : ((z.val : ℕ) : ZMod (2 * K + 1)) = z := ZMod.natCast_zmod_val z
  rcases Nat.even_or_odd z.val with h2 | h2
  · rw [← hz]
    exact h1 _ h2 (by omega)
  · have h3 : ((2 * K + 1 - z.val : ℕ) : ZMod (2 * K + 1)) = -z := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, hz, zero_sub]
    rw [← hneg, ← h3]
    refine h1 _ ?_ (by obtain ⟨k, hk⟩ := h2; omega)
    obtain ⟨k, hk⟩ := h2
    exact ⟨K - k, by omega⟩

/-- **All pairs of spins are correlated** if the finite criterion fails and the even states have a
gap. -/
theorem pow_le_groundPair {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    {K : ℕ} (hK : 2 ≤ K) {i₀ : (Fin 2 → ZMod (2 * K + 1)) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := 2 * K + 1) (fun _ ↦ 1) a
      (-(2 * β))).eigenvalues i ≤ (isHermitian_twistedMatrix (l := 2 * K + 1) (fun _ ↦ 1) a
        (-(2 * β))).eigenvalues i₀) {g : ℝ} (hgap : HasEvenGap (2 * K + 1) a (-(2 * β)) g)
    {J : ℕ} (hJ : 0 < J)
    (hgJ : Real.exp (-(g * J)) ≤ (1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2)) ^ 2 / 2) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ Real.exp (-(2 * -(2 * β) * J)) /
      (96 * ((2 * K + 1 : ℕ) : ℝ) ^ 2 * J * (a + 1)))
    (hθ2 : θ ≤ (1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2)) ^ 2 / 2) (p q : Fin 2 → ZMod (2 * K + 1)) :
    θ ^ 8 ≤ groundPair (2 * K + 1) a (-(2 * β)) i₀ p q := by
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  set c := groundPair (2 * K + 1) a b i₀ with hc
  have hl1 : (1 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * K + 1)
  have hθle : θ ≤ 1 := by
    refine hθ2.trans ?_
    have h1 : 1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h2 : (1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  -- a long time
  by_cases hlong : ∃ d, 1 / (8 * ((2 * K + 1 : ℕ) : ℝ) ^ 2) ≤
      groundTwo (2 * K + 1) a b i₀ J (oneSign 0) (oneSign d)
  · obtain ⟨d, hd⟩ := hlong
    have h1 := pow_le_pow_left₀ (by positivity) hd 2
    have h2 := sq_groundTwo_le ha hb hi₀ hJ d p q
    have h3 := hgap.groundTwo_le hb hi₀ (Nat.cast_nonneg J) (Φ := pairSign p q)
      (Ψ := pairSign (d + p) (d + q)) (pairSign_flipAll p q) (fun U ↦ (sq_pairSign _ _ U).le)
        fun U ↦ (sq_pairSign _ _ U).le
    have h4 : c p q * c (d + p) (d + q) ≤ c p q :=
      mul_le_of_le_one_right (groundPair_nonneg ha hb hi₀ p q) (groundPair_le_one _ _)
    have h5 : groundTwo (2 * K + 1) a b i₀ J (pairSign p q) (pairSign (d + p) (d + q)) ≤
        c p q * c (d + p) (d + q) + Real.exp (-(g * J)) := h3
    have h6 : θ ≤ c p q := by linarith
    exact (pow_le_of_le_one hθ hθle (by norm_num)).trans h6
  -- the sides of the boxes
  have hside : ∀ r < K, ∃ p : Fin 2 → ZMod (2 * K + 1), (∃ μ, p μ = r ∨ p μ = -r) ∧ θ ≤ c 0 p :=
    fun r hr ↦ by
      obtain ⟨p, hp, h1⟩ := (exists_side_or_long_time ha hβ hno (2 * K + 1) hi₀ hr
        (by omega : 2 * K ≤ 2 * K + 1) hJ).resolve_right hlong
      exact ⟨p, hp, hθ1.trans h1⟩
  have hmul := groundPair_mul_le (l := 2 * K + 1) ha hb hi₀
  have htrans : ∀ d p q : Fin 2 → ZMod (2 * K + 1), c (p + d) (q + d) = c p q := fun d p q ↦
    groundPair_symm hb hi₀ (Equiv.addRight d) (isingPotential_add a d) p q
  have hneg : ∀ p : Fin 2 → ZMod (2 * K + 1), c 0 (-p) = c 0 p := fun p ↦ by
    have h1 := htrans p 0 (-p)
    rw [zero_add, neg_add_cancel] at h1
    rw [← h1]
    exact groundPair_comm _ _
  have hadd : ∀ p q : Fin 2 → ZMod (2 * K + 1), c 0 p * c 0 q ≤ c 0 (p + q) := fun p q ↦ by
    have h1 := htrans p 0 q
    rw [zero_add] at h1
    rw [← h1, add_comm p q]
    exact hmul 0 p (q + p)
  set D : ZMod (2 * K + 1) → ℝ := fun z ↦ c 0 (Pi.single 0 z) with hD
  have hD1 : ∀ z, c 0 (Pi.single 1 z) = D z := fun z ↦ by
    have h1 := groundPair_symm hb hi₀ swapAxes (isingPotential_swapAxes a) 0 (Pi.single 0 z)
    have h2 : swapAxes (0 : Fin 2 → ZMod (2 * K + 1)) = 0 := rfl
    have h3 : swapAxes (Pi.single 0 z : Fin 2 → ZMod (2 * K + 1)) = Pi.single 1 z := by
      funext i
      rw [swapAxes_apply]
      fin_cases i <;> simp
    rw [h2, h3] at h1
    exact h1
  have hDμ : ∀ (μ : Fin 2) z, c 0 (Pi.single μ z) = D z := fun μ z ↦ by
    fin_cases μ
    · rfl
    · exact hD1 z
  have hDneg : ∀ z, D (-z) = D z := fun z ↦ by
    simp only [hD]
    rw [Pi.single_neg, hneg]
  have hDadd : ∀ z z', D z * D z' ≤ D (z + z') := fun z z' ↦ by
    simp only [hD]
    rw [Pi.single_add]
    exact hadd _ _
  have hDeven : ∀ r < K, θ ^ 2 ≤ D ((2 * r : ℕ) : ZMod (2 * K + 1)) := fun r hr ↦ by
    obtain ⟨p, ⟨μ, hμ⟩, hp⟩ := hside r hr
    have h1 := groundPair_symm hb hi₀ (reflectAxis (μ + 1)) (isingPotential_reflectAxis a (μ + 1))
      0 p
    have h2 : reflectAxis (μ + 1) (0 : Fin 2 → ZMod (2 * K + 1)) = 0 := by
      rw [reflectAxis_apply]
      simp
    rw [h2] at h1
    have h3 : p + reflectAxis (μ + 1) p = Pi.single μ (2 * p μ) := by
      have hne : μ + 1 ≠ μ := (by decide : ∀ ν : Fin 2, ν + 1 ≠ ν) μ
      funext i
      rcases (by decide : ∀ μ i : Fin 2, i = μ ∨ i = μ + 1) μ i with rfl | rfl
      · rw [Pi.add_apply, reflectAxis_apply, Function.update_of_ne hne.symm, Pi.single_eq_same]
        exact (two_mul (p i)).symm
      · rw [Pi.add_apply, reflectAxis_apply, Function.update_self, Pi.single_eq_of_ne hne,
          add_neg_cancel]
    have h4 := hadd p (reflectAxis (μ + 1) p)
    rw [h3, hDμ, show c 0 (reflectAxis (μ + 1) p) = c 0 p from h1] at h4
    have h5 : D (2 * p μ) = D ((2 * r : ℕ) : ZMod (2 * K + 1)) := by
      rcases hμ with h | h
      · rw [h]
        push_cast
        rfl
      · rw [h, mul_neg, hDneg]
        push_cast
        rfl
    rw [← h5, sq]
    exact (mul_le_mul hp hp hθ (hθ.trans hp)).trans h4
  have hall := le_of_even_distances hK (sq_nonneg θ) (pow_le_one₀ hθ hθle) hDneg hDadd hDeven
  have h1 := htrans p 0 (q - p)
  rw [zero_add, sub_add_cancel] at h1
  have h2 : q - p = Pi.single 0 ((q - p) 0) + Pi.single 1 ((q - p) 1) := by
    funext i
    fin_cases i <;> simp
  rw [h1, h2]
  refine le_trans ?_ (hadd _ _)
  rw [hD1]
  have h3 := hall ((q - p) 0)
  have h4 := hall ((q - p) 1)
  calc θ ^ 8 = (θ ^ 2) ^ 2 * (θ ^ 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul h3 h4 (by positivity) ((by positivity : 0 ≤ (θ ^ 2) ^ 2).trans h3)

end LGT.Ising

end
