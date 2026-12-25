/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.LevelLimit
import LGTLean.Models.Orbifold.GaugeInvariantLevels
import LGTLean.Models.TransferMatrix.SmoothExpansion

/-!
# The transfer matrix of an anisotropic lattice gauge theory

In temporal gauge the transfer matrix of a lattice gauge theory with time step `τ`, temporal weight
`w τ` and spatial potential `S` is the integral operator on `L²(SU(N)^L)` with the kernel
`exp (-τ S(U') / 2) ∏_l w τ (U'_l U_l⁻¹) exp (-τ S(U) / 2)` (`LGT.TransferMatrix.transferKernel`).
Its eigenvalues, in decreasing order, are given by the max-min principle
(`LGT.TransferMatrix.transferEigenvalue`), here on real gauge-invariant functions.

`(1 - T) / τ` is a sum of a potential term and the kinetic form of the function multiplied by
`exp (-τ S / 2)` (`LGT.TransferMatrix.transferEnergy_eq`), so its min-max values determine the
eigenvalues (`LGT.TransferMatrix.transferEigenvalue_eq`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold Digitization

/-! ### Quadratic forms given by integrals -/

section Quadratic

variable {X Ξ : Type*}

/-- The integral of an expression that is quadratic in the coefficients. -/
theorem integral_combo_sq {ι : Type*} [Fintype ι] [MeasurableSpace Ξ] (ρ : Measure Ξ) (c : ι → ℝ)
    {Q : Ξ → ℝ} {b : ι → ι → Ξ → ℝ} (hQ : ∀ ξ, Q ξ = ∑ i, ∑ j, c i * c j * b i j ξ)
    (hb : ∀ i j, Integrable (b i j) ρ) : ∫ ξ, Q ξ ∂ρ = ∑ i, ∑ j, c i * c j * ∫ ξ, b i j ξ ∂ρ := by
  simp only [hQ]
  have hi : ∀ i j, Integrable (fun ξ ↦ c i * c j * b i j ξ) ρ := fun i j ↦ (hb i j).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

theorem isQuadratic_add {𝒜 : Set (X → ℝ)} {q q' : (X → ℝ) → ℝ} {B B' : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsQuadratic 𝒜 q B) (h' : IsQuadratic 𝒜 q' B') :
    IsQuadratic 𝒜 (fun f ↦ q f + q' f) fun f g ↦ B f g + B' f g where
  nonneg f := add_nonneg (h.nonneg f) (h'.nonneg f)
  const_mul c f := by rw [h.const_mul, h'.const_mul]; ring
  combo c f hf := by
    rw [h.combo c f hf, h'.combo c f hf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The bilinear form of a quadratic form, by polarization. -/
theorem bilin_eq {𝒜 : Set (X → ℝ)} {q : (X → ℝ) → ℝ} {B : (X → ℝ) → (X → ℝ) → ℝ}
    (h : IsQuadratic 𝒜 q B) (hB : ∀ f g, B f g = B g f) {f g : X → ℝ} (hf : f ∈ 𝒜) (hg : g ∈ 𝒜) :
    B f g = 1 / 4 * (q (combo ![1, 1] ![f, g]) - q (combo ![1, -1] ![f, g])) := by
  have hm : ∀ i : Fin 2, (![f, g] : Fin 2 → X → ℝ) i ∈ 𝒜 := fun i ↦ by fin_cases i <;> assumption
  rw [h.combo _ _ hm, h.combo _ _ hm]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hB g f]; ring

end Quadratic

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {w : ℝ → specialUnitaryGroup n ℂ → ℝ} {S : (L → Matrix n n ℂ) → ℝ}

/-! ### The transfer matrix -/

/-- **The kernel of the transfer matrix**, symmetrized between the two time slices. -/
def transferKernel (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ)
    (U' U : L → specialUnitaryGroup n ℂ) : ℝ :=
  Real.exp (-(τ / 2 * S (coeLinks U'))) * (∏ l, w τ (U' l * (U l)⁻¹)) *
    Real.exp (-(τ / 2 * S (coeLinks U)))

/-- The quadratic form `⟨f, T f⟩` of the transfer matrix. -/
def transferForm (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ)
    (f : (L → specialUnitaryGroup n ℂ) → ℝ) : ℝ :=
  ∫ U, ∫ U', f U' * transferKernel w S τ U' U * f U ∂(haarLinks ν L) ∂(haarLinks ν L)

/-- The squared norm in `L²(SU(N)^L)`. -/
def linkNorm (f : (L → specialUnitaryGroup n ℂ) → ℝ) : ℝ := ∫ U, f U ^ 2 ∂(haarLinks ν L)

variable {V : Type*} [Fintype V] (Γ : Lattice V L)

/-- Square-integrable functions on `SU(N)^L` that obey the Gauss law. -/
def gaugeL2 : Set ((L → specialUnitaryGroup n ℂ) → ℝ) :=
  {f | Measurable f ∧ Integrable (fun U ↦ f U ^ 2) (haarLinks ν L) ∧
    ∀ (k : V → specialUnitaryGroup n ℂ) U, f (GroupElement.gaugeAct (Λ := Γ) k U) = f U}

/-- **The `k`-th eigenvalue of the transfer matrix** with the Gauss law, counted from zero in
decreasing order, by the max-min principle: the supremum of the `λ` for which there is a space of
dimension `k + 1` of gauge-invariant functions with `⟨f, T f⟩ ≥ λ ‖f‖²`. -/
def transferEigenvalue (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ)
    (k : ℕ) : ℝ :=
  sSup {r | ∃ ψ : Fin (k + 1) → (L → specialUnitaryGroup n ℂ) → ℝ, (∀ i, ψ i ∈ gaugeL2 ν Γ) ∧
    (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < linkNorm ν (combo c ψ)) ∧
      ∀ c : Fin (k + 1) → ℝ, r * linkNorm ν (combo c ψ) ≤ transferForm ν w S τ (combo c ψ)}

/-- The function multiplied by `exp (-τ S / 2)`. -/
def halfStep (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ) (f : (L → specialUnitaryGroup n ℂ) → ℝ)
    (U : L → specialUnitaryGroup n ℂ) : ℝ := Real.exp (-(τ / 2 * S (coeLinks U))) * f U

/-- The potential term `(1 - exp (-τ S)) / τ`. -/
def stepPotential (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ) (U : L → specialUnitaryGroup n ℂ) : ℝ :=
  (1 - Real.exp (-(τ * S (coeLinks U)))) / τ

/-- The potential part of the energy form of the transfer matrix. -/
def stepPotentialForm (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ)
    (f : (L → specialUnitaryGroup n ℂ) → ℝ) : ℝ :=
  ∫ U, stepPotential S τ U * f U ^ 2 ∂(haarLinks ν L)

/-- **The energy form of the transfer matrix**, the form of `(1 - T) / τ`. -/
def transferEnergy (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (S : (L → Matrix n n ℂ) → ℝ) (τ : ℝ)
    (f : (L → specialUnitaryGroup n ℂ) → ℝ) : ℝ :=
  stepPotentialForm ν S τ f + kineticForm ν w τ (halfStep S τ f)

section Basic

variable {f : (L → specialUnitaryGroup n ℂ) → ℝ} {τ : ℝ}

theorem stepPotential_nonneg (hS : ∀ Y, 0 ≤ S Y) (hτ : 0 < τ) (U : L → specialUnitaryGroup n ℂ) :
    0 ≤ stepPotential S τ U := by
  refine div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) hτ.le
  have := mul_nonneg hτ.le (hS (coeLinks U)); linarith

theorem stepPotential_le (hτ : 0 < τ) (U : L → specialUnitaryGroup n ℂ) :
    stepPotential S τ U ≤ S (coeLinks U) := by
  rw [stepPotential, div_le_iff₀ hτ]
  have := Real.add_one_le_exp (-(τ * S (coeLinks U)))
  linarith

theorem continuous_stepPotential (hSc : Continuous S) (τ : ℝ) :
    Continuous (stepPotential (n := n) (L := L) S τ) := by
  have h : Continuous fun U : L → specialUnitaryGroup n ℂ ↦ S (coeLinks U) :=
    hSc.comp continuous_coeLinks
  exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul h).neg)).div_const _

theorem measurable_halfStep (hSc : Continuous S) (hf : Measurable f) :
    Measurable (halfStep S τ f) := by
  have h : Continuous fun U : L → specialUnitaryGroup n ℂ ↦ S (coeLinks U) :=
    hSc.comp continuous_coeLinks
  exact (Real.continuous_exp.comp (continuous_const.mul h).neg).measurable.mul hf

theorem halfStep_sq_le (hS : ∀ Y, 0 ≤ S Y) (hτ : 0 < τ) (U : L → specialUnitaryGroup n ℂ) :
    halfStep S τ f U ^ 2 ≤ f U ^ 2 := by
  have h1 : Real.exp (-(τ / 2 * S (coeLinks U))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg (half_pos hτ).le (hS (coeLinks U)); linarith)
  rw [halfStep, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le h1)

theorem integrable_halfStep_sq (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (hτ : 0 < τ)
    (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) (haarLinks ν L)) :
    Integrable (fun U ↦ halfStep S τ f U ^ 2) (haarLinks ν L) :=
  hf2.mono' ((measurable_halfStep hSc hf).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact halfStep_sq_le hS hτ U)

theorem halfStep_combo {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (ψ : ι → (L → specialUnitaryGroup n ℂ) → ℝ) :
    halfStep S τ (combo c ψ) = combo c fun i ↦ halfStep S τ (ψ i) := funext fun U ↦ by
  simp only [halfStep, combo, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem combo_mem_gaugeL2 {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {ψ : ι → (L → specialUnitaryGroup n ℂ) → ℝ} (h : ∀ i, ψ i ∈ gaugeL2 ν Γ) :
    combo c ψ ∈ gaugeL2 ν Γ := by
  have hm : Measurable (combo c ψ) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (h i).1.const_mul (c i)
  refine ⟨hm, ?_, fun k U ↦ by simp only [combo, (h _).2.2 k U]⟩
  have hi : Integrable (fun U ↦ (Fintype.card ι : ℝ) * ∑ i, c i ^ 2 * ψ i U ^ 2)
      (haarLinks ν L) :=
    (integrable_finsetSum _ fun i _ ↦ (h i).2.1.const_mul _).const_mul _
  refine hi.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ c i * ψ i U)
  simp only [mul_pow] at this
  rwa [Finset.card_univ] at this

theorem halfStep_mem_gaugeL2 (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (hSi : ∀ (k : V → specialUnitaryGroup n ℂ) U,
      S (coeLinks (GroupElement.gaugeAct (Λ := Γ) k U)) = S (coeLinks U)) (hτ : 0 < τ)
    (hf : f ∈ gaugeL2 ν Γ) : halfStep S τ f ∈ gaugeL2 ν Γ :=
  ⟨measurable_halfStep hSc hf.1, integrable_halfStep_sq ν hS hSc hτ hf.1 hf.2.1, fun k U ↦ by
    rw [halfStep, hSi, hf.2.2, halfStep]⟩

end Basic

variable [ν.IsHaarMeasure]

theorem integrable_mul_translate_sq {f : (L → specialUnitaryGroup n ℂ) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun U ↦ f U ^ 2) (haarLinks ν L)) (V : L → specialUnitaryGroup n ℂ) :
    Integrable (fun U ↦ f (V * U) * f U) (haarLinks ν L) := by
  have h1 := (integrable_translate_sq hf hf2 V).1
  refine (h1.add hf2).mono' ((hf.comp (measurable_const_mul V)).mul hf).aestronglyMeasurable
    (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs]
  change |f (V * U) * f U| ≤ f (V * U) ^ 2 + f U ^ 2
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (f (V * U) + f U)],
    by nlinarith [sq_nonneg (f (V * U) - f U)]⟩

/-- The correlation with a translate in terms of the modulus of continuity. -/
theorem integral_translate_mul {f : (L → specialUnitaryGroup n ℂ) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun U ↦ f U ^ 2) (haarLinks ν L)) (V : L → specialUnitaryGroup n ℂ) :
    ∫ U, f (V * U) * f U ∂(haarLinks ν L) =
      linkNorm ν f - 1 / 2 * shiftSq (haarLinks ν L) f V := by
  have h1 := integrable_translate_sq hf hf2 V
  have h2 := integrable_mul_translate_sq ν hf hf2 V
  have e : shiftSq (haarLinks ν L) f V = linkNorm ν f + linkNorm ν f -
      2 * ∫ U, f (V * U) * f U ∂(haarLinks ν L) := by
    have h3 : Integrable (fun U ↦ f (V * U) ^ 2 + f U ^ 2) (haarLinks ν L) := h1.1.add hf2
    rw [shiftSq, linkNorm]
    nth_rw 1 [← h1.2]
    rw [← integral_add h1.1 hf2, ← integral_const_mul, ← integral_sub h3 (h2.const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by simp only; ring)
  rw [e]; ring

theorem abs_mul_le_sub_sq (a b : ℝ) : |a * b| ≤ (a - b) ^ 2 + 2 * b ^ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (a - b / 2), sq_nonneg b]
  · nlinarith [sq_nonneg (a - 3 / 2 * b), sq_nonneg b]

/-- **The energy form is the form of `(1 - T) / τ`.** -/
theorem transferEnergy_eq (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    {τ : ℝ} (hτ : 0 < τ) {f : (L → specialUnitaryGroup n ℂ) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun U ↦ f U ^ 2) (haarLinks ν L)) :
    transferEnergy ν w S τ f = τ⁻¹ * (linkNorm ν f - transferForm ν w S τ f) := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  set h := halfStep S τ f with hh
  have hhm : Measurable h := measurable_halfStep hSc hf
  have hh2 := integrable_halfStep_sq ν hS hSc hτ hf hf2
  have hWc := hw.continuous_links (L := L) hτ
  have hsm : Measurable (shiftSq (haarLinks ν L) h) := measurable_shiftSq hhm
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hWc
  -- the transfer form as a mean over translations
  have e1 : ∀ U, ∫ U', f U' * transferKernel w S τ U' U * f U ∂(haarLinks ν L) =
      ∫ V, linkWeights w τ V * (h (V * U) * h U) ∂(haarLinks ν L) := fun U ↦ by
    rw [← integral_mul_right_eq_self _ U]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    have e : ∀ l, (V * U) l * (U l)⁻¹ = V l := fun l ↦ by rw [Pi.mul_apply, mul_inv_cancel_right]
    simp only [transferKernel, e, hh, halfStep, linkWeights]
    ring
  have hprod : Integrable (fun q : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      linkWeights w τ q.1 * (h (q.1 * q.2) * h q.2)) ((haarLinks ν L).prod (haarLinks ν L)) := by
    have i1 : Integrable (fun q : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
        (h (q.1 * q.2) - h (1 * q.2)) ^ 2) ((haarLinks ν L).prod (haarLinks ν L)) :=
      integrable_translate_prod hhm hh2 (α := fun V ↦ V) (β := fun _ ↦ 1) measurable_id
        measurable_const
    have i2 : Integrable (fun q : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
        h q.2 ^ 2) ((haarLinks ν L).prod (haarLinks ν L)) := hh2.comp_snd _
    have hm : Measurable fun q : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
        h (q.1 * q.2) * h q.2 := (hhm.comp measurable_mul).mul (hhm.comp measurable_snd)
    have i3 : Integrable (fun q : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
        h (q.1 * q.2) * h q.2) ((haarLinks ν L).prod (haarLinks ν L)) := by
      refine (i1.add (i2.const_mul 2)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      change |h (q.1 * q.2) * h q.2| ≤ (h (q.1 * q.2) - h (1 * q.2)) ^ 2 + 2 * h q.2 ^ 2
      rw [one_mul]
      exact abs_mul_le_sub_sq _ _
    exact i3.bdd_mul (c := M) (hWc.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ hM _)
  have iW : Integrable (linkWeights (L := L) w τ) (haarLinks ν L) := integrable_links ν hWc
  have iWs : Integrable (fun V ↦ linkWeights w τ V * shiftSq (haarLinks ν L) h V)
      (haarLinks ν L) := by
    refine iW.mul_bdd (c := 4 * ∫ U, h U ^ 2 ∂(haarLinks ν L)) hsm.aestronglyMeasurable
      (Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (shiftSq_nonneg _)]
    exact shiftSq_le hhm hh2 _
  have e2 : transferForm ν w S τ f = linkNorm ν h - τ * kineticForm ν w τ h := by
    rw [transferForm]
    simp only [e1]
    rw [← integral_integral_swap hprod]
    simp only [integral_const_mul, integral_translate_mul ν hhm hh2]
    have e3 : ∀ V, linkWeights w τ V * (linkNorm ν h - 1 / 2 * shiftSq (haarLinks ν L) h V) =
        linkNorm ν h * linkWeights w τ V -
          1 / 2 * (linkWeights w τ V * shiftSq (haarLinks ν L) h V) := fun V ↦ by ring
    simp only [e3]
    rw [integral_sub (iW.const_mul _) (iWs.const_mul _), integral_const_mul, integral_const_mul,
      hw.integral_links hτ, kineticForm]
    field_simp
  have e4 : stepPotentialForm ν S τ f = τ⁻¹ * (linkNorm ν f - linkNorm ν h) := by
    rw [stepPotentialForm, linkNorm, linkNorm, ← integral_sub hf2 hh2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    have e5 : Real.exp (-(τ / 2 * S (coeLinks U))) ^ 2 = Real.exp (-(τ * S (coeLinks U))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [stepPotential, hh, halfStep, mul_pow, e5]
    field_simp
  rw [transferEnergy, e2, e4]
  field_simp; ring

/-- **The eigenvalues of the transfer matrix from the min-max values of its energy form.** -/
theorem transferEigenvalue_eq (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    {τ : ℝ} (hτ : 0 < τ) {k : ℕ}
    (hne : ∃ e ψ, IsTrial (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k e ψ) :
    transferEigenvalue ν Γ w S τ k =
      1 - τ * minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k := by
  have hq0 : ∀ f : (L → specialUnitaryGroup n ℂ) → ℝ, 0 ≤ transferEnergy ν w S τ f := fun f ↦
    add_nonneg (integral_nonneg fun U ↦ mul_nonneg (stepPotential_nonneg hS hτ U) (sq_nonneg _))
      (hw.kineticForm_nonneg hτ _)
  have hiff : ∀ (r : ℝ) (ψ : Fin (k + 1) → (L → specialUnitaryGroup n ℂ) → ℝ),
      (∀ i, ψ i ∈ gaugeL2 ν Γ) → ∀ c : Fin (k + 1) → ℝ,
        (r * linkNorm ν (combo c ψ) ≤ transferForm ν w S τ (combo c ψ) ↔
          transferEnergy ν w S τ (combo c ψ) ≤ (1 - r) / τ * linkNorm ν (combo c ψ)) :=
    fun r ψ hψ c ↦ by
      have hc := combo_mem_gaugeL2 ν Γ c hψ
      rw [transferEnergy_eq ν hw hS hSc hτ hc.1 hc.2.1, div_mul_eq_mul_div, inv_mul_eq_div,
        div_le_div_iff_of_pos_right hτ]
      constructor <;> intro h <;> linarith
  refine le_antisymm (csSup_le ?_ ?_) ?_
  · obtain ⟨e, ψ, h1, h2, h3⟩ := hne
    refine ⟨1 - τ * e, ψ, h1, h2, fun c ↦ (hiff _ ψ h1 c).2 ?_⟩
    have : (1 - (1 - τ * e)) / τ = e := by field_simp; ring
    rw [this]; exact h3 c
  · rintro r ⟨ψ, h1, h2, h3⟩
    have h4 := minMax_le hq0 (e := (1 - r) / τ) (ψ := ψ) ⟨h1, h2, fun c ↦ (hiff r ψ h1 c).1 (h3 c)⟩
    rw [le_div_iff₀ hτ] at h4
    linarith
  · have hbdd : BddAbove {r | ∃ ψ : Fin (k + 1) → (L → specialUnitaryGroup n ℂ) → ℝ,
        (∀ i, ψ i ∈ gaugeL2 ν Γ) ∧ (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < linkNorm ν (combo c ψ)) ∧
          ∀ c : Fin (k + 1) → ℝ,
            r * linkNorm ν (combo c ψ) ≤ transferForm ν w S τ (combo c ψ)} := by
      refine ⟨1 - τ * minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k, ?_⟩
      rintro r ⟨ψ, h1, h2, h3⟩
      have h4 := minMax_le hq0 (e := (1 - r) / τ) (ψ := ψ)
        ⟨h1, h2, fun c ↦ (hiff r ψ h1 c).1 (h3 c)⟩
      rw [le_div_iff₀ hτ] at h4
      linarith
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨e, ψ, ⟨h1, h2, h3⟩, he⟩ := exists_isTrial_lt hne (show 0 < ε / τ by positivity)
    have h4 : 1 - τ * e ≤ transferEigenvalue ν Γ w S τ k := le_csSup hbdd
      ⟨ψ, h1, h2, fun c ↦ (hiff _ ψ h1 c).2 (by
        have : (1 - (1 - τ * e)) / τ = e := by field_simp; ring
        rw [this]; exact h3 c)⟩
    have h5 := mul_lt_mul_of_pos_left he hτ
    have h6 : τ * (minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k + ε / τ) =
        τ * minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k + ε := by field_simp
    linarith

end LGT.TransferMatrix
