/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.DirectRotation
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The Foldy–Wouthuysen transformation

Let `H = m β + D` with `m > 0`, `β` self-adjoint, `β² = 1`, and `D` self-adjoint and odd,
`β D = -D β`. For the Dirac operator, `β` is the mass matrix and `D` the kinetic term in a
background field; nothing else is assumed here. The odd part is
removed exactly, to all orders in `D / m`: there is an antihermitian `S` that anticommutes with `β`,
with

`e^S H e^{-S} = β (m² + D²)^{1/2}`.

Since `β` commutes with `(m² + D²)^{1/2} ≥ m`, the spectrum of `H` has the gap `2 m`.

This file proves it for `D` in a C*-algebra, where `S = (1 / 2) β arctan (D / m)` and
`‖S‖ ≤ (1 / 2) arctan (‖D‖ / m)`. Even functions of `D` commute with `β` and odd ones anticommute,
so with `θ = arctan (D / m)` one has `e^S H e^{-S} = e^{βθ} H`, and
`e^{βθ} (m² + D²)^{1/2} = m + β D` is the image of `e^{iθ} (m² + D²)^{1/2} = m + i D` under the
conjugation by `1 - iβ`, which takes `i X` to `β X` for `X` odd. For `D` self-adjoint and unbounded
see `LGTLean.Net.SchriefferWolff.UnboundedFoldyWouthuysen`.

No condition is put on the size of `D` relative to `m`. The statements and proofs are not taken from
a source. The file mentions no gauge theory; it belongs in QICLean, beside the Schrieffer–Wolff
transformation.

## Main definitions

* `ManyBody.FoldyWouthuysen.energy` — `(m² + D²)^{1/2}`.
* `ManyBody.FoldyWouthuysen.generator` — `S = (1 / 2) β arctan (D / m)`.

## Main results

* `ManyBody.FoldyWouthuysen.exp_mul_mul_exp_neg` — `e^S (m β + D) e^{-S} = β (m² + D²)^{1/2}`.
* `ManyBody.FoldyWouthuysen.norm_generator_le` — `‖S‖ ≤ (1 / 2) arctan (‖D‖ / m)`.
* `ManyBody.FoldyWouthuysen.generator_conj` — covariance under unitaries that commute with `β`.
* `ManyBody.FoldyWouthuysen.exists_sq_eq_of_mem_spectrum`, `le_abs_of_mem_spectrum` — the spectrum
  of `m β + D` consists of values `± (m² + y²)^{1/2}` with `y` in the spectrum of `D`.
-/

noncomputable section

namespace ManyBody

namespace FoldyWouthuysen

variable {A : Type*} [CStarAlgebra A] {β D : A} {m : ℝ}

/-- The operator `(m² + D²)^{1/2}`, by the functional calculus. -/
def energy (m : ℝ) (D : A) : A := cfc (fun x : ℝ ↦ √(m ^ 2 + x ^ 2)) D

/-- **The generator** `S = (1 / 2) β arctan (D / m)`. -/
def generator (β : A) (m : ℝ) (D : A) : A :=
  (1 / 2 : ℂ) • (β * cfc (fun x : ℝ ↦ Real.arctan (x / m)) D)

theorem isSelfAdjoint_energy (m : ℝ) (D : A) : IsSelfAdjoint (energy m D) := cfc_predicate _ _

private theorem energy_mul_self (hD : IsSelfAdjoint D) :
    energy m D * energy m D = (m ^ 2 : ℂ) • (1 : A) + D * D := by
  have h1 : (m ^ 2 : ℂ) • (1 : A) + D * D = cfc (fun x : ℝ ↦ m ^ 2 + x ^ 2) D := by
    rw [cfc_const_add _ _ D (by fun_prop) hD, cfc_pow_id D 2 hD, sq D,
      Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_pow, Complex.coe_smul]
  rw [h1, energy, ← cfc_mul _ _ D (by fun_prop) (by fun_prop)]
  exact cfc_congr fun x _ ↦ Real.mul_self_sqrt (by positivity)

private theorem isUnit_energy (hm : 0 < m) (hD : IsSelfAdjoint D) : IsUnit (energy m D) := by
  refine (isUnit_cfc_iff _ D (by fun_prop) hD).mpr fun x _ ↦ ?_
  positivity

section Odd

variable (hβ : IsSelfAdjoint β) (hβ1 : β * β = 1) (hD : IsSelfAdjoint D) (h : β * D = -(D * β))
include hβ hβ1 hD h

/-- `β f(D) = f(-D) β`. -/
theorem mul_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    β * cfc f D = cfc (fun x ↦ f (-x)) D * β := by
  have hu : β ∈ unitary A := Unitary.mem_iff.mpr ⟨by rw [hβ.star_eq, hβ1], by rw [hβ.star_eq, hβ1]⟩
  have h1 : β * D * star β = -D := by rw [h, hβ.star_eq, neg_mul, mul_assoc, hβ1, mul_one]
  have h2 := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℝ A ⟨β, hu⟩) f D
    hf.continuousOn (by
      change Continuous fun X ↦ β * X * star β
      fun_prop) hD (by
      change IsSelfAdjoint (β * D * star β)
      exact h1 ▸ hD.neg)
  change β * cfc f D * star β = cfc f (β * D * star β) at h2
  rw [h1, ← cfc_comp_neg f D (by fun_prop) hD, hβ.star_eq] at h2
  rw [← h2, mul_assoc, hβ1, mul_one]

/-- `β` commutes with `(m² + D²)^{1/2}`. -/
theorem commute_energy : Commute β (energy m D) := by
  have h1 := mul_cfc hβ hβ1 hD h (f := fun x ↦ √(m ^ 2 + x ^ 2)) (by fun_prop)
  simp only [neg_sq] at h1
  exact h1

private theorem mul_arctan : β * cfc (fun x : ℝ ↦ Real.arctan (x / m)) D =
    -(cfc (fun x : ℝ ↦ Real.arctan (x / m)) D * β) := by
  have hc : Continuous fun x : ℝ ↦ Real.arctan (x / m) :=
    Real.continuous_arctan.comp (continuous_id.div_const m)
  rw [mul_cfc hβ hβ1 hD h hc, ← neg_mul, ← cfc_neg]
  simp only [neg_div, Real.arctan_neg]

/-- `S` is antihermitian. -/
theorem star_generator : star (generator β m D) = -generator β m D := by
  have h1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have h2 : IsSelfAdjoint (cfc (fun x : ℝ ↦ Real.arctan (x / m)) D) := cfc_predicate _ _
  rw [generator, star_smul, star_mul, h1, hβ.star_eq, h2.star_eq, mul_arctan hβ hβ1 hD h,
    smul_neg, neg_neg]

/-- `S` is block-off-diagonal with respect to `β`. -/
theorem mul_generator : β * generator β m D = -(generator β m D * β) := by
  rw [generator, mul_smul_comm, smul_mul_assoc, mul_assoc, ← neg_eq_iff_eq_neg.mpr
    (mul_arctan hβ hβ1 hD h (m := m)), mul_neg, smul_neg, neg_neg]

omit hβ hβ1 h in
private theorem exp_smul_arctan (hm : 0 < m) :
    NormedSpace.exp (Complex.I • cfc (fun x : ℝ ↦ Real.arctan (x / m)) D) * energy m D =
      (m : ℂ) • 1 + Complex.I • D := by
  have hn : IsStarNormal D := hD.isStarNormal
  have hc : Continuous fun z : ℂ ↦ (Real.arctan (z.re / m) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_arctan.comp (Complex.continuous_re.div_const m))
  have hc' : Continuous fun z : ℂ ↦ Complex.exp (Complex.I * (Real.arctan (z.re / m) : ℂ)) := by
    fun_prop
  rw [energy, cfc_real_eq_complex _ hD, cfc_real_eq_complex _ hD,
    ← cfc_const_mul Complex.I _ D hc.continuousOn,
    ← CFC.complex_exp_eq_normedSpace_exp
      (a := cfc (fun z : ℂ ↦ Complex.I * (Real.arctan (z.re / m) : ℂ)) D) (cfc_predicate _ _),
    ← cfc_comp' _ _ D (by fun_prop) (by fun_prop),
    ← cfc_mul _ _ D (by fun_prop) (by fun_prop)]
  have h2 : (m : ℂ) • (1 : A) + Complex.I • D = cfc (fun z : ℂ ↦ (m : ℂ) + Complex.I * z) D := by
    rw [cfc_const_add _ _ D (by fun_prop), cfc_const_mul_id Complex.I D hn,
      Algebra.algebraMap_eq_smul_one]
  rw [h2]
  refine cfc_congr fun z hz ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, hD.mem_spectrum_eq_re hz⟩
  have h3 : 0 < √(1 + (x / m) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h4 : √(m ^ 2 + x ^ 2) = m * √(1 + (x / m) ^ 2) := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
    congr 1
    field_simp
  have h5 : m * (x / m) = x := mul_div_cancel₀ x hm.ne'
  change Complex.exp (Complex.I * (Real.arctan (x / m) : ℂ)) * (√(m ^ 2 + x ^ 2) : ℂ) = _
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan, h4]
  refine Complex.ext ?_ ?_
  · simp
    field_simp
  · simp
    field_simp

/-- **The Foldy–Wouthuysen transformation**, to all orders:
`e^S (m β + D) e^{-S} = β (m² + D²)^{1/2}` for `S = (1 / 2) β arctan (D / m)`. -/
theorem exp_mul_mul_exp_neg (hm : 0 < m) :
    NormedSpace.exp (generator β m D) * ((m : ℂ) • β + D) *
      NormedSpace.exp (-generator β m D) = β * energy m D := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set S := generator β m D with hS
  set θ := cfc (fun x : ℝ ↦ Real.arctan (x / m)) D with hθ
  have hθβ : β * θ = -(θ * β) := mul_arctan hβ hβ1 hD h
  have hθD : Commute θ D := (Commute.refl D).cfc_real _
  have h1 : SemiconjBy ((m : ℂ) • β + D) (-S) S := by
    have h2 : D * (β * θ) = -(β * θ * D) := by
      rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr h, neg_mul, mul_assoc, ← hθD.eq, mul_assoc]
    have h3 := mul_generator hβ hβ1 hD h (m := m)
    have h4 : D * generator β m D = -(generator β m D * D) := by
      rw [generator, mul_smul_comm, smul_mul_assoc, h2, smul_neg]
    rw [SemiconjBy, mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h3, h4, smul_neg,
      neg_add, neg_neg, neg_neg]
  rw [mul_assoc, h1.exp_right.eq, ← mul_assoc, DirectRotation.exp_mul_self, hS, generator,
    smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
  -- the exponential of `β θ`
  let u : Aˣ := ⟨1 - Complex.I • β, (1 / 2 : ℂ) • (1 + Complex.I • β), by
    simp only [mul_smul_comm, sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, hβ1]
    match_scalars <;> first | ring1 | linear_combination (-1 / 2) * Complex.I_mul_I, by
    simp only [mul_smul_comm, mul_sub, one_mul, smul_mul_assoc, add_mul, mul_one, hβ1]
    match_scalars <;> first | ring1 | linear_combination (-1 / 2) * Complex.I_mul_I⟩
  have hu : ∀ X : A, β * X = -(X * β) → (u : A) * (Complex.I • X) * (↑u⁻¹ : A) = β * X := by
    intro X hX
    change (1 - Complex.I • β) * (Complex.I • X) * ((1 / 2 : ℂ) • (1 + Complex.I • β)) = _
    have hX' : β * X * β = -X := by rw [hX, neg_mul, mul_assoc, hβ1, mul_one]
    have hX2 : X * β = -(β * X) := by rw [hX, neg_neg]
    simp only [mul_smul_comm, sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, smul_sub,
      smul_add, smul_smul, hX', hX2, smul_neg]
    match_scalars
    · linear_combination (Complex.I / 2) * Complex.I_mul_I
    · linear_combination (-1) * Complex.I_mul_I
  have hue : Commute (↑u⁻¹ : A) (energy m D) := by
    change Commute ((1 / 2 : ℂ) • (1 + Complex.I • β)) _
    exact ((Commute.one_left _).add_left
      ((commute_energy hβ hβ1 hD h).smul_left _)).smul_left _
  have h2 : NormedSpace.exp (β * θ) * energy m D = (m : ℂ) • 1 + β * D := by
    rw [← hu θ hθβ, NormedSpace.exp_units_conj, mul_assoc, hue.eq, ← mul_assoc, mul_assoc (u : A),
      exp_smul_arctan hD hm, mul_add, add_mul, hu D h, mul_smul_comm, mul_one,
      smul_mul_assoc, Units.mul_inv]
  have hH : Commute (energy m D) ((m : ℂ) • β + D) :=
    ((commute_energy hβ hβ1 hD h).symm.smul_right _).add_right
      ((Commute.refl D).cfc_real _)
  refine (isUnit_energy hm hD).mul_left_injective ?_
  change _ * energy m D = _ * energy m D
  have h3 : β * D * β = -D := by rw [h, neg_mul, mul_assoc, hβ1, mul_one]
  rw [mul_assoc, ← hH.eq, ← mul_assoc, h2, mul_assoc β, energy_mul_self hD]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h3, mul_assoc]
  module

omit hβ hD in
/-- The square of `m β + D` is `m² + D²`. -/
theorem mul_self_eq : ((m : ℂ) • β + D) * ((m : ℂ) • β + D) = (m ^ 2 : ℂ) • 1 + D * D := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, hβ1, smul_mul_assoc, mul_smul_comm, h,
    smul_neg, sq]
  abel

/-- **The spectrum**: every `x` in the spectrum of `m β + D` satisfies `x² = m² + y²` with `y` in
the spectrum of `D`. -/
theorem exists_sq_eq_of_mem_spectrum {x : ℝ} (hx : x ∈ spectrum ℝ ((m : ℂ) • β + D)) :
    ∃ y ∈ spectrum ℝ D, x ^ 2 = m ^ 2 + y ^ 2 := by
  have hH : IsSelfAdjoint ((m : ℂ) • β + D) :=
    (IsSelfAdjoint.smul (Complex.conj_ofReal m) hβ).add hD
  have h1 : x ^ 2 ∈ spectrum ℝ (((m : ℂ) • β + D) ^ 2) := by
    rw [← cfc_pow_id (R := ℝ) _ 2 hH, cfc_map_spectrum _ _ hH (by fun_prop)]
    exact ⟨x, hx, rfl⟩
  have h2 : ((m : ℂ) • β + D) ^ 2 = cfc (fun x : ℝ ↦ m ^ 2 + x ^ 2) D := by
    rw [sq, mul_self_eq hβ1 h, cfc_const_add _ _ D (by fun_prop) hD, cfc_pow_id D 2 hD, sq,
      sq D, Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_mul, Complex.coe_smul, ← sq, ← sq]
  rw [h2, cfc_map_spectrum _ _ hD (by fun_prop)] at h1
  obtain ⟨y, hy, hxy⟩ := h1
  exact ⟨y, hy, hxy.symm⟩

/-- **The gap**: no `x` with `|x| < m` is in the spectrum of `m β + D`. -/
theorem le_abs_of_mem_spectrum {x : ℝ} (hx : x ∈ spectrum ℝ ((m : ℂ) • β + D)) : m ≤ |x| := by
  obtain ⟨y, -, hy⟩ := exists_sq_eq_of_mem_spectrum hβ hβ1 hD h hx
  exact le_trans (le_abs_self m) (sq_le_sq.mp (by linarith [sq_nonneg y]))

end Odd

/-- **The generator is small**: `‖S‖ ≤ (1 / 2) arctan (‖D‖ / m)`, less than `π / 4`. -/
theorem norm_generator_le (hβ : IsSelfAdjoint β) (hβ1 : β * β = 1) (D : A) (hm : 0 < m) :
    ‖generator β m D‖ ≤ Real.arctan (‖D‖ / m) / 2 := by
  have h0 : 0 ≤ Real.arctan (‖D‖ / m) := Real.arctan_nonneg.mpr (by positivity)
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (generator β m D) 0, norm_zero]
    positivity
  have hu : β ∈ unitary A := Unitary.mem_iff.mpr ⟨by rw [hβ.star_eq, hβ1], by rw [hβ.star_eq, hβ1]⟩
  have h1 : ‖cfc (fun x : ℝ ↦ Real.arctan (x / m)) D‖ ≤ Real.arctan (‖D‖ / m) := by
    refine norm_cfc_le h0 fun x hx ↦ ?_
    have h2 : |x| ≤ ‖D‖ := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs, abs_le, ← Real.arctan_neg, ← neg_div]
    exact ⟨Real.arctan_strictMono.monotone (by gcongr; exact (abs_le.mp h2).1),
      Real.arctan_strictMono.monotone (by gcongr; exact (abs_le.mp h2).2)⟩
  rw [generator, norm_smul, CStarRing.norm_mem_unitary_mul _ hu]
  norm_num
  linarith

/-- **Covariance**: a unitary `u` that commutes with `β` carries the generator of `D` to that of
`u D u*`. -/
theorem generator_conj (hD : IsSelfAdjoint D) {u : A} (hu : u ∈ unitary A) (hβ : Commute u β) :
    generator β m (u * D * star u) = u * generator β m D * star u := by
  have hc : Continuous fun x : ℝ ↦ Real.arctan (x / m) :=
    Real.continuous_arctan.comp (continuous_id.div_const m)
  have h2 := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℝ A ⟨u, hu⟩)
    (fun x : ℝ ↦ Real.arctan (x / m)) D hc.continuousOn (by
      change Continuous fun X ↦ u * X * star u
      fun_prop) hD (hD.conjugate u)
  change u * _ * star u = cfc _ (u * D * star u) at h2
  rw [generator, ← h2, generator, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
    ← hβ.eq, mul_assoc u β]

end FoldyWouthuysen

end ManyBody

end
