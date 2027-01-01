/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FourSites
import LGTLean.Models.Z2Staircase.ProductCertificates

/-!
# Four sites: the product state of the source exceeds full violation at times of the order `1/λ`

Halimeh and Hauke, arXiv:2004.07248v2 and arXiv:2004.07254v2, start the `ℤ₂` gauge theory with the
gauge-breaking error `λ H₁` in a product state, with a boson on every even site and staggered links,
and find that the maximal violation is delayed to times of the order `λ^{-L/2}`. For `L = 4` this
file bounds the violation at the time `t` in this product state from below, for an error of the form
of the source with `c₁ + c₂ = 0` and `c₃ = c₄ = c`.

* `LGT.Z2Staircase.exists_le_violation_sourceState`: with `f = J_f / J_a`, the violation at the time
  `s / λ` is at least `p (1 - cos(ω s)) + q (1 - cos(ω' s)) - C λ (1 + s)`, where
  `p = f² / (2 (1 + f²))`, `q = (1 - 2 f²)² / (4 (1 + 2 f⁴))`, `ω² = 4 c² / (3 (1 + f²))` and
  `ω'² = 8 c² f⁴ / ((1 + f²) (1 + 2 f⁴))`.
* `LGT.Z2Staircase.exists_le_violation_sourceState_of_le`: for `J_f² ≥ 3 J_a²` and `c ≠ 0` it is at
  least `1 + 1/25` at a time of the order `1/λ`, for all small `λ`.

The product state is the sum of two states of energy zero with the weights `p` and `q`, and of a
vector in the range of `H₀`. Each of the two states is resonant in first order with one other state.
The rest has a positive violation, and its cross terms with the resonant part are of the order `λ`
(`ManyBody.norm_star_dotProduct_exp_mulVec_range_le`).

The parameters differ from those of the numerical results of the source, which has
`J_f / J_a = 0.54` and coefficients with `c₃ ≠ c₄`. The violation is the one at the
time `t`; the source also takes the mean over the time, about which this file says nothing. See
`docs/paper-gaps/hh20_staircase_initial_state.tex`.

## Main definitions

* `LGT.Z2Staircase.sourceState`, `LGT.Z2Staircase.secondVec`.

## Main results

* `LGT.Z2Staircase.exists_sourceState_eq`.
* `LGT.Z2Staircase.exists_le_violation_sourceState`.
* `LGT.Z2Staircase.exists_le_violation_sourceState_of_le`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLinkRing

variable {Ja Jf f : ℝ}

/-! ### The two states of energy zero -/

/-- The configuration with bosons on the even sites and the links `j` with `τˣ = (-1)^{j+1}`. -/
def sourceConfig : Config 4 := (fun j ↦ decide ((j : ℕ) % 2 = 1), fun j ↦ decide ((j : ℕ) % 2 = 0))

/-- **The initial product state of the source** on four sites: a boson on every even site, and
`τˣ_{j,j+1} = (-1)^{j+1}`. Source: arXiv:2004.07248v2, `prethermalization.tex`, line 153. -/
def sourceState : Config 4 → ℂ := Pi.single sourceConfig 1

/-- The second gauge-invariant state of energy zero, up to the normalization. -/
def secondVec (f : ℝ) : Config 4 → ℂ :=
  (1 / 2 : ℂ) • (evalWave f 1 plusW - evalWave f (-1) minusW)

/-- The translate of `secondVec`. -/
def secondVec' (f : ℝ) : Config 4 → ℂ :=
  (1 / 2 : ℂ) • (evalWave f 1 plusW + evalWave f (-1) minusW)

theorem hamiltonian_mulVec_evalWave_eq_zero {σ : ℤ} {u : PolyWave} (h : IsLinCert σ [] u)
    (Ja f : ℝ) : hamiltonian 4 Ja (Ja * f) *ᵥ evalWave f σ u = 0 := by
  rw [← h.eq, sumWave, smul_zero]

theorem evalWave_plusX : evalWave f 1 plusX = polyVec f 1 plusY := by
  funext a
  simp only [plusX, evalWave_cons, evalWave_nil, polyVec, plusY, Pi.add_apply, Pi.smul_apply, toC,
    smul_eq_mul, Pi.zero_apply]
  simp [orbitSum, orbitN, lookCode]

theorem evalWave_minusX : evalWave f (-1) minusX = polyVec f (-1) minusY := by
  funext a
  simp only [minusX, evalWave_cons, evalWave_nil, polyVec, minusY, Pi.add_apply, Pi.smul_apply, toC,
    smul_eq_mul, Pi.zero_apply]
  simp [orbitSum, orbitN, lookCode]

/-- `H₀` and the error on a certificate with one term. -/
theorem exists_evalPart_eq_single {σ : ℤ} {o : Fin 3} {d : List ℤ} {v u : PolyWave}
    (h : IsLinCert σ [(o, d, v)] u) (hJa : Ja ≠ 0) (hd : evalPoly f d ≠ 0) :
    ∃ x, evalPart f σ o v = hamiltonian 4 Ja (Ja * f) *ᵥ x := by
  have hJ : (Ja : ℂ) ≠ 0 := by exact_mod_cast hJa
  have h1 := h.eq Ja f
  simp only [sumWave, add_zero, smul_smul] at h1
  refine ⟨((Ja : ℂ) * evalPoly f d)⁻¹ • evalWave f σ u, ?_⟩
  rw [mulVec_smul, ← h1, smul_smul, inv_mul_cancel₀ (mul_ne_zero hJ hd), one_smul]

/-- `H₀` and the error on a certificate with two terms. -/
theorem exists_evalPart_eq_pair {σ : ℤ} {o : Fin 3} {d e : List ℤ} {v v' u : PolyWave}
    (h : IsLinCert σ [(o, d, v), (0, e, v')] u) (hJa : Ja ≠ 0) (hd : evalPoly f d ≠ 0) (q : ℂ)
    (hq : evalPoly f e = -(q * evalPoly f d)) :
    ∃ x, evalPart f σ o v = q • evalWave f σ v' + hamiltonian 4 Ja (Ja * f) *ᵥ x := by
  have hJ : (Ja : ℂ) ≠ 0 := by exact_mod_cast hJa
  have h1 := h.eq Ja f
  simp only [sumWave, add_zero, hq] at h1
  refine ⟨((Ja : ℂ) * evalPoly f d)⁻¹ • evalWave f σ u, ?_⟩
  rw [mulVec_smul, ← h1, smul_smul, smul_add, smul_smul, smul_smul]
  change _ = q • evalPart f σ 0 v' + _
  match_scalars
  · field_simp
  · field_simp
    ring

theorem one_add_two_mul_ne_zero (f : ℝ) : (1 + 2 * (f : ℂ) ^ 4) ≠ 0 := by
  have h : (1 + 2 * f ^ 4 : ℝ) ≠ 0 := by positivity
  exact_mod_cast h

variable (c₁ c : ℝ)

/-- The partner of the second state. -/
def secondPartner (f c : ℝ) : Config 4 → ℂ :=
  (c * (4 * f ^ 2 / (1 + f ^ 2)) : ℂ) • evalWave f 1 plusA

theorem exists_errorTerm_mulVec_plusW (hJa : Ja ≠ 0) :
    ∃ u, errorTerm 4 c₁ (-c₁) c c *ᵥ evalWave f 1 plusW = secondPartner f c +
      hamiltonian 4 Ja (Ja * f) *ᵥ u := by
  have hd := one_add_sq_ne_zero f
  obtain ⟨x, hx⟩ := exists_evalPart_eq_single isLinCert_plusW1U hJa (f := f) (by simp [evalPoly])
  obtain ⟨y, hy⟩ := exists_evalPart_eq_pair isLinCert_plusW2U hJa (f := f)
    (by simpa [evalPoly, ← sq] using hd) (4 * f ^ 2 / (1 + f ^ 2))
    (by simp [evalPoly]; field_simp)
  rw [errorTerm_mulVec_evalWave, hx, hy]
  refine ⟨(c₁ / 2 : ℂ) • x + (c : ℂ) • y, ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, secondPartner]
  module

theorem exists_errorTerm_mulVec_secondPartner (hJa : Ja ≠ 0) (hf : f ≠ 0) :
    ∃ w, errorTerm 4 c₁ (-c₁) c c *ᵥ secondPartner f c =
      ((8 * c ^ 2 * f ^ 4 / ((1 + f ^ 2) * (1 + 2 * f ^ 4)) : ℝ) : ℂ) • evalWave f 1 plusW +
        hamiltonian 4 Ja (Ja * f) *ᵥ w := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  have hd := one_add_sq_ne_zero f
  have hd' := one_add_two_mul_ne_zero f
  obtain ⟨x, hx⟩ := exists_evalPart_eq_single isLinCert_plusA1U hJa (f := f)
    (by simpa [evalPoly] using hf')
  have e : evalPoly f [1, 0, 0, 0, 2] = 1 + 2 * (f : ℂ) ^ 4 := by
    simp [evalPoly]
    ring
  obtain ⟨y, hy⟩ := exists_evalPart_eq_pair isLinCert_plusA2U hJa (f := f)
    (by rw [e]; exact hd') (2 * f ^ 2 / (1 + 2 * f ^ 4))
    (by rw [e, div_mul_cancel₀ _ hd']; simp [evalPoly]; ring)
  rw [secondPartner, mulVec_smul, errorTerm_mulVec_evalWave, hx, hy]
  refine ⟨(c * (4 * f ^ 2 / (1 + f ^ 2)) : ℂ) • ((c₁ / 2 : ℂ) • x + (c : ℂ) • y), ?_⟩
  simp only [mulVec_smul (hamiltonian 4 Ja (Ja * f)), mulVec_add (hamiltonian 4 Ja (Ja * f))]
  push_cast
  match_scalars <;> field_simp
  ring

theorem exists_errorTerm_mulVec_minusW (hJa : Ja ≠ 0) :
    ∃ u, errorTerm 4 c₁ (-c₁) c c *ᵥ evalWave f (-1) minusW =
      hamiltonian 4 Ja (Ja * f) *ᵥ u := by
  obtain ⟨x, hx⟩ := exists_evalPart_eq_single isLinCert_minusW1U hJa (f := f) (by simp [evalPoly])
  obtain ⟨y, hy⟩ := exists_evalPart_eq_single isLinCert_minusW2U hJa (f := f) (by simp [evalPoly])
  rw [errorTerm_mulVec_evalWave, hx, hy]
  exact ⟨(c₁ / 2 : ℂ) • x + (c : ℂ) • y, by rw [mulVec_add, mulVec_smul, mulVec_smul]⟩

/-- The overlap of the product state with `initialVec`, over the square of the norm. -/
def coeffX (f : ℝ) : ℝ := -f / (4 * (1 + f ^ 2))

/-- The overlap of the product state with `secondVec`, over the square of the norm. -/
def coeffW (f : ℝ) : ℝ := (1 - 2 * f ^ 2) / (8 * (1 + 2 * f ^ 4))

theorem sourceState_eq : sourceState =
    (1 / 4 : ℂ) • (evalWave f 1 plusPsi - evalWave f (-1) minusPsi) := by
  have h : ∀ a : Config 4, orbitSum 1 [(165, 1)] a - orbitSum (-1) [(165, 1)] a =
      if a = sourceConfig then 4 else 0 := by decide +kernel
  funext a
  have h1 := congrArg (Int.cast : ℤ → ℂ) (h a)
  simp only [plusPsi, minusPsi, evalWave_cons, evalWave_nil, smul_zero, add_zero, Pi.smul_apply,
    Pi.sub_apply, toC, smul_eq_mul, sourceState, Pi.single_apply]
  push_cast at h1
  rw [h1]
  split_ifs <;> norm_num

/-- **The decomposition of the product state** into the two states of energy zero and a vector in
the range of `H₀`. -/
theorem exists_sourceState_eq (hJa : Ja ≠ 0) :
    ∃ r, sourceState = (coeffX f : ℂ) • initialVec f + (coeffW f : ℂ) • secondVec f +
      hamiltonian 4 Ja (Ja * f) *ᵥ r := by
  have hd := one_add_sq_ne_zero f
  have hd' := one_add_two_mul_ne_zero f
  have hJ : (Ja : ℂ) ≠ 0 := by exact_mod_cast hJa
  have e1 : evalPoly f [8, 0, 8, 0, 16, 0, 16] =
      8 * (1 + (f : ℂ) ^ 2) * (1 + 2 * (f : ℂ) ^ 4) := by
    simp [evalPoly]
    ring
  have e2 : evalPoly f [0, 4, 0, 0, 0, 8] = 4 * f * (1 + 2 * (f : ℂ) ^ 4) := by
    simp [evalPoly]
    ring
  have e3 : evalPoly f [-2, 0, 2, 0, 4] = -2 * (1 + (f : ℂ) ^ 2) * (1 - 2 * f ^ 2) := by
    simp [evalPoly]
    ring
  have h1 := isLinCert_plusPsiRU.eq Ja f
  have h2 := isLinCert_minusPsiRU.eq Ja f
  have hw : ∀ σ v, evalPart f σ 0 v = evalWave f σ v := fun _ _ ↦ rfl
  simp only [sumWave, add_zero, e1, e2, e3, hw] at h1 h2
  set D : ℂ := 8 * (1 + (f : ℂ) ^ 2) * (1 + 2 * (f : ℂ) ^ 4) with hD
  refine ⟨(1 / 4 * ((Ja : ℂ) * D)⁻¹) • (evalWave f 1 plusPsiRU - evalWave f (-1) minusPsiRU), ?_⟩
  rw [mulVec_smul, mulVec_sub, ← h1, ← h2, sourceState_eq (f := f), initialVec, secondVec,
    ← evalWave_plusX, ← evalWave_minusX]
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) hd'
  have a1 : (4 * f * (1 + 2 * (f : ℂ) ^ 4)) = -(4 * (coeffX f : ℂ)) * D / 2 := by
    rw [hD, coeffX]
    push_cast
    field_simp
    ring
  have a2 : (-2 * (1 + (f : ℂ) ^ 2) * (1 - 2 * f ^ 2)) = -(4 * (coeffW f : ℂ)) * D / 2 := by
    rw [hD, coeffW]
    push_cast
    field_simp
    ring
  rw [a1, a2]
  match_scalars <;> field_simp <;> ring

/-! ### Gauss laws, translation and inner products -/

theorem gaussVal_second : ∀ (a : Config 4) (j : Fin 4) (k : Fin 3),
    gaussVal j a * (orbitSum 1 (plusW.getD k []) a - orbitSum (-1) (minusW.getD k []) a) = 0 := by
  decide +kernel

theorem gaussVal_second' : ∀ (a : Config 4) (k : Fin 3),
    (∑ j, gaussVal j a - 4) *
      (orbitSum 1 (plusW.getD k []) a + orbitSum (-1) (minusW.getD k []) a) =
        4 * (orbitSum 1 (plusW.getD k []) a + orbitSum (-1) (minusW.getD k []) a) := by
  decide +kernel

theorem gaussVal_secondPartner : ∀ (a : Config 4) (k : Fin 2),
    (∑ j, gaussVal j a - 4) * orbitSum 1 (plusA.getD k []) a = 0 := by
  decide +kernel

theorem orbitSum_shift_second : ∀ (a : Config 4) (k : Fin 3),
    orbitSum 1 (plusW.getD k []) (shift.symm a) = orbitSum 1 (plusW.getD k []) a ∧
    orbitSum (-1) (minusW.getD k []) (shift.symm a) = -orbitSum (-1) (minusW.getD k []) a := by
  decide +kernel

private theorem evalWave_eq_sum (σ : ℤ) (r₀ r₁ r₂ : List (ℕ × ℤ)) (a : Config 4) :
    evalWave f σ [r₀, r₁, r₂] a = (orbitSum σ r₀ a : ℂ) + f * (orbitSum σ r₁ a : ℂ) +
      f ^ 2 * (orbitSum σ r₂ a : ℂ) := by
  simp only [evalWave_cons, evalWave_nil, Pi.add_apply, Pi.smul_apply, toC, smul_eq_mul,
    Pi.zero_apply]
  ring

/-- The coefficients of `2 secondVec`. -/
def secondCoeff (k : Fin 3) (a : Config 4) : ℤ :=
  orbitSum 1 (plusW.getD k []) a - orbitSum (-1) (minusW.getD k []) a

/-- The coefficients of `2 initialVec`. -/
def firstCoeff (k : Fin 3) (a : Config 4) : ℤ :=
  orbitSum 1 (plusY k) a - orbitSum (-1) (minusY k) a

theorem secondVec_eq : secondVec f = (1 / 2 : ℂ) • (toC (secondCoeff 0) +
    (f : ℂ) • toC (secondCoeff 1) + ((f : ℂ) ^ 2) • toC (secondCoeff 2)) := by
  funext a
  simp only [secondVec, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, plusW, minusW, evalWave_eq_sum,
    toC, secondCoeff, smul_eq_mul]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem initialVec_eq : initialVec f = (1 / 2 : ℂ) • (toC (firstCoeff 0) +
    (f : ℂ) • toC (firstCoeff 1) + ((f : ℂ) ^ 2) • toC (firstCoeff 2)) := by
  funext a
  simp only [initialVec, polyVec, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, toC, firstCoeff,
    smul_eq_mul]
  push_cast
  ring

theorem star_toC_dotProduct (g h : Config 4 → ℤ) :
    star (toC g) ⬝ᵥ toC h = ((∑ a, g a * h a : ℤ) : ℂ) := by
  simp [dotProduct, toC]

theorem sum_secondCoeff : ∀ k l : Fin 3, ∑ a, secondCoeff k a * secondCoeff l a =
    ![![64, 0, -64], ![0, 128, 0], ![-64, 0, 128]] k l := by
  decide +kernel

theorem sum_firstCoeff : ∀ k l : Fin 3, ∑ a, firstCoeff k a * firstCoeff l a =
    ![![32, 0, 0], ![0, 32, 0], ![0, 0, 0]] k l := by
  decide +kernel

theorem sum_firstCoeff_secondCoeff : ∀ k l : Fin 3,
    ∑ a, firstCoeff k a * secondCoeff l a = 0 := by
  decide +kernel

private theorem star_poly_dotProduct (f : ℝ) (g h : Fin 3 → Config 4 → ℤ) :
    star ((1 / 2 : ℂ) • (toC (g 0) + (f : ℂ) • toC (g 1) + ((f : ℂ) ^ 2) • toC (g 2))) ⬝ᵥ
      ((1 / 2 : ℂ) • (toC (h 0) + (f : ℂ) • toC (h 1) + ((f : ℂ) ^ 2) • toC (h 2))) =
    1 / 4 * (((∑ a, g 0 a * h 0 a : ℤ) : ℂ) +
      f * (((∑ a, g 0 a * h 1 a : ℤ) : ℂ) + ((∑ a, g 1 a * h 0 a : ℤ) : ℂ)) +
      f ^ 2 * (((∑ a, g 0 a * h 2 a : ℤ) : ℂ) + ((∑ a, g 1 a * h 1 a : ℤ) : ℂ) +
        ((∑ a, g 2 a * h 0 a : ℤ) : ℂ)) +
      f ^ 3 * (((∑ a, g 1 a * h 2 a : ℤ) : ℂ) + ((∑ a, g 2 a * h 1 a : ℤ) : ℂ)) +
      f ^ 4 * ((∑ a, g 2 a * h 2 a : ℤ) : ℂ)) := by
  have hf : star (f : ℂ) = f := by rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_smul, star_add, star_pow, hf, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, star_toC_dotProduct, smul_eq_mul]
  simp
  ring

theorem norm_sq_initialVec : ‖toLp 2 (initialVec f)‖ ^ 2 = 8 * (1 + f ^ 2) := by
  have h := star_poly_dotProduct f firstCoeff firstCoeff
  rw [← initialVec_eq, star_dotProduct_self_eq] at h
  simp only [sum_firstCoeff] at h
  have h1 : ((‖toLp 2 (initialVec f)‖ ^ 2 : ℝ) : ℂ) = ((8 * (1 + f ^ 2) : ℝ) : ℂ) := by
    rw [h]
    push_cast
    simp
    ring
  exact_mod_cast h1

theorem norm_sq_secondVec : ‖toLp 2 (secondVec f)‖ ^ 2 = 16 * (1 + 2 * f ^ 4) := by
  have h := star_poly_dotProduct f secondCoeff secondCoeff
  rw [← secondVec_eq, star_dotProduct_self_eq] at h
  simp only [sum_secondCoeff] at h
  have h1 : ((‖toLp 2 (secondVec f)‖ ^ 2 : ℝ) : ℂ) = ((16 * (1 + 2 * f ^ 4) : ℝ) : ℂ) := by
    rw [h]
    push_cast
    simp
    ring
  exact_mod_cast h1

theorem star_initialVec_dotProduct_secondVec : star (initialVec f) ⬝ᵥ secondVec f = 0 := by
  have h := star_poly_dotProduct f firstCoeff secondCoeff
  rw [← initialVec_eq, ← secondVec_eq] at h
  rw [h]
  simp [sum_firstCoeff_secondCoeff]

theorem gaussOp_mulVec_secondVec (j : Fin 4) : gaussOp j *ᵥ secondVec f = 0 := by
  rw [secondVec_eq]
  simp only [mulVec_add, mulVec_smul, gaussOp_mulVec_toC]
  have h : ∀ k, (toC fun a ↦ gaussVal j a * secondCoeff k a) = 0 := fun k ↦ by
    funext a
    rw [toC, secondCoeff, gaussVal_second a j k]
    simp
  simp [h]

theorem translation_mulVec_secondVec : translation 4 *ᵥ secondVec f = secondVec' f := by
  have h : ∀ g : Config 4 → ℤ, translation 4 *ᵥ toC g = toC fun a ↦ g (shift.symm a) := fun g ↦ by
    funext a
    rw [translation, moveMatrix_mulVec_toC (h := fun a ↦ some (shift.symm a)) fun a b ↦ by
      rw [Option.some_inj, Option.some_inj, Equiv.symm_apply_eq, eq_comm]]
    rfl
  rw [secondVec_eq]
  simp only [mulVec_add, mulVec_smul, h, secondCoeff, fun a k ↦ (orbitSum_shift_second a k).1,
    fun a k ↦ (orbitSum_shift_second a k).2]
  funext a
  simp only [secondVec', Pi.smul_apply, Pi.add_apply, plusW, minusW, evalWave_eq_sum, toC,
    smul_eq_mul]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem oddCharge_mulVec_secondVec : oddCharge 4 *ᵥ secondVec f = (-4 : ℂ) • secondVec f := by
  rw [oddCharge, sum_mulVec]
  simp only [sub_mulVec, gaussOp_mulVec_secondVec, one_mulVec, zero_sub]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  simp

theorem oddCharge_mulVec_secondVec' : oddCharge 4 *ᵥ secondVec' f = (4 : ℂ) • secondVec' f := by
  have h := translation_mul_oddCharge (L := 4) ⟨2, rfl⟩
  rw [← translation_mulVec_secondVec, mulVec_mulVec, ← neg_neg (oddCharge 4 * translation 4), ← h,
    neg_mulVec, ← mulVec_mulVec, oddCharge_mulVec_secondVec, mulVec_smul]
  simp

theorem oddCharge_mulVec_secondPartner : oddCharge 4 *ᵥ secondPartner f c = 0 := by
  rw [secondPartner, mulVec_smul, plusA]
  simp only [evalWave_cons, evalWave_nil, smul_zero, add_zero, mulVec_add, mulVec_smul,
    oddCharge_mulVec_toC]
  have h : ∀ k : Fin 2, (toC fun a ↦ (∑ j, gaussVal j a - 4) *
      orbitSum 1 (plusA.getD k []) a) = 0 := fun k ↦ by
    funext a
    rw [toC, gaussVal_secondPartner a k]
    simp
  have h0 := h 0
  have h1 := h 1
  simp only [plusA, Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  rw [h0, h1]
  simp

/-! ### The violation of the product state -/

/-- `Σ_j G_j` is positive. -/
theorem re_star_dotProduct_sum_gaussOp_nonneg (v : Config 4 → ℂ) :
    0 ≤ (star v ⬝ᵥ (oddCharge 4 + (4 : ℂ) • 1) *ᵥ v).re := by
  have h1 : oddCharge 4 + (4 : ℂ) • 1 = ∑ j : Fin 4, gaussOp j := by
    rw [oddCharge, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    simp
  have h2 : ∀ j : Fin 4, gaussOp j * gaussOp j = (2 : ℂ) • gaussOp j := fun j ↦ by
    rw [gaussOp_eq_diagonal, diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext b
    rw [Pi.smul_apply, smul_eq_mul]
    rcases neg_one_pow_eq_or ℂ (j : ℕ) with h | h <;> rw [h] <;> split_ifs <;> norm_num
  have h3 : ∀ j : Fin 4, 0 ≤ (star v ⬝ᵥ gaussOp j *ᵥ v).re := fun j ↦ by
    have h4 : star v ⬝ᵥ gaussOp j *ᵥ v =
        ((1 / 2 * ‖toLp 2 (gaussOp j *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
      have h5 := star_dotProduct_self_eq (gaussOp j *ᵥ v)
      rw [← star_dotProduct_mulVec_of_isHermitian (isHermitian_gaussOp j), mulVec_mulVec, h2,
        smul_mulVec, dotProduct_smul, smul_eq_mul] at h5
      push_cast at h5 ⊢
      linear_combination (1 / 2 : ℂ) * h5
    rw [h4, Complex.ofReal_re]
    positivity
  rw [h1, sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact sum_nonneg fun j _ ↦ h3 j

/-- The violation as an expectation in the evolved state. -/
theorem violation_eq_expectation {H : Matrix (Config 4) (Config 4) ℂ} (hH : H.IsHermitian)
    {ψ : Config 4 → ℂ} (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) :
    violation H ψ t = 1 / 4 * (star (exp ((-t) • (Complex.I • H)) *ᵥ ψ) ⬝ᵥ
      (oddCharge 4 + (4 : ℂ) • 1) *ᵥ (exp ((-t) • (Complex.I • H)) *ᵥ ψ)).re := by
  set U := exp ((-t) • (Complex.I • H))
  have hU : U ∈ unitary (Matrix (Config 4) (Config 4) ℂ) := exp_smul_I_smul_mem_unitary hH (-t)
  have h1 := exp_smul_mul_exp_neg_smul (Complex.I • H) t
  have h2 : exp (t • (Complex.I • H)) = Uᴴ := by
    rw [← mul_one (exp (t • (Complex.I • H))), ← (Unitary.mem_iff.mp hU).2, ← mul_assoc, h1,
      one_mul, star_eq_conjTranspose]
  have h3 : star ψ ⬝ᵥ flow H t (oddCharge 4) *ᵥ ψ =
      star (U *ᵥ ψ) ⬝ᵥ oddCharge 4 *ᵥ (U *ᵥ ψ) := by
    rw [flow, h2, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  have h4 : ‖toLp 2 (U *ᵥ ψ)‖ = 1 := by rw [norm_toLp_mulVec_of_mem_unitary hU, hψ]
  rw [violation_eq hψ, h3, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
    star_dotProduct_self h4, Complex.add_re]
  norm_num
  ring

/-- The frequency of the second state for `c₁ + c₂ = 0`, `c₃ = c₄ = c`:
`ω² = 8 c² f⁴ / ((1 + f²) (1 + 2 f⁴))` with `f = J_f / J_a`. -/
def freqSecond (f c : ℝ) : ℝ := √(8 * c ^ 2 * f ^ 4 / ((1 + f ^ 2) * (1 + 2 * f ^ 4)))

/-- The frequency of the first state for `c₁ + c₂ = 0`, `c₃ = c₄ = c`:
`ω² = 4 c² / (3 (1 + f²))` with `f = J_f / J_a`. -/
def freqFirst (f c : ℝ) : ℝ := √(4 * c ^ 2 / (3 * (1 + f ^ 2)))

/-- The weight of the first state in the product state. -/
def weightFirst (f : ℝ) : ℝ := f ^ 2 / (2 * (1 + f ^ 2))

/-- The weight of the second state in the product state. -/
def weightSecond (f : ℝ) : ℝ := (1 - 2 * f ^ 2) ^ 2 / (4 * (1 + 2 * f ^ 4))

/-- One half of the oscillating vector minus the stationary one, in terms of the state and of its
translate. -/
theorem oddCharge_mulVec_oscillation {x x' z : Config 4 → ℂ}
    (h : oddCharge 4 *ᵥ x = (-4 : ℂ) • x) (h' : oddCharge 4 *ᵥ x' = (4 : ℂ) • x')
    (hz : oddCharge 4 *ᵥ z = 0) (a b : ℂ) :
    oddCharge 4 *ᵥ ((1 / 2 : ℂ) • (a • (x + x') - b • z - (x' - x))) =
      (-2 * (a + 1)) • x + (2 * (a - 1)) • x' := by
  simp only [mulVec_smul, mulVec_sub, mulVec_add, h, h', hz]
  module

/-- The two resonant pairs together: the expectation of the odd charge. -/
theorem star_dotProduct_oddCharge_oscillation {x x' z w w' y : Config 4 → ℂ} {N M : ℝ}
    (hx : oddCharge 4 *ᵥ x = (-4 : ℂ) • x) (hx' : oddCharge 4 *ᵥ x' = (4 : ℂ) • x')
    (hz : oddCharge 4 *ᵥ z = 0) (hw : oddCharge 4 *ᵥ w = (-4 : ℂ) • w)
    (hw' : oddCharge 4 *ᵥ w' = (4 : ℂ) • w') (hy : oddCharge 4 *ᵥ y = 0)
    (nx : star x ⬝ᵥ x = (N : ℂ)) (nx' : star x' ⬝ᵥ x' = (N : ℂ)) (nw : star w ⬝ᵥ w = (M : ℂ))
    (nw' : star w' ⬝ᵥ w' = (M : ℂ)) (o : star x ⬝ᵥ w = 0) (o' : star x' ⬝ᵥ w' = 0)
    (p q a a' : ℝ) (b b' : ℂ) :
    (star ((p : ℂ) • (1 / 2 : ℂ) • ((a : ℂ) • (x + x') - b • z - (x' - x)) +
      (q : ℂ) • (1 / 2 : ℂ) • ((a' : ℂ) • (w + w') - b' • y - (w' - w))) ⬝ᵥ oddCharge 4 *ᵥ
        ((p : ℂ) • (1 / 2 : ℂ) • ((a : ℂ) • (x + x') - b • z - (x' - x)) +
          (q : ℂ) • (1 / 2 : ℂ) • ((a' : ℂ) • (w + w') - b' • y - (w' - w)))).re =
      -4 * (p ^ 2 * N * a + q ^ 2 * M * a') := by
  have hO : (oddCharge 4).IsHermitian := isHermitian_oddCharge
  have ex : oddCharge 4 *ᵥ x = ((-4 : ℝ) : ℂ) • x := by rw [hx]; norm_num
  have ex' : oddCharge 4 *ᵥ x' = ((4 : ℝ) : ℂ) • x' := by rw [hx']; norm_num
  have ew : oddCharge 4 *ᵥ w = ((-4 : ℝ) : ℂ) • w := by rw [hw]; norm_num
  have ew' : oddCharge 4 *ᵥ w' = ((4 : ℝ) : ℂ) • w' := by rw [hw']; norm_num
  have ez : oddCharge 4 *ᵥ z = ((0 : ℝ) : ℂ) • z := by rw [hz]; simp
  have ey : oddCharge 4 *ᵥ y = ((0 : ℝ) : ℂ) • y := by rw [hy]; simp
  have n1 : (-4 : ℝ) ≠ 4 := by norm_num
  have n2 : (4 : ℝ) ≠ -4 := by norm_num
  have n3 : (0 : ℝ) ≠ -4 := by norm_num
  have n4 : (0 : ℝ) ≠ 4 := by norm_num
  have q1 : star w ⬝ᵥ x = 0 := by
    rw [star_dotProduct, o, star_zero]
  have q2 : star w' ⬝ᵥ x' = 0 := by
    rw [star_dotProduct, o', star_zero]
  have e : oddCharge 4 *ᵥ
      ((p : ℂ) • (1 / 2 : ℂ) • ((a : ℂ) • (x + x') - b • z - (x' - x)) +
        (q : ℂ) • (1 / 2 : ℂ) • ((a' : ℂ) • (w + w') - b' • y - (w' - w))) =
      (p * (-2 * (a + 1)) : ℂ) • x + (p * (2 * (a - 1)) : ℂ) • x' +
        ((q * (-2 * (a' + 1)) : ℂ) • w + (q * (2 * (a' - 1)) : ℂ) • w') := by
    rw [mulVec_add, mulVec_smul (oddCharge 4) (p : ℂ), mulVec_smul (oddCharge 4) (q : ℂ),
      oddCharge_mulVec_oscillation hx hx' hz, oddCharge_mulVec_oscillation hw hw' hy]
    module
  have e' : (p : ℂ) • (1 / 2 : ℂ) • ((a : ℂ) • (x + x') - b • z - (x' - x)) +
      (q : ℂ) • (1 / 2 : ℂ) • ((a' : ℂ) • (w + w') - b' • y - (w' - w)) =
      ((p * ((a + 1) / 2) : ℝ) : ℂ) • x + ((p * ((a - 1) / 2) : ℝ) : ℂ) • x' +
        (-(p * b / 2)) • z + (((q * ((a' + 1) / 2) : ℝ) : ℂ) • w +
          ((q * ((a' - 1) / 2) : ℝ) : ℂ) • w' + (-(q * b' / 2)) • y) := by
    push_cast
    module
  rw [e, e']
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    nx, nx', nw, nw', o, o', q1, q2, star_dotProduct_eq_zero hO ex ex' n1,
    star_dotProduct_eq_zero hO ex' ex n2, star_dotProduct_eq_zero hO ew ew' n1,
    star_dotProduct_eq_zero hO ew' ew n2, star_dotProduct_eq_zero hO ex ew' n1,
    star_dotProduct_eq_zero hO ex' ew n2, star_dotProduct_eq_zero hO ew ex' n1,
    star_dotProduct_eq_zero hO ew' ex n2, star_dotProduct_eq_zero hO ez ex n3,
    star_dotProduct_eq_zero hO ez ex' n4, star_dotProduct_eq_zero hO ez ew n3,
    star_dotProduct_eq_zero hO ez ew' n4, star_dotProduct_eq_zero hO ey ex n3,
    star_dotProduct_eq_zero hO ey ex' n4, star_dotProduct_eq_zero hO ey ew n3,
    star_dotProduct_eq_zero hO ey ew' n4, smul_eq_mul, mul_zero, add_zero, zero_add,
    Complex.star_def, Complex.conj_ofReal]
  have h : ∀ r : ℝ, ∀ t : ℂ, t = (r : ℂ) → t.re = r := fun r t h ↦ by rw [h, Complex.ofReal_re]
  refine h _ _ ?_
  push_cast
  ring

theorem freqFirst_sq (f c : ℝ) :
    freqFirst f c ^ 2 = 4 * (c ^ 2 - c * c + c ^ 2) / (3 * (1 + f ^ 2)) := by
  rw [freqFirst, Real.sq_sqrt (by positivity)]
  ring

theorem freqSecond_sq (f c : ℝ) :
    freqSecond f c ^ 2 = 8 * c ^ 2 * f ^ 4 / ((1 + f ^ 2) * (1 + 2 * f ^ 4)) := by
  rw [freqSecond, Real.sq_sqrt (by positivity)]

theorem eq_zero_of_freqFirst {f c : ℝ} (h : freqFirst f c = 0) : c = 0 := by
  by_contra hc
  exact absurd h (Real.sqrt_pos.mpr (by positivity)).ne'

theorem eq_zero_of_freqSecond {f c : ℝ} (hf : f ≠ 0) (h : freqSecond f c = 0) : c = 0 := by
  by_contra hc
  have hf4 : 0 < f ^ 4 := by positivity
  exact absurd h (Real.sqrt_pos.mpr (by positivity)).ne'

/-- One half of the oscillating vector minus the stationary one is bounded in the time. -/
theorem norm_half_oscillation_le (ω s : ℝ) (v z m : Config 4 → ℂ) :
    ‖toLp 2 ((1 / 2 : ℂ) • ((Real.cos (ω * s) : ℂ) • v -
      (Complex.I * (Real.sin (ω * s) / ω : ℝ)) • z - m))‖ ≤
        ‖toLp 2 v‖ + |ω⁻¹| * ‖toLp 2 z‖ + ‖toLp 2 m‖ := by
  rw [toLp_smul, norm_smul, toLp_sub _ _ m]
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have h4 := (norm_sub_le (toLp 2 ((Real.cos (ω * s) : ℂ) • v -
    (Complex.I * (Real.sin (ω * s) / ω : ℝ)) • z)) (toLp 2 m)).trans
      (add_le_add_left (norm_oscillation_le ω s v z) _)
  have h5 : 0 ≤ ‖toLp 2 v‖ + |ω⁻¹| * ‖toLp 2 z‖ + ‖toLp 2 m‖ := by positivity
  rw [h3]
  linarith

theorem coeffX_sq : coeffX f ^ 2 * (8 * (1 + f ^ 2)) = weightFirst f := by
  rw [coeffX, weightFirst]
  field_simp
  ring

theorem coeffW_sq : coeffW f ^ 2 * (16 * (1 + 2 * f ^ 4)) = weightSecond f := by
  rw [coeffW, weightSecond]
  field_simp
  ring

theorem norm_sourceState : ‖toLp 2 sourceState‖ = 1 := by
  have h := star_dotProduct_self_eq sourceState
  rw [sourceState, ← Pi.single_star, star_one, single_one_dotProduct, Pi.single_eq_same] at h
  have h1 : ‖toLp 2 sourceState‖ ^ 2 = 1 := by exact_mod_cast h.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

/-- The translation preserves the inner product. -/
theorem star_translation_mulVec_dotProduct (a b : Config 4 → ℂ) :
    star (translation 4 *ᵥ a) ⬝ᵥ translation 4 *ᵥ b = star a ⬝ᵥ b := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    (Unitary.mem_iff.mp translation_mem_unitary).1, one_mulVec]

/-- The part of the product state with the energy zero has the weight `p + q`. -/
theorem norm_sq_resonantPart :
    ‖toLp 2 ((coeffX f : ℂ) • initialVec f + (coeffW f : ℂ) • secondVec f)‖ ^ 2 =
      weightFirst f + weightSecond f := by
  have o := star_initialVec_dotProduct_secondVec (f := f)
  have o' : star (secondVec f) ⬝ᵥ initialVec f = 0 := by rw [star_dotProduct, o, star_zero]
  have h := star_dotProduct_self_eq
    ((coeffX f : ℂ) • initialVec f + (coeffW f : ℂ) • secondVec f)
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, star_dotProduct_self_eq, norm_sq_initialVec, norm_sq_secondVec, o, o',
    smul_eq_mul, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal] at h
  rw [← coeffX_sq, ← coeffW_sq]
  have h' :
      ((‖toLp 2 ((coeffX f : ℂ) • initialVec f + (coeffW f : ℂ) • secondVec f)‖ ^ 2 : ℝ) : ℂ) =
      ((coeffX f ^ 2 * (8 * (1 + f ^ 2)) + coeffW f ^ 2 * (16 * (1 + 2 * f ^ 4)) : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    ring
  exact_mod_cast h'

set_option maxHeartbeats 365000 in
-- The two resonant pairs enter the same quadratic expectation on the four-site space.
set_option maxRecDepth 4096 in
/-- **A lower bound for the violation of the product state of the source.** Let `J_a, J_f ≠ 0`,
`c₁ + c₂ = 0` and `c₃ = c₄ = c`. At the time `s / λ` the violation is at least
`p (1 - cos(ω s)) + q (1 - cos(ω' s)) - C |λ| (1 + |s|)`. -/
theorem exists_le_violation_sourceState (hJa : Ja ≠ 0) (hf : f ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ lam s : ℝ, lam ≠ 0 →
      weightFirst f * (1 - Real.cos (freqFirst f c * s)) +
        weightSecond f * (1 - Real.cos (freqSecond f c * s)) - C * (|lam| * (1 + |s|)) ≤
          violation (faulty 4 Ja (Ja * f) c₁ (-c₁) c c lam) sourceState (s / lam) := by
  set H₀ := hamiltonian 4 Ja (Ja * f) with hH₀
  set H₁ := errorTerm 4 c₁ (-c₁) c c with hH₁
  have hh : ∀ lam : ℝ, (H₀ + (lam : ℂ) • H₁).IsHermitian := fun lam ↦
    isHermitian_faulty Ja (Ja * f) c₁ (-c₁) c c lam
  have hh₀ : H₀.IsHermitian := by simpa using hh 0
  have hh₁ : H₁.IsHermitian := by simpa using (hh 1).sub hh₀
  set x := initialVec f with hx
  set x' := translatedVec f with hx'
  set w := secondVec f with hw
  set w' := secondVec' f with hw'
  set zx := partnerZero f c c with hzx
  set zw := secondPartner f c with hzw
  set ωx := freqFirst f c with hωx
  set ωw := freqSecond f c with hωw
  -- the two resonant pairs
  have Px : polyVec f 1 plusY = x + x' := by
    rw [hx, hx', initialVec, translatedVec]
    module
  have Mx : polyVec f (-1) minusY = x' - x := by
    rw [hx, hx', initialVec, translatedVec]
    module
  have Pw : evalWave f 1 plusW = w + w' := by
    rw [hw, hw', secondVec, secondVec']
    module
  have Mw : evalWave f (-1) minusW = w' - w := by
    rw [hw, hw', secondVec, secondVec']
    module
  have eP : ωx ^ 2 = 4 * (c ^ 2 - c * c + c ^ 2) / (3 * (1 + f ^ 2)) := freqFirst_sq f c
  have eW : ωw ^ 2 = 8 * c ^ 2 * f ^ 4 / ((1 + f ^ 2) * (1 + 2 * f ^ 4)) := freqSecond_sq f c
  obtain ⟨u₁, hu₁⟩ := exists_errorTerm_mulVec_plusY c₁ (-c₁) c c hJa hf
  obtain ⟨u₂, hu₂⟩ := exists_errorTerm_mulVec_partnerZero (f := f) c₁ (-c₁) c c hJa
  obtain ⟨u₃, hu₃⟩ := exists_errorTerm_mulVec_minusY c₁ (-c₁) c c hJa hf
  obtain ⟨v₁, hv₁⟩ := exists_errorTerm_mulVec_plusW (f := f) c₁ c hJa
  obtain ⟨v₂, hv₂⟩ := exists_errorTerm_mulVec_secondPartner c₁ c hJa hf
  obtain ⟨v₃, hv₃⟩ := exists_errorTerm_mulVec_minusW (f := f) c₁ c hJa
  have hπ : partnerPi f c₁ (-c₁) c c = 0 := partnerPi_eq_zero (by ring)
  rw [hπ, zero_add, Mx] at hu₃
  rw [← eP, Px] at hu₂
  rw [Px] at hu₁
  rw [← eW, Pw] at hv₂
  rw [Pw] at hv₁
  rw [Mw] at hv₃
  have zPx : H₀ *ᵥ (x + x') = 0 := Px ▸ isZeroMode_plusY.hamiltonian_mulVec_eq_zero (f := f) Ja
  have zMx : H₀ *ᵥ (x' - x) = 0 := Mx ▸ isZeroMode_minusY.hamiltonian_mulVec_eq_zero (f := f) Ja
  have zPw : H₀ *ᵥ (w + w') = 0 := Pw ▸ hamiltonian_mulVec_evalWave_eq_zero isLinCert_plusW0 Ja f
  have zMw : H₀ *ᵥ (w' - w) = 0 := Mw ▸ hamiltonian_mulVec_evalWave_eq_zero isLinCert_minusW0 Ja f
  have zzx : H₀ *ᵥ zx = 0 := by
    rw [hzx, partnerZero, mulVec_add, mulVec_smul, mulVec_smul,
      isZeroMode_plusZ3.hamiltonian_mulVec_eq_zero, isZeroMode_plusZ4.hamiltonian_mulVec_eq_zero]
    simp
  have zzw : H₀ *ᵥ zw = 0 := by
    rw [hzw, secondPartner, mulVec_smul, hamiltonian_mulVec_evalWave_eq_zero isLinCert_plusA0,
      smul_zero]
  obtain ⟨Cx, hCx, bx⟩ := exists_norm_exp_sub_half_oscillation_le hh₀ hh₁ zPx zMx zzx hu₁ hu₂
    (fun h ↦ partnerZero_eq_zero f (by rw [eq_zero_of_freqFirst h]; ring)) hu₃
  obtain ⟨Cw, hCw, bw⟩ := exists_norm_exp_sub_half_oscillation_le hh₀ hh₁ zPw zMw zzw hv₁ hv₂
    (fun h ↦ by rw [hzw, secondPartner, eq_zero_of_freqSecond hf h]; simp) hv₃
  have half : ∀ v v' : Config 4 → ℂ, (1 / 2 : ℂ) • ((v + v') - (v' - v)) = v := fun v v' ↦ by
    module
  rw [half] at bx bw
  -- the product state
  obtain ⟨r, hr⟩ := exists_sourceState_eq (f := f) hJa
  rw [← hH₀] at hr
  unfold faulty
  rw [← hH₀, ← hH₁]
  clear_value H₀ H₁
  set p := coeffX f with hp
  set q := coeffW f with hq
  set Q := (p : ℂ) • x + (q : ℂ) • w with hQ
  set O := oddCharge 4 with hO
  set T := O + (4 : ℂ) • 1 with hT
  have hOh : O.IsHermitian := isHermitian_oddCharge
  have hTh : T.IsHermitian := hOh.add (by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
    simp)
  let K : ℝ := |p| * (‖toLp 2 (x + x')‖ + |ωx⁻¹| * ‖toLp 2 zx‖ + ‖toLp 2 (x' - x)‖) +
    |q| * (‖toLp 2 (w + w')‖ + |ωw⁻¹| * ‖toLp 2 zw‖ + ‖toLp 2 (w' - w)‖)
  have hK : 0 ≤ K := by positivity
  let C₁ : ℝ := |p| * Cx + |q| * Cw
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨1 / 4 * (‖O‖ * (‖toLp 2 Q‖ + K) * C₁ + 4 * (‖H₁‖ * (‖T‖ * K) * ‖toLp 2 r‖) +
    2 * (‖T‖ * C₁ * ‖toLp 2 (H₀ *ᵥ r)‖)), by positivity, fun lam s hlam ↦ ?_⟩
  have hls : lam * (s / lam) = s := by field_simp
  have bx := bx lam (s / lam)
  have bw := bw lam (s / lam)
  rw [hls] at bx bw
  rw [violation_eq_expectation (hh lam) norm_sourceState, hr]
  set U := exp ((-(s / lam)) • (Complex.I • (H₀ + (lam : ℂ) • H₁))) with hU
  have hUu : U ∈ unitary (Matrix (Config 4) (Config 4) ℂ) :=
    exp_smul_I_smul_mem_unitary (hh lam) _
  set vx := (1 / 2 : ℂ) • ((Real.cos (ωx * s) : ℂ) • (x + x') -
    (Complex.I * (Real.sin (ωx * s) / ωx : ℝ)) • zx - (x' - x)) with hvx
  set vw := (1 / 2 : ℂ) • ((Real.cos (ωw * s) : ℂ) • (w + w') -
    (Complex.I * (Real.sin (ωw * s) / ωw : ℝ)) • zw - (w' - w)) with hvw
  set φ := (p : ℂ) • vx + (q : ℂ) • vw with hφ
  let ε : ℝ := |lam| * (1 + |s|)
  have hε : 0 ≤ ε := by positivity
  have hlε : |lam| ≤ ε := le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg s])
  have hcn : ∀ (a : ℝ) (v : Config 4 → ℂ), ‖toLp 2 ((a : ℂ) • v)‖ = |a| * ‖toLp 2 v‖ :=
    fun a v ↦ by rw [toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖toLp 2 (U *ᵥ Q - φ)‖ ≤ C₁ * ε := by
    have h : U *ᵥ Q - φ = (p : ℂ) • (U *ᵥ x - vx) + (q : ℂ) • (U *ᵥ w - vw) := by
      rw [hQ, hφ, mulVec_add, mulVec_smul, mulVec_smul]
      module
    rw [h, toLp_add]
    refine (norm_add_le _ _).trans ?_
    rw [hcn, hcn]
    calc
      _ ≤ |p| * (Cx * ε) + |q| * (Cw * ε) := add_le_add
        (mul_le_mul_of_nonneg_left bx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left bw (abs_nonneg _))
      _ = _ := by ring
  have h2 : ‖toLp 2 φ‖ ≤ K := by
    rw [hφ, toLp_add]
    refine (norm_add_le _ _).trans ?_
    rw [hcn, hcn]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (norm_half_oscillation_le ωx s _ zx _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_half_oscillation_le ωw s _ zw _) (abs_nonneg _))
  -- expectation in `φ`
  have ox : O *ᵥ x = (-4 : ℂ) • x := oddCharge_mulVec_initialVec
  have ox' : O *ᵥ x' = (4 : ℂ) • x' := oddCharge_mulVec_translatedVec
  have ow : O *ᵥ w = (-4 : ℂ) • w := oddCharge_mulVec_secondVec
  have ow' : O *ᵥ w' = (4 : ℂ) • w' := oddCharge_mulVec_secondVec'
  have ozx : O *ᵥ zx = 0 := oddCharge_mulVec_partnerZero c c
  have ozw : O *ᵥ zw = 0 := oddCharge_mulVec_secondPartner c
  have tx : translation 4 *ᵥ x = x' := translation_mulVec_initialVec
  have tw : translation 4 *ᵥ w = w' := translation_mulVec_secondVec
  have ti := star_translation_mulVec_dotProduct
  have nx : star x ⬝ᵥ x = ((8 * (1 + f ^ 2) : ℝ) : ℂ) := by
    rw [star_dotProduct_self_eq, hx, norm_sq_initialVec]
  have nw : star w ⬝ᵥ w = ((16 * (1 + 2 * f ^ 4) : ℝ) : ℂ) := by
    rw [star_dotProduct_self_eq, hw, norm_sq_secondVec]
  have oxw : star x ⬝ᵥ w = 0 := star_initialVec_dotProduct_secondVec
  have h3 := star_dotProduct_oddCharge_oscillation ox ox' ozx ow ow' ozw nx
    (by rw [← tx, ti, nx]) nw (by rw [← tw, ti, nw]) oxw (by rw [← tx, ← tw, ti, oxw]) p q
    (Real.cos (ωx * s)) (Real.cos (ωw * s)) (Complex.I * (Real.sin (ωx * s) / ωx : ℝ))
    (Complex.I * (Real.sin (ωw * s) / ωw : ℝ))
  change (star φ ⬝ᵥ O *ᵥ φ).re = _ at h3
  have wx : p ^ 2 * (8 * (1 + f ^ 2)) = weightFirst f := coeffX_sq
  have ww : q ^ 2 * (16 * (1 + 2 * f ^ 4)) = weightSecond f := coeffW_sq
  rw [wx, ww] at h3
  have hQn : ‖toLp 2 Q‖ ^ 2 = weightFirst f + weightSecond f := norm_sq_resonantPart
  have h4 := (abs_le.mp (abs_re_star_dotProduct_mulVec_sub_le O (U *ᵥ Q) φ)).1
  rw [norm_toLp_mulVec_of_mem_unitary hUu, h3] at h4
  have h5 : (star (U *ᵥ Q) ⬝ᵥ T *ᵥ (U *ᵥ Q)).re =
      (star (U *ᵥ Q) ⬝ᵥ O *ᵥ (U *ᵥ Q)).re + 4 * (weightFirst f + weightSecond f) := by
    rw [hT, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
      star_dotProduct_self_eq, norm_toLp_mulVec_of_mem_unitary hUu, hQn, Complex.add_re,
      smul_eq_mul]
    refine congrArg (fun v : ℝ ↦ (star (U *ᵥ Q) ⬝ᵥ O *ᵥ (U *ᵥ Q)).re + v) ?_
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- the cross term
  have h6 : H₀ *ᵥ (T *ᵥ φ) = 0 := by
    have z₁ : H₀ *ᵥ x = 0 := by
      rw [← half x x', mulVec_smul, mulVec_sub, zPx, zMx, sub_zero, smul_zero]
    have z₃ : H₀ *ᵥ w = 0 := by
      rw [← half w w', mulVec_smul, mulVec_sub, zPw, zMw, sub_zero, smul_zero]
    have z₂ : H₀ *ᵥ x' = 0 := by rwa [mulVec_add, z₁, zero_add] at zPx
    have z₄ : H₀ *ᵥ w' = 0 := by rwa [mulVec_add, z₃, zero_add] at zPw
    rw [hT, add_mulVec, smul_mulVec, one_mulVec, hφ, mulVec_add O, mulVec_smul O (p : ℂ),
      mulVec_smul O (q : ℂ),
      hvx, hvw, oddCharge_mulVec_oscillation ox ox' ozx, oddCharge_mulVec_oscillation ow ow' ozw]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, z₁, z₂, z₃, z₄, zzx, zzw, smul_zero, add_zero,
      sub_zero]
  have h7 := norm_star_dotProduct_exp_mulVec_range_le (hh lam) h6 r (s / lam)
  have h8 : -(2 * |lam| * (‖H₁‖ * (‖T‖ * K) * ‖toLp 2 r‖) +
      ‖T‖ * (C₁ * ε) * ‖toLp 2 (H₀ *ᵥ r)‖) ≤
        (star (T *ᵥ (U *ᵥ Q)) ⬝ᵥ U *ᵥ (H₀ *ᵥ r)).re := by
    have e : star (T *ᵥ (U *ᵥ Q)) ⬝ᵥ U *ᵥ (H₀ *ᵥ r) =
        star (T *ᵥ φ) ⬝ᵥ U *ᵥ (H₀ *ᵥ r) +
          star (T *ᵥ (U *ᵥ Q - φ)) ⬝ᵥ U *ᵥ (H₀ *ᵥ r) := by
      rw [← add_dotProduct, ← star_add, ← mulVec_add, add_sub_cancel]
    have b1 : ‖star (T *ᵥ φ) ⬝ᵥ U *ᵥ (H₀ *ᵥ r)‖ ≤
        2 * |lam| * (‖H₁‖ * (‖T‖ * K) * ‖toLp 2 r‖) := by
      refine h7.trans ?_
      have := (norm_toLp_mulVec_le T φ).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg T))
      gcongr
    have b2 : ‖star (T *ᵥ (U *ᵥ Q - φ)) ⬝ᵥ U *ᵥ (H₀ *ᵥ r)‖ ≤
        ‖T‖ * (C₁ * ε) * ‖toLp 2 (H₀ *ᵥ r)‖ := by
      refine (norm_star_dotProduct_le _ _).trans ?_
      rw [norm_toLp_mulVec_of_mem_unitary hUu]
      have := (norm_toLp_mulVec_le T (U *ᵥ Q - φ)).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg T))
      gcongr
    rw [e]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans
      ((norm_add_le _ _).trans (add_le_add b1 b2)))).1
  have h9 := le_re_star_add_dotProduct_mulVec hTh re_star_dotProduct_sum_gaussOp_nonneg (U *ᵥ Q)
    (U *ᵥ (H₀ *ᵥ r))
  rw [← mulVec_add] at h9
  have h10 : ‖O‖ * (‖toLp 2 Q‖ + ‖toLp 2 φ‖) * ‖toLp 2 (U *ᵥ Q - φ)‖ ≤
      ‖O‖ * (‖toLp 2 Q‖ + K) * (C₁ * ε) := by gcongr
  have h11 : 2 * |lam| * (‖H₁‖ * (‖T‖ * K) * ‖toLp 2 r‖) ≤
      2 * ε * (‖H₁‖ * (‖T‖ * K) * ‖toLp 2 r‖) := by gcongr
  rw [h5] at h9
  change _ - _ * ε ≤ _
  linarith

/-- **The product state of the source exceeds full violation at a time of the order `1/λ`.** Let
`J_f² ≥ 3 J_a² > 0`, and let the error have `c₁ + c₂ = 0` and `c₃ = c₄ = c ≠ 0`. At the time
`s / λ` with `s = 2π / (3 ω)`, `ω² = 4 c² J_a² / (3 (J_a² + J_f²))`, the violation of the staggered
product state is at least `1 + 1/25`, for all small `λ`. -/
theorem exists_le_violation_sourceState_of_le (hJa : Ja ≠ 0) (hJ : 3 * Ja ^ 2 ≤ Jf ^ 2)
    (hc : c ≠ 0) :
    ∃ s lam₀ : ℝ, 0 < s ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      1 + 1 / 25 ≤ violation (faulty 4 Ja Jf c₁ (-c₁) c c lam) sourceState (s / lam) := by
  obtain ⟨f, rfl⟩ : ∃ f, Jf = Ja * f := ⟨Jf / Ja, by field_simp⟩
  have hf3 : 3 ≤ f ^ 2 := by
    have h1 : 0 < Ja ^ 2 := by positivity
    rw [mul_pow] at hJ
    nlinarith
  have hf : f ≠ 0 := by
    rintro rfl
    norm_num at hf3
  obtain ⟨C, hC, h⟩ := exists_le_violation_sourceState (f := f) c₁ c hJa hf
  set ω := freqFirst f c with hω
  set ω' := freqSecond f c with hω'
  have h0 : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  -- the ratio of the frequencies lies between `1` and `2`
  have r1 : ω ≤ ω' := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ c ^ 2 * (1 + f ^ 2) * (4 * (f ^ 2) ^ 2 - 1) :=
      mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have r2 : ω' ≤ 2 * ω := by
    have e : 2 * ω = √(4 * (4 * c ^ 2 / (3 * (1 + f ^ 2)))) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      norm_num [hω, freqFirst]
    rw [e, hω', freqSecond]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ c ^ 2 * (1 + f ^ 2) * (2 + f ^ 4) := by positivity
    nlinarith
  let s : ℝ := 2 * Real.pi / (3 * ω)
  have hs : 0 < s := by
    have := Real.pi_pos
    positivity
  have es : ω * s = 2 * Real.pi / 3 := by
    simp only [s]
    field_simp
  have c1 : Real.cos (ω * s) = -(1 / 2) := by
    rw [es, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have c2 : Real.cos (ω' * s) ≤ -(1 / 2) := by
    have h1 : 2 * Real.pi / 3 ≤ ω' * s := es ▸ mul_le_mul_of_nonneg_right r1 hs.le
    have h2 : ω' * s ≤ 4 * Real.pi / 3 := by
      have := mul_le_mul_of_nonneg_right r2 hs.le
      linarith
    have h3 : Real.cos (ω' * s) = -Real.cos |ω' * s - Real.pi| := by
      rw [Real.cos_abs, Real.cos_sub_pi, neg_neg]
    have h4 : |ω' * s - Real.pi| ≤ Real.pi / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h5 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h4
    rw [Real.cos_pi_div_three] at h5
    linarith
  -- the weights
  have w1 : 3 / 8 ≤ weightFirst f := by
    rw [weightFirst, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have w2 : 25 / 76 ≤ weightSecond f := by
    rw [weightSecond, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hD : 0 < C * (1 + |s|) + 1 := by positivity
  refine ⟨s, 1 / 100 / (C * (1 + |s|) + 1), hs, by positivity, fun lam hl hl' ↦ ?_⟩
  have h1 := h lam s hl.ne'
  rw [c1, abs_of_pos hl] at h1
  rw [le_div_iff₀ hD] at hl'
  have h2 : C * (lam * (1 + |s|)) ≤ 1 / 100 := by nlinarith
  have h3 : weightSecond f * (3 / 2) ≤ weightSecond f * (1 - Real.cos (ω' * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

end Z2Staircase

end LGT

end
