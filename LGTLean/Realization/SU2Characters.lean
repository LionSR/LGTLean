/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.UnitaryLink
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The characters of `SU(2)` on the link space

The character of the representation of spin `J / 2` of `SU(2)` is a polynomial in the trace
`w(g) = tr g` of the defining representation: `χ_0 = 1`, `χ_1 = w` and
`χ_{J + 2} = w χ_{J + 1} - χ_J`, that is `χ_J = S_J(w)` for the rescaled Chebyshev polynomials
`S_J` (`LGT.RepFunctions.spinCharacter`). This file proves, for the representative functions of the
defining representation,

* **the electric energy**: `E² χ_J = (J (J + 2) / 4) χ_J`
  (`LGT.RepFunctions.casimir_spinCharacter`). The operator `E²` acts on a polynomial in `w` by
  `E² P(w) = (3 / 4) w P'(w) + (w² / 4 - 1) P''(w)` (`LGT.RepFunctions.casimir_aeval_traceFun`), by
  the completeness relation of the generators and `det g = 1`, and `S_J` solves this differential
  equation;
* **completeness**: every representative function that is constant on the conjugacy classes is a
  finite combination of the `χ_J` (`LGT.RepFunctions.mem_span_spinCharacter`).

For the completeness, let `R(c, s)` be the rotation matrix with the entries `c, -s, s, c`,
`c² + s² = 1`. A representative function has the values `P(c) + s Q(c)` on these matrices, with
polynomials `P` and `Q`. As `R(c, s)` and `R(c, -s)` are conjugate, `s Q(c) = 0` for a class
function. Every element `g` of `SU(2)` is conjugate to `R(c, s)` with `c = tr g / 2`, so the
function is `P(w / 2)`. The Peter–Weyl theorem is not used.

The proofs are not taken from a source.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

namespace RepFunctions

/-- The defining representation of `SU(2)`. -/
local notation "D₂" => specialUnitaryHom (Fin 2)

/-- The function `w(g) = tr g`. -/
def traceFun : Space D₂ :=
  coeff D₂ 0 0 + coeff D₂ 1 1

@[simp]
theorem traceFun_apply (g : specialUnitaryGroup (Fin 2) ℂ) :
    traceFun.val g = (D₂ g).trace := by
  rw [traceFun, add_apply, Matrix.trace_fin_two, coeff_apply, coeff_apply]

/-- **The character of spin `J / 2`**, `χ_J = S_J(w)`: `χ_0 = 1`, `χ_1 = w` and
`χ_{J + 2} = w χ_{J + 1} - χ_J`. -/
def spinCharacter (J : ℕ) : Space D₂ :=
  aeval traceFun (Chebyshev.S ℂ J)

theorem spinCharacter_eq (J : ℕ) : spinCharacter J = aeval traceFun (Chebyshev.S ℂ J) :=
  rfl

theorem val_aeval_traceFun (P : ℂ[X]) (g : specialUnitaryGroup (Fin 2) ℂ) :
    (aeval traceFun P).val g = P.eval (D₂ g).trace := by
  rw [← eval_apply, ← Polynomial.aeval_algHom_apply, eval_apply, traceFun_apply,
    Polynomial.coe_aeval_eq_eval]

theorem spinCharacter_apply (J : ℕ) (g : specialUnitaryGroup (Fin 2) ℂ) :
    (spinCharacter J).val g = (Chebyshev.S ℂ J).eval (D₂ g).trace :=
  val_aeval_traceFun _ g

/-- An inverse has the same trace in `SU(2)`. -/
theorem trace_specialUnitaryHom_inv (g : specialUnitaryGroup (Fin 2) ℂ) :
    (D₂ g⁻¹).trace = (D₂ g).trace := by
  have h1 : (D₂ g).det = 1 := (mem_specialUnitaryGroup_iff.mp g.property).2
  have h2 : D₂ g⁻¹ = (D₂ g).adjugate := by
    have h3 : D₂ g⁻¹ * D₂ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    calc D₂ g⁻¹ = D₂ g⁻¹ * (D₂ g * (D₂ g).adjugate) := by
          rw [Matrix.mul_adjugate, h1, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  rw [h2, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

/-! ### The electric energy -/

section Casimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₂}

theorem leftGen_traceFun_apply (X : lieAlgebra D₂) (g : specialUnitaryGroup (Fin 2) ℂ) :
    (leftGen D₂ X traceFun).val g = -(X.val * D₂ g).trace := by
  have h : leftGen D₂ X traceFun = leftGen D₂ X (coeff D₂ 0 0) + leftGen D₂ X (coeff D₂ 1 1) :=
    map_add _ _ _
  rw [h, add_apply, leftGen_coeff_apply, leftGen_coeff_apply, Matrix.trace_fin_two, neg_add]

theorem casimir_traceFun (hT : IsColourBasis T) :
    casimir T traceFun = (3 / 4 : ℂ) • traceFun := by
  have h : ∑ e, (T e).val * (T e).val = (3 / 4 : ℂ) • 1 := by
    rw [hT.sum_mul_self_specialUnitary]
    norm_num
  rw [traceFun, map_add, casimir_coeff_of_eq_smul h, casimir_coeff_of_eq_smul h, smul_add]

/-- `Σ_a (E_a w)² = w² / 4 - 1`, by the completeness relation and `det g = 1`. -/
theorem sum_leftGen_traceFun_sq (hT : IsColourBasis T) :
    ∑ a, leftGen D₂ (T a) traceFun * leftGen D₂ (T a) traceFun =
      (1 / 4 : ℂ) • (traceFun * traceFun) - 1 := by
  refine ext fun g ↦ ?_
  have h1 : (D₂ g).det = 1 := (mem_specialUnitaryGroup_iff.mp g.property).2
  have h2 := fun i j k l ↦ hT.fierz_of_trace mem_lieAlgebra_specialUnitary i j k l
  rw [sum_apply]
  simp only [mul_apply, leftGen_traceFun_apply]
  have h3 : ∀ a, -((T a).val * D₂ g).trace * -((T a).val * D₂ g).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, ((T a).val i j * (T a).val k l) * (D₂ g j i * D₂ g l k) := fun a ↦ by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ h3 a]
  have h4 : ∀ i j k l, ∑ a, ((T a).val i j * (T a).val k l) * (D₂ g j i * D₂ g l k) =
      ((if i = l ∧ j = k then 1 else 0) -
        (if i = j then 1 else 0) * (if k = l then 1 else 0) / 2) / 2 * (D₂ g j i * D₂ g l k) :=
    fun i j k l ↦ by
      rw [← Finset.sum_mul]
      have h5 := h2 i j k l
      rw [Fintype.card_fin, Nat.cast_ofNat] at h5
      rw [← h5, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
  have h5 : ∑ a, ∑ i, ∑ j, ∑ k, ∑ l,
      ((T a).val i j * (T a).val k l) * (D₂ g j i * D₂ g l k) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ((T a).val i j * (T a).val k l) * (D₂ g j i * D₂ g l k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h5]
  simp only [h4]
  change _ = (1 / 4 : ℂ) * (traceFun.val g * traceFun.val g) - 1
  rw [traceFun_apply, Matrix.trace_fin_two]
  rw [Matrix.det_fin_two] at h1
  simp only [Fin.sum_univ_two]
  norm_num
  simp only [specialUnitaryHom_apply] at h1
  linear_combination -h1

/-- **The electric energy on the polynomials in the trace**:
`E² P(w) = (3 / 4) w P'(w) + (w² / 4 - 1) P''(w)`. -/
theorem casimir_aeval_traceFun (hT : IsColourBasis T) (P : ℂ[X]) :
    casimir T (aeval traceFun P) =
      aeval traceFun (C (3 / 4) * X * derivative P +
        (C (1 / 4) * X ^ 2 - 1) * derivative (derivative P)) := by
  have h1 : ∀ (Y : lieAlgebra D₂) (Q : ℂ[X]), leftGen D₂ Y (aeval traceFun Q) =
      aeval traceFun (derivative Q) * leftGen D₂ Y traceFun := fun Y Q ↦
    ((leftDer D₂ Y).map_aeval Q traceFun).trans (smul_eq_mul _ _)
  have h2 : ∀ a, leftGen D₂ (T a) (leftGen D₂ (T a) (aeval traceFun P)) =
      aeval traceFun (derivative P) * leftGen D₂ (T a) (leftGen D₂ (T a) traceFun) +
        aeval traceFun (derivative (derivative P)) *
          (leftGen D₂ (T a) traceFun * leftGen D₂ (T a) traceFun) := fun a ↦ by
    rw [h1, leftGen_mul, h1]
    ring
  rw [casimir_apply, Finset.sum_congr rfl fun a _ ↦ h2 a, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← casimir_apply, casimir_traceFun hT,
    sum_leftGen_traceFun_sq hT]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one,
    Algebra.smul_def]
  ring

/-- **The electric energy of the character of spin `J / 2`** is `j (j + 1) = J (J + 2) / 4`. -/
theorem casimir_spinCharacter (hT : IsColourBasis T) (J : ℕ) :
    casimir T (spinCharacter J) = ((J * (J + 2) / 4 : ℝ) : ℂ) • spinCharacter J := by
  have h1 : (X ^ 2 - 4) * derivative (derivative (Chebyshev.S ℂ J)) +
      3 * X * derivative (Chebyshev.S ℂ J) = ((J : ℂ[X]) * ((J : ℂ[X]) + 2)) * Chebyshev.S ℂ J := by
    have h2 := Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℂ) (J : ℤ)
    rw [← Chebyshev.S_comp_two_mul_X, Function.iterate_succ, Function.iterate_one,
      Function.comp_apply] at h2
    have h3 : ∀ Q : ℂ[X], derivative (Q.comp (2 * X)) = 2 * (derivative Q).comp (2 * X) :=
      fun Q ↦ by
        rw [derivative_comp, derivative_mul, derivative_X, derivative_ofNat]
        ring
    rw [h3, derivative_mul, derivative_ofNat, zero_mul, zero_add, h3] at h2
    have h4 : ∀ Q Q' : ℂ[X], Q.comp (2 * X) = Q'.comp (2 * X) → Q = Q' := fun Q Q' h ↦ by
      have h5 := congrArg (fun q ↦ q.comp (C (1 / 2) * X)) h
      have h6 : (2 * X : ℂ[X]).comp (C (1 / 2) * X) = X := by
        rw [show (2 : ℂ[X]) = C 2 from rfl, mul_comp, X_comp, C_comp, ← mul_assoc, ← C_mul]
        norm_num
      simpa only [comp_assoc, h6, comp_X] using h5
    refine h4 _ _ ?_
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, natCast_comp]
    push_cast at h2
    linear_combination -h2
  rw [spinCharacter_eq, casimir_aeval_traceFun hT]
  refine (congrArg (aeval traceFun) ?_).trans
    ((aeval traceFun).toLinearMap.map_smul _ (Chebyshev.S ℂ J))
  have h2 : C (((J * (J + 2) / 4 : ℝ) : ℂ)) = C (1 / 4 : ℂ) * ((J : ℂ[X]) * ((J : ℂ[X]) + 2)) := by
    rw [← C_eq_natCast, ← C_ofNat, ← C_add, ← C_mul, ← C_mul]
    congr 1
    push_cast
    ring
  have h3 : C (3 / 4 : ℂ) = C (1 / 4) * 3 := by
    rw [← C_ofNat, ← C_mul]
    norm_num
  have h4 : C (1 / 4 : ℂ) * 4 = 1 := by
    rw [← C_ofNat, ← C_mul]
    norm_num
  rw [smul_eq_C_mul, h2, h3]
  linear_combination C (1 / 4 : ℂ) * h1 + derivative (derivative (Chebyshev.S ℂ J)) * h4

end Casimir

/-! ### Conjugacy classes -/

/-- The matrix with the rows `(z, u)` and `(-ū, z̄)`. -/
private def quat (z u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, u; -star u, star z]

private theorem quat_mem {z u : ℂ} (h : z * star z + u * star u = 1) :
    quat z u ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · have h1 : star (quat z u) = !![star z, -u; star u, z] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [quat]
    rw [h1, quat, Matrix.mul_fin_two, Matrix.one_fin_two]
    congr 1
    refine congrArg₂ _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))
      (congrArg₂ _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)) rfl)
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  · rw [quat, Matrix.det_fin_two_of]
    linear_combination h

private theorem exists_eq_quat (g : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ z u : ℂ, g.val = quat z u ∧ z * star z + u * star u = 1 := by
  have h1 := (mem_specialUnitaryGroup_iff.mp g.property).2
  have h2 := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g.property).1
  have h3 : star g.val = g.val.adjugate := by
    calc star g.val = star g.val * (g.val * g.val.adjugate) := by
          rw [Matrix.mul_adjugate, h1, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h4 := congrFun₂ h3 0 0
  have h5 := congrFun₂ h3 1 0
  rw [Matrix.adjugate_fin_two] at h4 h5
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h4 h5
  refine ⟨g.val 0 0, g.val 0 1, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quat, h4, h5]
  · rw [Matrix.det_fin_two] at h1
    rw [h4, h5]
    linear_combination h1

/-- The rotation matrix `R(c, s)`. -/
private def rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨quat c (-s), quat_mem (by
    simp only [Complex.star_def, map_neg, Complex.conj_ofReal]
    exact_mod_cast (by linarith : c * c + -s * -s = 1))⟩

private theorem isConj_of_quat {g g' : specialUnitaryGroup (Fin 2) ℂ} {z u : ℂ}
    (h0 : ¬(z = 0 ∧ u = 0)) (h : quat z u * g.val = g'.val * quat z u) :
    IsConj g g' := by
  set r : ℝ := Real.sqrt (Complex.normSq z + Complex.normSq u) with hr
  have h1 : (z * star z + u * star u) = ((Complex.normSq z + Complex.normSq u : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
    push_cast
    rfl
  have h2 : (r : ℂ) * r = z * star z + u * star u := by
    rw [h1, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg u))]
  have h5 : Complex.normSq z + Complex.normSq u ≠ 0 := fun h3 ↦ h0
    ⟨Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg z, Complex.normSq_nonneg u]),
      Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg z, Complex.normSq_nonneg u])⟩
  have h6 : z * star z + u * star u ≠ 0 := by
    rw [h1]
    exact Complex.ofReal_ne_zero.mpr h5
  have hr0 : (r : ℂ) ≠ 0 := fun h3 ↦ h6 (by rw [← h2, h3, mul_zero])
  have h3 : quat (z / r) (u / r) = (r : ℂ)⁻¹ • quat z u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quat, div_eq_inv_mul]
  have h4 : z / r * star (z / r) + u / r * star (u / r) = 1 := by
    rw [star_div₀, star_div₀, show star (r : ℂ) = r from Complex.conj_ofReal r,
      div_mul_div_comm, div_mul_div_comm, ← add_div, h2]
    exact div_self h6
  refine isConj_iff.mpr ⟨⟨_, quat_mem h4⟩, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext ?_
  change quat (z / r) (u / r) * g.val = g'.val * quat (z / r) (u / r)
  rw [h3, Matrix.smul_mul, Matrix.mul_smul, h]

/-- `R(c, s)` and `R(c, -s)` are conjugate. -/
private theorem isConj_rot_neg (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    IsConj (rot c s h) (rot c (-s) (by rwa [neg_sq])) := by
  refine isConj_of_quat (z := Complex.I) (u := 0) (by simp) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, quat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **Every element of `SU(2)` is conjugate to a rotation matrix** `R(c, s)`, with twice `c` as its
trace. -/
private theorem exists_isConj_rot (g : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1), (D₂ g).trace = 2 * c ∧ IsConj g (rot c s h) := by
  obtain ⟨z, u, hg, h1⟩ := exists_eq_quat g
  have h2 : z.re ^ 2 + (z.im ^ 2 + u.re ^ 2 + u.im ^ 2) = 1 := by
    have := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at this
    linarith
  set s := Real.sqrt (z.im ^ 2 + u.re ^ 2 + u.im ^ 2) with hs
  have hs2 : s ^ 2 = z.im ^ 2 + u.re ^ 2 + u.im ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : z.re ^ 2 + s ^ 2 = 1 := by rw [hs2, h2]
  refine ⟨z.re, s, hcs, ?_, ?_⟩
  · rw [specialUnitaryHom_apply, hg, quat, Matrix.trace_fin_two_of]
    apply Complex.ext <;> simp [two_mul]
  -- the conjugating matrix `s² - R' G'` for the traceless parts
  by_cases h0 : z.im = 0 ∧ u = s
  · have h3 : g = rot z.re (-s) (by rwa [neg_sq]) := by
      refine Subtype.ext ?_
      rw [hg]
      change quat z u = quat _ _
      rw [Complex.ofReal_neg, neg_neg, ← h0.2]
      congr 1
      exact Complex.ext rfl h0.1
    rw [h3]
    have h4 := isConj_rot_neg z.re (-s) (by rwa [neg_sq])
    simpa only [neg_neg] using h4
  · set d : ℂ := z.im * Complex.I with hd
    have hz : z = z.re + d := (Complex.re_add_im z).symm
    have hds : star d = -d := by simp [hd]
    have hE : (s : ℂ) ^ 2 = u * star u - d ^ 2 := by
      rw [← Complex.ofReal_pow, hs2, hd, mul_pow, Complex.I_sq, Complex.star_def, Complex.mul_conj,
        Complex.normSq_apply]
      push_cast
      ring
    refine isConj_of_quat (z := s ^ 2 - s * star u) (u := -(s * d)) (fun ⟨h5, h6⟩ ↦ h0 ?_) ?_
    · by_cases h7 : s = 0
      · have h8 : z.im ^ 2 + u.re ^ 2 + u.im ^ 2 = 0 := by rw [← hs2, h7]; ring
        have h9 : z.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg u.re, sq_nonneg u.im]
        have h10 : u.re = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg u.re, sq_nonneg u.im]
        have h11 : u.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg u.re, sq_nonneg u.im]
        exact ⟨h9, by rw [h7]; exact Complex.ext h10 h11⟩
      · have h8 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h7
        have h9 : star u = s := by
          have : (s : ℂ) * (s - star u) = 0 := by linear_combination h5
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h8)).symm
        have h10 : d = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h6)).resolve_left h8
        refine ⟨by simpa [hd] using h10, ?_⟩
        rw [← star_star u, h9]
        exact Complex.conj_ofReal s
    · have h3 : star (s ^ 2 - s * star u : ℂ) = s ^ 2 - s * u := by simp
      have h4 : star (-(s * d)) = s * d := by
        rw [star_neg, star_mul', hds, show star (s : ℂ) = s from Complex.conj_ofReal s]
        ring
      have h5 : star z = z.re - d := by
        rw [hz, star_add, hds, show star (z.re : ℂ) = z.re from Complex.conj_ofReal _]
        simp [hd]
        ring
      have h6 : star (z.re : ℂ) = z.re := Complex.conj_ofReal _
      have h7 : star (-(s : ℂ)) = -s := by rw [star_neg]; exact congrArg _ (Complex.conj_ofReal s)
      rw [hg]
      change quat _ _ * quat z u = quat _ _ * quat _ _
      rw [quat, quat, quat, h3, h4, h5, h6, h7]
      generalize z.re = c at *
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
          Fin.mk_one, Fin.isValue]
      · linear_combination (s ^ 2 - s * star u) * hz
      · linear_combination (s : ℂ) * hE
      · linear_combination -(s : ℂ) * hE - (s : ℂ) * d * hz
      · ring

/-! ### Completeness -/

/-- The values of a representative function on the matrices `R(c, s)`. -/
private theorem exists_apply_rot (f : Space D₂) :
    ∃ P Q : ℂ[X], ∀ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1),
      f.val (rot c s h) = P.eval (c : ℂ) + s * Q.eval (c : ℂ) := by
  have key : ∀ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1), D₂ (rot c s h) = !![(c : ℂ), -s; s, c] ∧
      D₂ (rot c s h)⁻¹ = !![(c : ℂ), s; -s, c] := fun c s h ↦ by
    have h1 : D₂ (rot c s h) = !![(c : ℂ), -s; s, c] := by
      change quat _ _ = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [quat]
    refine ⟨h1, ?_⟩
    change star (rot c s h).val = _
    change (rot c s h).val = _ at h1
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  induction f using induction with
  | coeff a b =>
    refine ⟨if a = b then X else 0, if a = b then 0 else if a = 0 then -1 else 1, fun c s h ↦ ?_⟩
    rw [coeff_apply, (key c s h).1]
    fin_cases a <;> fin_cases b <;> simp
  | coeffInv a b =>
    refine ⟨if a = b then X else 0, if a = b then 0 else if a = 0 then 1 else -1, fun c s h ↦ ?_⟩
    rw [coeffInv_apply, (key c s h).2]
    fin_cases a <;> fin_cases b <;> simp
  | algebraMap r => exact ⟨C r, 0, fun c s h ↦ by simp⟩
  | add f f' hf hf' =>
    obtain ⟨P, Q, h1⟩ := hf
    obtain ⟨P', Q', h2⟩ := hf'
    refine ⟨P + P', Q + Q', fun c s h ↦ ?_⟩
    rw [add_apply, h1, h2, eval_add, eval_add]
    ring
  | mul f f' hf hf' =>
    obtain ⟨P, Q, h1⟩ := hf
    obtain ⟨P', Q', h2⟩ := hf'
    refine ⟨P * P' + (1 - X ^ 2) * (Q * Q'), P * Q' + Q * P', fun c s h ↦ ?_⟩
    rw [mul_apply, h1, h2]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    have h3 : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
    linear_combination (Q.eval (c : ℂ) * Q'.eval (c : ℂ)) * h3

/-- The polynomials in the trace are the combinations of the characters. -/
theorem aeval_traceFun_mem_span_spinCharacter (P : ℂ[X]) :
    aeval traceFun P ∈ Submodule.span ℂ (Set.range spinCharacter) := by
  set N := Submodule.span ℂ (Set.range spinCharacter) with hN
  have h0 : spinCharacter 0 = 1 := by
    change aeval traceFun (Chebyshev.S ℂ 0) = 1
    rw [Chebyshev.S_zero, map_one]
  have h1 : ∀ f ∈ N, traceFun * f ∈ N := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨J, rfl⟩ := hf
      have h2 : traceFun * spinCharacter J =
          spinCharacter (J + 1) + aeval traceFun (Chebyshev.S ℂ (J - 1)) := by
        change traceFun * aeval traceFun (Chebyshev.S ℂ J) =
          aeval traceFun (Chebyshev.S ℂ (J + 1 : ℕ)) + _
        rw [Nat.cast_add_one, Chebyshev.S_add_one, map_sub, map_mul, aeval_X, sub_add_cancel]
      rw [h2]
      refine N.add_mem (Submodule.subset_span ⟨_, rfl⟩) ?_
      cases J with
      | zero =>
        rw [Nat.cast_zero, zero_sub, Chebyshev.S_neg_one, map_zero]
        exact N.zero_mem
      | succ J =>
        rw [Nat.cast_add_one, add_sub_cancel_right]
        exact Submodule.subset_span ⟨J, rfl⟩
    | zero => rw [mul_zero]; exact N.zero_mem
    | add f f' _ _ hf hf' => rw [mul_add]; exact N.add_mem hf hf'
    | smul r f _ hf => rw [mul_smul_comm]; exact N.smul_mem r hf
  induction P using Polynomial.induction_on with
  | C r =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, ← h0]
    exact N.smul_mem r (Submodule.subset_span ⟨0, rfl⟩)
  | add P Q hP hQ => rw [map_add]; exact N.add_mem hP hQ
  | monomial k r h =>
    have h2 := h1 _ h
    rw [show traceFun * aeval traceFun (C r * X ^ k) = aeval traceFun (C r * X ^ (k + 1)) by
      simp only [map_mul, aeval_X, map_pow]; ring] at h2
    exact h2

/-- **Completeness of the characters**: a representative function of `SU(2)` that is constant on the
conjugacy classes is a finite combination of the characters. -/
theorem mem_span_spinCharacter {f : Space D₂} (hf : ∀ g g', IsConj g g' → f.val g = f.val g') :
    f ∈ Submodule.span ℂ (Set.range spinCharacter) := by
  obtain ⟨P, Q, h⟩ := exists_apply_rot f
  have h1 : f = aeval traceFun (P.comp (C (1 / 2) * X)) := by
    refine ext fun g ↦ ?_
    obtain ⟨c, s, hcs, htr, hg⟩ := exists_isConj_rot g
    have h2 := hf _ _ (isConj_rot_neg c s hcs)
    rw [h, h, Complex.ofReal_neg] at h2
    have h3 : (1 / 2 : ℂ) * (2 * c) = c := by ring
    rw [hf _ _ hg, h, val_aeval_traceFun, htr, eval_comp, eval_mul, eval_C, eval_X, h3]
    linear_combination (1 / 2 : ℂ) * h2
  rw [h1]
  exact aeval_traceFun_mem_span_spinCharacter _

end RepFunctions

end LGT

end
