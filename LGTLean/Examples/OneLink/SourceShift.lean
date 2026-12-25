/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.HaarMoment
import QICLean.Spectral.Jordan.UnitarySchurTriangularization

/-!
# The moments with sources `C` and `C⁻¹`

For an invertible matrix `C`, not necessarily unitary, and a compact group with the full
commutant,

`∫ Tr(C U)^{r + q N} Tr(U† C⁻¹)^r dU = ∫ Tr(U)^{r + q N} conj Tr(U)^r dU` if `(det C)^q = 1`
(`LGT.OneLink.integral_source_pow`).

The operator `C^{⊗k}` commutes with the average `∫ U^{⊗k} X U^{⊗k†}` and with the projections on the
multiplicity spaces, so it drops out of the orthogonality relation of two characters of equal
degree (`TensorPower.integral_unitaryChar_source`). Characters of different degrees are compared by
`χ_{λ + q^N}(M) = (det M)^q χ_λ(M)`, here for every matrix `M` (`TensorPower.unitaryChar_shift'`):
by Schur's triangular form and continuity it follows from the diagonal case.
-/

open Finset Matrix PermutationRepresentation MeasureTheory

open scoped Nat Topology

namespace TensorPower

variable {N k k' : ℕ}

theorem unitaryChar_mul_mul (l : IrrepLabel (Equiv.Perm (Fin k))) {V W : Matrix (Fin N) (Fin N) ℂ}
    (hV : W * V = 1) (M : Matrix (Fin N) (Fin N) ℂ) :
    unitaryChar l (V * M * W) = unitaryChar l M := by
  have hcomm : Commute (unitOp N l) (tensorPow V) :=
    commute_unitOp (commute_permOp_copyPerm_tensorPow V) l
  have e : unitOp N l * tensorPow (V * M * W) =
      tensorPow V * (unitOp N l * tensorPow M) * tensorPow W := by
    rw [tensorPow_mul, tensorPow_mul]
    simp only [← Matrix.mul_assoc, hcomm.eq]
  rw [unitaryChar, e, trace_mul_comm, ← Matrix.mul_assoc, ← tensorPow_mul, hV, tensorPow_one,
    Matrix.one_mul, unitaryChar]

theorem continuous_unitaryChar (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Continuous fun M : Matrix (Fin N) (Fin N) ℂ ↦ unitaryChar l M := by
  unfold unitaryChar
  refine Continuous.matrix_trace (Continuous.matrix_mul continuous_const ?_)
  refine continuous_matrix fun x z ↦ ?_
  simp only [tensorPow_apply]
  exact continuous_finsetProd _ fun j _ ↦ continuous_id.matrix_elem _ _

/-- The character of a triangular matrix is that of its diagonal. -/
theorem unitaryChar_of_upperTriangular (l : IrrepLabel (Equiv.Perm (Fin k)))
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : ∀ i j, j < i → R i j = 0) :
    unitaryChar l R = glChar N l fun i ↦ R i i := by
  -- `R` is conjugate to `R_ε` with entries `ε^{j - i} R i j`
  let Re : ℂ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦ of fun i j ↦ ε ^ ((j : ℕ) - i) * R i j
  have hcont : Continuous Re := continuous_matrix fun i j ↦ by
    simp only [Re, of_apply]; fun_prop
  have h1 (ε : ℂ) (hε : ε ≠ 0) : unitaryChar l (Re ε) = unitaryChar l R := by
    have e : Re ε = diagonal (fun i : Fin N ↦ (ε ^ (i : ℕ))⁻¹) * R *
        diagonal fun i : Fin N ↦ ε ^ (i : ℕ) := by
      ext i j
      rw [mul_diagonal, diagonal_mul]
      simp only [Re, of_apply]
      rcases lt_or_ge j i with hij | hij
      · rw [hR i j hij]; ring
      · have : ε ^ (j : ℕ) = ε ^ ((j : ℕ) - i) * ε ^ (i : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel hij]
        have h0 : ε ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hε
        rw [this]; field_simp
    rw [e]
    refine unitaryChar_mul_mul l ?_ R
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (pow_ne_zero _ hε)
  have h2 : Re 0 = diagonal fun i ↦ R i i := by
    ext i j
    simp only [Re, of_apply]
    rcases lt_trichotomy i j with hij | hij | hij
    · have : (j : ℕ) - i ≠ 0 := by have := Fin.lt_def.mp hij; omega
      rw [zero_pow this, zero_mul, diagonal_apply_ne _ hij.ne]
    · subst hij; simp
    · rw [hR i j hij, mul_zero, diagonal_apply_ne _ hij.ne']
  have c1 := (((continuous_unitaryChar l).comp hcont).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have c2 : Filter.Tendsto (fun ε ↦ unitaryChar l (Re ε)) (𝓝[≠] 0) (𝓝 (unitaryChar l R)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 ε hε).symm)
  have h3 := tendsto_nhds_unique c2 c1
  rw [h3, Function.comp_apply, h2]
  rfl

/-- `χ_{λ + q^N}(M) = (det M)^q χ_λ(M)` for every matrix `M`. -/
theorem unitaryChar_shift' {l : IrrepLabel (Equiv.Perm (Fin k))}
    {l' : IrrepLabel (Equiv.Perm (Fin k'))} (hl : HasRows N l) (hl' : HasRows N l') {q : ℕ}
    (h : part N l' = fun i ↦ part N l i + q) (M : Matrix (Fin N) (Fin N) ℂ) :
    unitaryChar l' M = M.det ^ q * unitaryChar l M := by
  obtain ⟨V, R, hR, e, -⟩ := exists_unitary_schur_triangularization M
  have hV : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * V = 1 := mem_unitaryGroup_iff'.mp V.2
  have hV' : (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp V.2
  have hR' : ∀ i j, j < i → R i j = 0 := fun i j hij ↦ hR hij
  have hdet : M.det = ∏ i, R i i := by
    rw [e, det_mul, det_mul, mul_right_comm, ← det_mul, hV', det_one, one_mul,
      det_of_isUpperTriangular hR]
  rw [hdet, e, unitaryChar_mul_mul l' hV, unitaryChar_mul_mul l hV,
    unitaryChar_of_upperTriangular l' hR', unitaryChar_of_upperTriangular l hR',
    glChar_shift hl hl' h]

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {D : G →* Matrix (Fin N) (Fin N) ℂ} (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup (Fin N) ℂ) (hC : HasFullCommutant D)

include hD in
omit [ContinuousMul G] [μ.IsMulLeftInvariant] in
private theorem integral_char_mul_char (l l' : IrrepLabel (Equiv.Perm (Fin k)))
    (C C' : Matrix (Fin N) (Fin N) ℂ) :
    ∫ g, unitaryChar l (C * D g) * unitaryChar l' ((D g)ᴴ * C') ∂μ =
      ∑ a : Fin k → Fin N, ∑ b : Fin k → Fin N, (unitOp N l * tensorPow C *
        average μ D (single a b (1 : ℂ)) * (tensorPow C' * unitOp N l') : Matrix _ _ ℂ) a b := by
  have h1 (g : G) : unitaryChar l (C * D g) * unitaryChar l' ((D g)ᴴ * C') =
      ∑ a : Fin k → Fin N, ∑ b : Fin k → Fin N,
        (unitOp N l * tensorPow C * (tensorPow (k := k) (D g) * single a b (1 : ℂ) *
          (tensorPow (k := k) (D g))ᴴ) * (tensorPow C' * unitOp N l') : Matrix _ _ ℂ) a b := by
    rw [unitaryChar, unitaryChar, tensorPow_mul, tensorPow_mul, ← conjTranspose_tensorPow,
      trace_mul_comm (unitOp N l'), ← Matrix.mul_assoc, Matrix.mul_assoc _ (tensorPow C'),
      trace_mul_trace_eq]
  have hcont (a b : Fin k → Fin N) : Continuous fun g ↦
      (unitOp N l * tensorPow C * (tensorPow (k := k) (D g) * single a b (1 : ℂ) *
          (tensorPow (k := k) (D g))ᴴ) * (tensorPow C' * unitOp N l') : Matrix _ _ ℂ) a b :=
    ((continuous_const.matrix_mul (continuous_average_integrand hD _)).matrix_mul
      continuous_const).matrix_elem a b
  simp only [h1]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_of_continuous' μ (hcont a b)]
  simp only [integral_finsetSum _ fun b _ ↦ integrable_of_continuous' μ (hcont _ b),
    ← mul_average_mul_apply μ hD]

include hD hU hC in
/-- Sources `C` and `C⁻¹` drop out of the integral of two characters of equal degree. -/
theorem integral_unitaryChar_source (l l' : IrrepLabel (Equiv.Perm (Fin k)))
    {C C' : Matrix (Fin N) (Fin N) ℂ} (hCC : C * C' = 1) :
    ∫ g, unitaryChar l (C * D g) * unitaryChar l' ((D g)ᴴ * C') ∂μ =
      ∫ g, unitaryChar l (D g) * star (unitaryChar l' (D g)) ∂μ := by
  have h0 := integral_char_mul_char μ hD l l' 1 1
  simp only [Matrix.one_mul, Matrix.mul_one, tensorPow_one] at h0
  simp only [star_unitaryChar]
  rw [h0, integral_char_mul_char μ hD l l' C C']
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have hT : tensorPow (k := k) C ∈ commutant (copyPerm (Fin N) k) :=
    commute_permOp_copyPerm_tensorPow C
  rw [Matrix.mul_assoc _ (tensorPow C), ← (commute_average_commutant μ hD hU hC _ _ hT).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tensorPow C) (tensorPow C'), ← tensorPow_mul, hCC, tensorPow_one,
    Matrix.one_mul]

end Average

end TensorPower

namespace LGT.OneLink

open TensorPower

variable {N : ℕ}

section Moments

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {D : G →* Matrix (Fin N) (Fin N) ℂ}

/-- The moments with sources `C` and `C⁻¹` are those without if `(det C)^q = 1`. -/
theorem integral_source_pow (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup (Fin N) ℂ)
    (hC : HasFullCommutant D) {C C' : Matrix (Fin N) (Fin N) ℂ} (hCC : C * C' = 1) (r q : ℕ)
    (hdet : ∀ g, (D g).det ^ q = 1) (hdC : C.det ^ q = 1) :
    ∫ g, (C * D g).trace ^ (r + q * N) * ((D g)ᴴ * C').trace ^ r ∂μ = (coeffQ N r q : ℂ) := by
  classical
  rw [← integral_trace_pow_of μ hD hU hC r q hdet]
  have hdC' : C'.det ^ q = 1 := by
    have h1 := congrArg (fun M ↦ M.det ^ q) hCC
    simpa only [det_mul, mul_pow, hdC, one_mul, det_one, one_pow] using h1
  have hc1 {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))) :
      Continuous fun g : G ↦ unitaryChar l (C * D g) :=
    (continuous_unitaryChar l).comp (continuous_const.matrix_mul hD)
  have hc2 {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))) :
      Continuous fun g : G ↦ unitaryChar l ((D g)ᴴ * C') :=
    (continuous_unitaryChar l).comp (hD.matrix_conjTranspose.matrix_mul continuous_const)
  have hc3 {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))) :
      Continuous fun g : G ↦ unitaryChar l (D g) := (continuous_unitaryChar l).comp hD
  -- the characters, degree by degree
  have key (κ : IrrepLabel (Equiv.Perm (Fin (r + q * N)))) (l : IrrepLabel (Equiv.Perm (Fin r))) :
      ∫ g, unitaryChar κ (C * D g) * unitaryChar l ((D g)ᴴ * C') ∂μ =
        ∫ g, unitaryChar κ (D g) * star (unitaryChar l (D g)) ∂μ := by
    by_cases hl : HasRows N l
    · obtain ⟨l', h1, h2⟩ := exists_shift q l hl
      have e1 (g : G) : unitaryChar l ((D g)ᴴ * C') = unitaryChar l' ((D g)ᴴ * C') := by
        rw [unitaryChar_shift' hl h1 h2, det_mul, mul_pow, hdC', det_conjTranspose, ← star_pow,
          hdet, star_one, one_mul, one_mul]
      have e2 (g : G) : unitaryChar l (D g) = unitaryChar l' (D g) := by
        rw [unitaryChar_shift' hl h1 h2, hdet, one_mul]
      simp only [e1, e2]
      exact integral_unitaryChar_source μ hD hU hC κ l' hCC
    · simp [unitaryChar_of_not_hasRows hl]
  have h1 (g : G) : (C * D g).trace ^ (r + q * N) * ((D g)ᴴ * C').trace ^ r =
      ∑ κ : IrrepLabel (Equiv.Perm (Fin (r + q * N))), ∑ l : IrrepLabel (Equiv.Perm (Fin r)),
        ((κ.dim : ℂ) * l.dim) * (unitaryChar κ (C * D g) * unitaryChar l ((D g)ᴴ * C')) := by
    rw [trace_pow_eq_sum, trace_pow_eq_sum r, sum_mul_sum]
    exact sum_congr rfl fun κ _ ↦ sum_congr rfl fun l _ ↦ by ring
  have h2 (g : G) : (D g).trace ^ (r + q * N) * star ((D g).trace ^ r) =
      ∑ κ : IrrepLabel (Equiv.Perm (Fin (r + q * N))), ∑ l : IrrepLabel (Equiv.Perm (Fin r)),
        ((κ.dim : ℂ) * l.dim) * (unitaryChar κ (D g) * star (unitaryChar l (D g))) := by
    rw [trace_pow_eq_sum, trace_pow_eq_sum r, star_sum, sum_mul_sum]
    refine sum_congr rfl fun κ _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [star_mul', star_natCast]
    ring
  have i1 (κ : IrrepLabel (Equiv.Perm (Fin (r + q * N)))) (l : IrrepLabel (Equiv.Perm (Fin r))) :
      Integrable (fun g : G ↦ ((κ.dim : ℂ) * l.dim) *
        (unitaryChar κ (C * D g) * unitaryChar l ((D g)ᴴ * C'))) μ :=
    integrable_of_continuous' μ (continuous_const.mul ((hc1 κ).mul (hc2 l)))
  have i2 (κ : IrrepLabel (Equiv.Perm (Fin (r + q * N)))) (l : IrrepLabel (Equiv.Perm (Fin r))) :
      Integrable (fun g : G ↦ ((κ.dim : ℂ) * l.dim) *
        (unitaryChar κ (D g) * star (unitaryChar l (D g)))) μ :=
    integrable_of_continuous' μ (continuous_const.mul ((hc3 κ).mul (hc3 l).star))
  simp only [h1, h2]
  rw [integral_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun l _ ↦ i1 κ l,
    integral_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun l _ ↦ i2 κ l]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ i1 κ l, integral_finsetSum _ fun l _ ↦ i2 κ l]
  exact sum_congr rfl fun l _ ↦ by rw [integral_const_mul, integral_const_mul, key κ l]

end Moments

end LGT.OneLink
