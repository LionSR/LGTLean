/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ReducedStaggered.Operator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# Reduced staggered fermions with gauge group `SU(2) × SU(2)`: the Pfaffian changes sign

N. Butt, S. Catterall and G. C. Toga, arXiv:2111.01001v1, `su2.tex`, lines 262–272, about the
fermions of `LGT.ReducedStaggered.fermionMatrix` with both groups gauged: the eigenvalues come in
quartets `(λ, λ̄, -λ, -λ̄)`, and "This ensures that the Pfaffian that results after fermion
integration is generically real positive definite. We have verified that this is indeed the case
by computing the latter for ensembles of small lattice size", with the footnote "pure imaginary
eigenvalues come only in pairs which allows for a sign change if such an eigenvalue crosses the
origin. While this is logically possible we have not seen any sign of this in our simulations."

In the real basis `χ_A` the matrix is real and antisymmetric, so all its eigenvalues are imaginary:
quartets that are neither real nor imaginary do not occur, and the case of the footnote, whose
mechanism the source names correctly, is the general one and not an exception.

This file gives an explicit field on the `2⁴` lattice, antiperiodic in the last direction, with
`φ = 0`:

* `LGT.ReducedStaggered.pfaffian_flipped_eq_neg`: for link fields `U`, `V` in `SU(2)` that differ
  from `1` on five links, the Pfaffian is minus that of the trivial field `U = V = 1`, which is
  not zero;
* `LGT.ReducedStaggered.exists_pfaffian_eq_zero`: on a path in `SU(2) × SU(2)` between the two
  fields the Pfaffian vanishes somewhere.

So the claim quoted above fails when both groups are gauged. This does not show that the
condensate reported in the source is wrong; it shows that the modulus of the Pfaffian, which the
algorithm of the source uses, differs from the Pfaffian by a sign that is not constant.

## The field

On the five links the action `χ ↦ U χ V†` is diagonal in the basis `σ_A`, with entries
`±1`. The fermion matrix is then the direct sum of four staggered matrices with link variables
`±1`, one for each `A`. Between the even and the odd sites they are integer matrices of size
eight, with determinants `256, 256, 256, -256`; for the trivial field all four are `256`.
-/

open Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace ReducedStaggered

namespace SignChange

/-! ### The field -/

/-- The boundary condition: antiperiodic in the last direction. -/
def antiperiodic : Fin 4 → ℤ := ![1, 1, 1, -1]

/-- The links on which the group element is a rotation about the third axis. -/
def flipThree (x : TorusSite 4 2) (μ : Fin 4) : Prop :=
  (x = ![0, 0, 0, 0] ∧ μ = 2) ∨ (x = ![1, 0, 0, 1] ∧ μ = 0) ∨ (x = ![1, 1, 1, 0] ∧ μ = 2)

/-- The links on which the group element is a rotation about the second axis. -/
def flipTwo (x : TorusSite 4 2) (μ : Fin 4) : Prop :=
  (x = ![0, 0, 0, 0] ∧ μ = 0) ∨ (x = ![0, 0, 1, 1] ∧ μ = 2)

instance (x : TorusSite 4 2) (μ : Fin 4) : Decidable (flipThree x μ) := by
  unfold flipThree
  infer_instance

instance (x : TorusSite 4 2) (μ : Fin 4) : Decidable (flipTwo x μ) := by
  unfold flipTwo
  infer_instance

/-- The element `cos θ + sin θ σ_A` of `SU(2)`. -/
def rotation (A : Fin 4) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • quatBasis A

/-- The link field of the first group: `1` at `θ = 0`, and `i σ₃`, `i σ₂` on the five links at
`θ = π/2`. -/
def linkU (θ : ℝ) (x : TorusSite 4 2) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if flipThree x μ then rotation 3 θ else if flipTwo x μ then rotation 2 θ else 1

/-- The link field of the second group: `-i σ₃`, `i σ₂` on the five links at `θ = π/2`. -/
def linkV (θ : ℝ) (x : TorusSite 4 2) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if flipThree x μ then rotation 3 (-θ) else if flipTwo x μ then rotation 2 θ else 1

theorem rotation_mem {A : Fin 4} (hA : A = 3 ∨ A = 2) (θ : ℝ) :
    rotation A θ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  simp only [rotation]
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  constructor
  · ext a b
    rcases hA with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
      simp [quatBasis, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | ring1
        | linear_combination h
        | linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq
  · rcases hA with rfl | rfl <;> simp [quatBasis, det_fin_two] <;>
      first
        | linear_combination h
        | linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq

theorem linkU_mem (θ : ℝ) (x : TorusSite 4 2) (μ : Fin 4) :
    linkU θ x μ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [linkU]
  split_ifs
  · exact rotation_mem (.inl rfl) θ
  · exact rotation_mem (.inr rfl) θ
  · exact one_mem _

theorem linkV_mem (θ : ℝ) (x : TorusSite 4 2) (μ : Fin 4) :
    linkV θ x μ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [linkV]
  split_ifs
  · exact rotation_mem (.inl rfl) (-θ)
  · exact rotation_mem (.inr rfl) θ
  · exact one_mem _

/-- The fermion matrix on the path. -/
def pathMatrix (θ : ℝ) : Matrix (TorusSite 4 2 × Fin 4) (TorusSite 4 2 × Fin 4) ℂ :=
  fermionMatrix antiperiodic (linkU θ) (linkV θ) 0

/-! ### The entries at the ends of the path -/

/-- The sign of the link in the component `A`: for the trivial field, and for the flipped field. -/
def linkSign (flipped : Bool) (A : Fin 4) (x : TorusSite 4 2) (μ : Fin 4) : ℤ :=
  if flipped then
    if flipThree x μ then ![-1, 1, 1, -1] A else if flipTwo x μ then ![1, -1, 1, -1] A else 1
  else 1

/-- The angle at the ends of the path. -/
def endAngle (flipped : Bool) : ℝ :=
  if flipped then Real.pi / 2 else 0

private theorem trace_one (A B : Fin 4) :
    ((quatBasis A)ᴴ * 1 * quatBasis B * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace =
      if A = B then (2 : ℂ) else 0 := by
  fin_cases A <;> fin_cases B <;>
    simp [quatBasis, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private theorem trace_three (A B : Fin 4) :
    ((quatBasis A)ᴴ * quatBasis 3 * quatBasis B * (-quatBasis 3)ᴴ).trace =
      if A = B then 2 * ((![-1, 1, 1, -1] A : ℤ) : ℂ) else 0 := by
  fin_cases A <;> fin_cases B <;>
    simp [quatBasis, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, vecMul,
      dotProduct] <;> norm_num

private theorem trace_two (A B : Fin 4) :
    ((quatBasis A)ᴴ * quatBasis 2 * quatBasis B * (quatBasis 2)ᴴ).trace =
      if A = B then 2 * ((![1, -1, 1, -1] A : ℤ) : ℂ) else 0 := by
  fin_cases A <;> fin_cases B <;>
    simp [quatBasis, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, vecMul,
      dotProduct] <;> norm_num

theorem trace_link (flipped : Bool) (A B : Fin 4) (x : TorusSite 4 2) (μ : Fin 4) :
    ((quatBasis A)ᴴ * linkU (endAngle flipped) x μ * quatBasis B *
      (linkV (endAngle flipped) x μ)ᴴ).trace =
        if A = B then 2 * (linkSign flipped A x μ : ℂ) else 0 := by
  have r0 : ∀ C, rotation C 0 = 1 := fun C ↦ by simp [rotation]
  have r1 : ∀ C, rotation C (Real.pi / 2) = quatBasis C := fun C ↦ by simp [rotation]
  have r2 : ∀ C, rotation C (-(Real.pi / 2)) = -quatBasis C := fun C ↦ by simp [rotation]
  cases flipped
  · simp only [linkU, linkV, endAngle, linkSign, Bool.false_eq_true, ite_false, neg_zero, r0,
      ite_self]
    simpa only [Int.cast_one, mul_one] using trace_one A B
  · by_cases h : flipThree x μ
    · simp only [linkU, linkV, endAngle, linkSign, ite_true, r1, r2, h]
      exact trace_three A B
    · by_cases h' : flipTwo x μ
      · simp only [linkU, linkV, endAngle, linkSign, ite_true, ite_false, r1, h, h']
        exact trace_two A B
      · simp only [linkU, linkV, endAngle, linkSign, ite_true, ite_false, h, h']
        simpa only [Int.cast_one, mul_one] using trace_one A B

/-- The staggered matrix of the component `A`. -/
def componentMatrix (flipped : Bool) (A : Fin 4) (x y : TorusSite 4 2) : ℤ :=
  ∑ μ, phase μ x * ((if y = shift x μ then
      boundarySign antiperiodic x μ * linkSign flipped A x μ else 0) -
    if x = shift y μ then boundarySign antiperiodic y μ * linkSign flipped A y μ else 0)

theorem pathMatrix_end (flipped : Bool) (p q : TorusSite 4 2 × Fin 4) :
    pathMatrix (endAngle flipped) p q =
      if p.2 = q.2 then (componentMatrix flipped p.2 p.1 q.1 : ℂ) else 0 := by
  have hU := fun x μ ↦ isQuaternion_of_mem (linkU_mem (endAngle flipped) x μ)
  have hV := fun x μ ↦ isQuaternion_of_mem (linkV_mem (endAngle flipped) x μ)
  simp only [pathMatrix, fermionMatrix, of_apply, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul,
    trace_zero, ite_self, add_zero]
  by_cases h : p.2 = q.2
  · rw [ite_eq_left h, componentMatrix]
    push_cast
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [trace_quat_swap (hU q.1 μ) (hV q.1 μ), trace_link, trace_link, ite_eq_left h,
      ite_eq_left h.symm, h]
    split_ifs <;> ring
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [trace_quat_swap (hU q.1 μ) (hV q.1 μ), trace_link, trace_link, ite_eq_right h,
      ite_eq_right (Ne.symm h)]
    simp

/-! ### Even and odd sites -/

/-- The even sites. -/
def evenSite : Fin 8 → TorusSite 4 2 :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0],
    ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 1, 1]]

/-- The odd sites. -/
def oddSite : Fin 8 → TorusSite 4 2 :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 1, 1],
    ![1, 0, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]

/-- The decomposition of the lattice into even and odd sites. -/
def siteEquiv : Fin 8 ⊕ Fin 8 ≃ TorusSite 4 2 :=
  Equiv.ofBijective (Sum.elim evenSite oddSite) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by decide +kernel, by simp [ZMod.card]⟩)

/-- The same with the four components. -/
def indexEquiv : TorusSite 4 2 × Fin 4 ≃ Fin 8 × Fin 4 ⊕ Fin 8 × Fin 4 :=
  (siteEquiv.symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

/-- The block of the matrix between even and odd sites. -/
def evenOddBlock (θ : ℝ) : Matrix (Fin 8 × Fin 4) (Fin 8 × Fin 4) ℂ :=
  of fun p q ↦ pathMatrix θ (evenSite p.1, p.2) (oddSite q.1, q.2)

theorem even_ne_shift : ∀ (i j : Fin 8) (μ : Fin 4), evenSite i ≠ shift (evenSite j) μ := by
  decide +kernel

theorem odd_ne_shift : ∀ (i j : Fin 8) (μ : Fin 4), oddSite i ≠ shift (oddSite j) μ := by
  decide +kernel

theorem pathMatrix_eq (θ : ℝ) : pathMatrix θ =
    (fromBlocks 0 (evenOddBlock θ) (-(evenOddBlock θ)ᵀ) 0).submatrix indexEquiv indexEquiv := by
  have hA := fermionMatrix_transpose antiperiodic
    (fun x μ ↦ isQuaternion_of_mem (linkU_mem θ x μ))
    (fun x μ ↦ isQuaternion_of_mem (linkV_mem θ x μ))
  have h1 : (pathMatrix θ).submatrix indexEquiv.symm indexEquiv.symm =
      fromBlocks 0 (evenOddBlock θ) (-(evenOddBlock θ)ᵀ) 0 := by
    ext p q
    rcases p with ⟨i, A⟩ | ⟨i, A⟩ <;> rcases q with ⟨j, B⟩ | ⟨j, B⟩
    · change pathMatrix θ (evenSite i, A) (evenSite j, B) = 0
      simp [pathMatrix, fermionMatrix, even_ne_shift]
    · rfl
    · exact (congrFun (congrFun hA (evenSite j, B)) (oddSite i, A))
    · change pathMatrix θ (oddSite i, A) (oddSite j, B) = 0
      simp [pathMatrix, fermionMatrix, odd_ne_shift]
  rw [← h1, submatrix_submatrix]
  simp

/-! ### The determinants -/

/-- The integer blocks. -/
def integerBlock (flipped : Bool) (A : Fin 4) : Matrix (Fin 8) (Fin 8) ℤ :=
  of fun i j ↦ componentMatrix flipped A (evenSite i) (oddSite j)

theorem det_evenOddBlock (flipped : Bool) :
    (evenOddBlock (endAngle flipped)).det = ((∏ A, (integerBlock flipped A).det : ℤ) : ℂ) := by
  have h1 : evenOddBlock (endAngle flipped) =
      blockDiagonal fun A ↦ (integerBlock flipped A).map (Int.castRingHom ℂ) := by
    ext p q
    rw [evenOddBlock, of_apply, pathMatrix_end, blockDiagonal_apply]
    rfl
  rw [h1, det_blockDiagonal, Int.cast_prod]
  refine Finset.prod_congr rfl fun A _ ↦ ?_
  have h2 := RingHom.map_det (Int.castRingHom ℂ) (integerBlock flipped A)
  exact h2.symm

/-- Twice the identity. -/
def twiceOne : Matrix (Fin 8) (Fin 8) ℤ :=
    !![2, 0, 0, 0, 0, 0, 0, 0;
      0, 2, 0, 0, 0, 0, 0, 0;
      0, 0, 2, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 0, 0, 0, 0;
      0, 0, 0, 0, 2, 0, 0, 0;
      0, 0, 0, 0, 0, 2, 0, 0;
      0, 0, 0, 0, 0, 0, 2, 0;
      0, 0, 0, 0, 0, 0, 0, 2]

theorem integerBlock_trivial (A : Fin 4) : integerBlock false A = twiceOne := by
  fin_cases A <;> decide +kernel

theorem integerBlock_zero : integerBlock true 0 =
    !![2, -2, 0, 0, 0, 0, 0, 0;
      0, 2, 0, 0, 0, 0, 0, 0;
      0, 0, 2, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 0, 0, 0, 0;
      -2, 0, 0, 0, 2, 0, 0, 0;
      0, 0, 0, 0, 0, 2, 0, 0;
      0, 0, 0, 0, 0, 0, 2, 2;
      0, 0, 0, 0, 0, 0, 0, 2] := by
  decide +kernel

theorem integerBlock_one : integerBlock true 1 =
    !![2, 0, 0, 0, -2, 0, 0, 0;
      -2, 2, 0, 0, 0, 0, 0, 0;
      0, 0, 2, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 0, 0, 0, 0;
      0, 0, 0, 0, 2, 0, 0, 0;
      0, 0, 0, 0, 0, 2, 0, 0;
      0, 0, 0, 0, 0, 0, 2, 0;
      0, 0, 0, 0, 0, 0, 0, 2] := by
  decide +kernel

theorem integerBlock_two : integerBlock true 2 = twiceOne := by
  decide +kernel

theorem integerBlock_three : integerBlock true 3 =
    !![2, -2, 0, 0, -2, 0, 0, 0;
      -2, 2, 0, 0, 0, 0, 0, 0;
      0, 0, 2, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 0, 0, 0, 0;
      -2, 0, 0, 0, 2, 0, 0, 0;
      0, 0, 0, 0, 0, 2, 0, 0;
      0, 0, 0, 0, 0, 0, 2, 2;
      0, 0, 0, 0, 0, 0, 0, 2] := by
  decide +kernel

theorem det_twiceOne : twiceOne.det = 256 := by
  rw [twiceOne]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_zero : (integerBlock true 0).det = 256 := by
  rw [integerBlock_zero]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_one' : (integerBlock true 1).det = 256 := by
  rw [integerBlock_one]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_three : (integerBlock true 3).det = -256 := by
  rw [integerBlock_three]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem det_trivial (A : Fin 4) : (integerBlock false A).det = 256 := by
  rw [integerBlock_trivial, det_twiceOne]

theorem det_two : (integerBlock true 2).det = 256 := by
  rw [integerBlock_two, det_twiceOne]

theorem det_evenOddBlock_trivial : (evenOddBlock 0).det = (256 : ℂ) ^ 4 := by
  have h := det_evenOddBlock false
  rw [show endAngle false = 0 from rfl] at h
  rw [h, Fin.prod_univ_four, det_trivial, det_trivial, det_trivial, det_trivial]
  norm_num

theorem det_evenOddBlock_flipped : (evenOddBlock (Real.pi / 2)).det = -(256 : ℂ) ^ 4 := by
  have h := det_evenOddBlock true
  rw [show endAngle true = Real.pi / 2 from rfl] at h
  rw [h, Fin.prod_univ_four, det_zero, det_one', det_two, det_three]
  norm_num

/-- The determinant of the block is real on the path. -/
theorem conj_det_evenOddBlock (θ : ℝ) :
    conj (evenOddBlock θ).det = (evenOddBlock θ).det := by
  have h1 : (evenOddBlock θ).map conj = evenOddBlock θ := by
    ext p q
    rw [Matrix.map_apply, evenOddBlock, of_apply, pathMatrix, conj_fermionMatrix antiperiodic
      (fun x μ ↦ isQuaternion_of_mem (linkU_mem θ x μ))
      (fun x μ ↦ isQuaternion_of_mem (linkV_mem θ x μ))]
  have h2 := RingHom.map_det (starRingEnd ℂ) (evenOddBlock θ)
  rw [h2]
  exact congrArg det h1

private theorem continuous_trace_mul {X Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hX : Continuous X)
    (hY : Continuous Y) (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous fun θ ↦ (C * X θ * D * Y θ).trace :=
  (((continuous_const.matrix_mul hX).matrix_mul continuous_const).matrix_mul hY).matrix_trace

private theorem continuous_fermionMatrix (τ : Fin 4 → ℤ)
    {U V : ℝ → TorusSite 4 2 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ x μ, Continuous fun θ ↦ U θ x μ) (hV : ∀ x μ, Continuous fun θ ↦ V θ x μ)
    (p q : TorusSite 4 2 × Fin 4) : Continuous fun θ ↦ fermionMatrix τ (U θ) (V θ) 0 p q := by
  simp only [fermionMatrix, of_apply, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, trace_zero,
    ite_self, add_zero]
  refine continuous_finsetSum _ fun μ _ ↦ continuous_const.mul (Continuous.sub ?_ ?_)
  · by_cases h : q.1 = shift p.1 μ
    · simp only [h, ite_true]
      exact continuous_const.mul (continuous_trace_mul (hU _ μ) (hV _ μ).matrix_conjTranspose _ _)
    · simp only [h, ite_false]
      exact continuous_const
  · by_cases h : p.1 = shift q.1 μ
    · simp only [h, ite_true]
      exact continuous_const.mul (continuous_trace_mul (hU _ μ).matrix_conjTranspose (hV _ μ) _ _)
    · simp only [h, ite_false]
      exact continuous_const

theorem continuous_det_evenOddBlock : Continuous fun θ : ℝ ↦ (evenOddBlock θ).det := by
  have hr : ∀ (A : Fin 4) (s : ℝ), Continuous fun θ : ℝ ↦ rotation A (s * θ) := fun A s ↦ by
    simp only [rotation]
    fun_prop
  have hU : ∀ x μ, Continuous fun θ ↦ linkU θ x μ := fun x μ ↦ by
    simp only [linkU]
    split_ifs
    · simpa using hr 3 1
    · simpa using hr 2 1
    · exact continuous_const
  have hV : ∀ x μ, Continuous fun θ ↦ linkV θ x μ := fun x μ ↦ by
    simp only [linkV]
    split_ifs
    · simpa using hr 3 (-1)
    · simpa using hr 2 1
    · exact continuous_const
  exact Continuous.matrix_det (continuous_matrix fun p q ↦
    continuous_fermionMatrix antiperiodic hU hV _ _)

end SignChange

open SignChange

/-- **The Pfaffian changes sign.** On the `2⁴` lattice, antiperiodic in the last direction, with
`φ = 0`: the Pfaffian of the reduced staggered fermions in the link fields `U = linkU (π/2)`,
`V = linkV (π/2)` of the two groups `SU(2)` is minus the Pfaffian in the trivial field, which is not
zero. This holds for every order `l` of the variables. -/
theorem pfaffian_flipped_eq_neg {l : List (TorusSite 4 2 × Fin 4)} (hn : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    pfaffianList (fermionMatrix antiperiodic (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0) l ≠ 0 ∧
      pfaffianList (fermionMatrix antiperiodic (linkU (Real.pi / 2)) (linkV (Real.pi / 2)) 0) l =
        -pfaffianList (fermionMatrix antiperiodic (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0) l := by
  obtain ⟨c, hc, h⟩ := exists_pfaffianList_bipartite (R := ℂ) indexEquiv hn hall
  have h0 : fermionMatrix antiperiodic (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 = pathMatrix 0 := by
    have e1 : linkU 0 = fun _ _ ↦ 1 := by
      funext x μ
      simp [linkU, rotation]
    have e2 : linkV 0 = fun _ _ ↦ 1 := by
      funext x μ
      simp [linkV, rotation]
    rw [pathMatrix, e1, e2]
  have h1 : pfaffianList (pathMatrix 0) l = c * (256 : ℂ) ^ 4 := by
    rw [pathMatrix_eq, h, det_evenOddBlock_trivial]
  have h2 : pfaffianList (pathMatrix (Real.pi / 2)) l = c * -(256 : ℂ) ^ 4 := by
    rw [pathMatrix_eq, h, det_evenOddBlock_flipped]
  rw [h0]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact mul_ne_zero hc (by norm_num)
  · change pfaffianList (pathMatrix (Real.pi / 2)) l = _
    rw [h1, h2]
    ring

/-- **A zero of the Pfaffian**: on the path `θ ↦ (linkU θ, linkV θ)` of link fields in `SU(2) ×
SU(2)` from the trivial field to the field of `LGT.ReducedStaggered.pfaffian_flipped_eq_neg` the
Pfaffian vanishes somewhere. -/
theorem exists_pfaffian_eq_zero {l : List (TorusSite 4 2 × Fin 4)} (hn : l.Nodup)
    (hall : ∀ i, i ∈ l) : ∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
      pfaffianList (fermionMatrix antiperiodic (linkU θ) (linkV θ) 0) l = 0 := by
  obtain ⟨c, -, h⟩ := exists_pfaffianList_bipartite (R := ℂ) indexEquiv hn hall
  have hc : ContinuousOn (fun θ : ℝ ↦ (evenOddBlock θ).det.re) (Set.Icc 0 (Real.pi / 2)) :=
    (Complex.continuous_re.comp continuous_det_evenOddBlock).continuousOn
  have h0 : (evenOddBlock 0).det.re = 256 ^ 4 := by
    rw [det_evenOddBlock_trivial]
    norm_num
  have h1 : (evenOddBlock (Real.pi / 2)).det.re = -256 ^ 4 := by
    rw [det_evenOddBlock_flipped]
    norm_num
  obtain ⟨θ, hθ, hz⟩ := intermediate_value_Ioo' (by positivity) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [h1]; norm_num, by rw [h0]; norm_num⟩)
  refine ⟨θ, hθ, ?_⟩
  change pfaffianList (pathMatrix θ) l = 0
  have h2 : (evenOddBlock θ).det = 0 := by
    rw [← Complex.conj_eq_iff_re.1 (conj_det_evenOddBlock θ)]
    exact_mod_cast hz
  rw [pathMatrix_eq, h, h2, mul_zero]

end ReducedStaggered

end LGT

end
