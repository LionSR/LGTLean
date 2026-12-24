/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactFourier
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.MeasureTheory.Function.Holder

/-!
# The gauge link of a compact group on `L²(G)`

For a compact group `G` with Haar measure `μ` of total mass one the link variable of a
representation `D^j` acts on the wave functions `f ∈ L²(G)` by multiplication with the matrix
coefficients, `(U^j_{mn} f)(g) = D^j_{mn}(g) f(g)`, the meaning of
`⟨g| U^j_{mn} |h⟩ = D^j_{mn}(g) δ_{gh}` (arXiv:1409.3085v2, equation `gUh`, lines 452–454) for a
compact Lie group. With the left and right translations as `Θ^L`, `Θ^R` it is a gauge link in the
algebra of bounded operators on `L²(G)` (`LGT.CompactGroup.gaugeLink`):
`Θ^L_g U Θ^L_g† = D(g⁻¹) U` and `Θ^R_g U Θ^R_g† = U D(g)` (arXiv:1409.3085v2, lines 103–110).

In the representation basis `|j m n⟩ = √(dim j) D^j_{mn}` its matrix elements are Haar integrals of
three matrix coefficients (`LGT.CompactGroup.IrrepFamily.inner_U_repState`), and the
Clebsch–Gordan series evaluates them: **Proposition 3** of arXiv:1409.3085v2 (equation `Uj`, lines
460–483),
`⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J / dim K) Σ_α ⟨J M j m | K N α⟩ ⟨K N' α | J M' j m'⟩`,
for every compact group (`LGT.CompactGroup.IrrepFamily.inner_U_repState_eq_sum`).

**Local fix (multiplicity labels):** the source prints the right-hand side without the label `α`,
which is correct when `K` occurs in `J ⊗ j` at most once
(`LGT.CompactGroup.IrrepFamily.inner_U_repState_eq_mul`). See
`docs/paper-gaps/zb14_finite_fourier_scope.tex`; the finite group is treated in
`LGTLean/Realization/FiniteFourier.lean`.

## Main definitions

* `LGT.CompactGroup.mulOp` — multiplication by a continuous function on `L²(G)`.
* `LGT.CompactGroup.gaugeLink` — the gauge link on `L²(G)`.

## Main results

* `LGT.CompactGroup.isInvertible_gaugeLink` — the link is untruncated.
* `LGT.CompactGroup.IrrepFamily.inner_U_repState`,
  `LGT.CompactGroup.IrrepFamily.inner_U_repState_eq_sum`,
  `LGT.CompactGroup.IrrepFamily.inner_U_repState_eq_mul` — Proposition 3.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 103–110 and 452–483.
-/

open Matrix MeasureTheory
open scoped ENNReal Kronecker

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G)

/-! ### Multiplication operators -/

section Mul

variable [IsFiniteMeasure μ]

/-- **Multiplication by a continuous function** `φ` on `L²(G)`, `(φ f)(g) = φ(g) f(g)`, a bounded
operator. -/
def mulOp (φ : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (ContinuousMap.toLp ∞ μ ℂ φ)

/-- `(φ f)(g) = φ(g) f(g)` for almost every `g`. -/
theorem coeFn_mulOp (φ : C(G, ℂ)) (f : Lp ℂ 2 μ) : mulOp μ φ f =ᵐ[μ] fun g ↦ φ g * f g := by
  have h := ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousMap.toLp ∞ μ ℂ φ) f
  refine h.trans ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ φ] with g hg
  rw [hg]
  rfl

/-- Multiplication on the class of a continuous function. -/
theorem mulOp_toLp (φ F : C(G, ℂ)) :
    mulOp μ φ (ContinuousMap.toLp 2 μ ℂ F) = ContinuousMap.toLp 2 μ ℂ (φ * F) := by
  refine Lp.ext ((coeFn_mulOp μ φ _).trans ?_)
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (φ * F)] with g h1 h2
  rw [h1, h2]
  rfl

/-- Two bounded operators on `L²(G)` that agree on the classes of continuous functions are
equal. -/
theorem clm_ext [NormalSpace G] [μ.WeaklyRegular] {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h : ∀ F : C(G, ℂ), S (ContinuousMap.toLp 2 μ ℂ F) = T (ContinuousMap.toLp 2 μ ℂ F)) :
    S = T :=
  ContinuousLinearMap.ext fun f ↦ congrFun
    ((ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.ofNat_ne_top).equalizer S.continuous
      T.continuous (funext h)) f

/-- The multiplication operators multiply as the functions. -/
theorem mulOp_mul [NormalSpace G] [μ.WeaklyRegular] (φ χ : C(G, ℂ)) :
    mulOp μ (φ * χ) = mulOp μ φ * mulOp μ χ :=
  clm_ext μ fun F ↦ by
    rw [mul_apply_eq_comp, mulOp_toLp, mulOp_toLp, mulOp_toLp, mul_assoc]

/-- Multiplication by the constant `1` is the identity. -/
theorem mulOp_one [NormalSpace G] [μ.WeaklyRegular] : mulOp μ (1 : C(G, ℂ)) = 1 :=
  clm_ext μ fun F ↦ by rw [mulOp_toLp, one_mul, one_apply_eq_self]

/-- The multiplication operator depends linearly on the function. -/
theorem mulOp_sum {κ : Type*} (s : Finset κ) (φ : κ → C(G, ℂ)) :
    mulOp μ (∑ i ∈ s, φ i) = ∑ i ∈ s, mulOp μ (φ i) := by
  simp only [mulOp, map_sum]

/-- The multiplication operator depends linearly on the function. -/
theorem mulOp_smul (z : ℂ) (φ : C(G, ℂ)) : mulOp μ (z • φ) = z • mulOp μ φ := by
  simp only [mulOp, map_smul]

/-- **The multiplication by `conj φ` is the adjoint of the multiplication by `φ`.** -/
theorem adjoint_mulOp (φ : C(G, ℂ)) :
    ContinuousLinearMap.adjoint (mulOp μ φ) = mulOp μ (star φ) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun f h ↦ ?_) |>.symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp μ (star φ) f, coeFn_mulOp μ φ h] with g h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, ContinuousMap.star_apply, Complex.star_def,
    Complex.conj_conj]
  ring

end Mul

/-! ### The gauge link -/

section Link

variable [Group G] [IsTopologicalGroup G]

/-- The left translations as bounded operators. -/
def leftOp [μ.IsMulLeftInvariant] : G →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun h := (leftRegular μ h).toContinuousLinearEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' h k := by rw [map_mul]; rfl

/-- The right translations as bounded operators. -/
def rightOp [μ.IsMulRightInvariant] : G →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun h := (rightRegular μ h).toContinuousLinearEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' h k := by rw [map_mul]; rfl

omit [CompactSpace G] in
/-- The left translation operator is the left regular representation. -/
@[simp]
theorem leftOp_apply [μ.IsMulLeftInvariant] (h : G) (f : Lp ℂ 2 μ) :
    leftOp μ h f = leftRegular μ h f :=
  rfl

omit [CompactSpace G] in
/-- The right translation operator is the right regular representation. -/
@[simp]
theorem rightOp_apply [μ.IsMulRightInvariant] (h : G) (f : Lp ℂ 2 μ) :
    rightOp μ h f = rightRegular μ h f :=
  rfl

/-- The left translation of a multiplication operator: `λ_h φ = φ(h⁻¹ ·) λ_h`. -/
theorem leftOp_mul_mulOp [IsFiniteMeasure μ] [μ.WeaklyRegular] [μ.IsMulLeftInvariant] (h : G)
    (φ : C(G, ℂ)) :
    leftOp μ h * mulOp μ φ =
      mulOp μ (φ.comp ⟨(h⁻¹ * ·), continuous_const.mul continuous_id⟩) * leftOp μ h :=
  clm_ext μ fun F ↦ by
    simp only [mul_apply_eq_comp, mulOp_toLp, leftOp_apply, leftRegular_toLp]
    rfl

/-- The right translation of a multiplication operator: `ρ_h φ = φ(· h) ρ_h`. -/
theorem rightOp_mul_mulOp [IsFiniteMeasure μ] [μ.WeaklyRegular] [μ.IsMulRightInvariant] (h : G)
    (φ : C(G, ℂ)) :
    rightOp μ h * mulOp μ φ =
      mulOp μ (φ.comp ⟨(· * h), continuous_id.mul continuous_const⟩) * rightOp μ h :=
  clm_ext μ fun F ↦ by
    simp only [mul_apply_eq_comp, mulOp_toLp, rightOp_apply, rightRegular_toLp]
    rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The link variable** `U_{mm'}`, `(U_{mm'} f)(g) = D_{mm'}(g) f(g)`: arXiv:1409.3085v2, equation
`gUh`, lines 452–454, on `L²(G)`. -/
def linkU [IsFiniteMeasure μ] (D : G →* Matrix n n ℂ) (hD : Continuous D) :
    Matrix n n (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  Matrix.of fun m m' ↦ mulOp μ (matrixCoeff D hD m m')

/-- The reverse link variable, multiplication by `D(g⁻¹)_{mm'}`. -/
def linkUrev [IsFiniteMeasure μ] (D : G →* Matrix n n ℂ) (hD : Continuous D) :
    Matrix n n (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  Matrix.of fun m m' ↦ mulOp μ ((matrixCoeff D hD m m').comp ⟨(·⁻¹), continuous_inv⟩)

/-- **The gauge link of a compact group on `L²(G)`**: the left and right translations and the link
variable `U_{mm'}`, multiplication by the matrix coefficient `D_{mm'}`, with
`Θ^L_g U Θ^L_g† = D(g⁻¹) U` and `Θ^R_g U Θ^R_g† = U D(g)`, in the algebra of bounded operators on
`L²(G)`. Source: arXiv:1409.3085v2, lines 103–110 and equation `gUh` (lines 452–454). -/
def gaugeLink [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (D : G →* Matrix n n ℂ)
    (hD : Continuous D) : GaugeLink D (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  GaugeLink.ofInverse ((leftOp μ).toHomUnits) ((rightOp μ).toHomUnits)
    (fun g h ↦ Commute.units_of_val
      (ContinuousLinearMap.ext fun f ↦ leftRegular_rightRegular μ g h f))
    (linkU μ D hD) (linkUrev μ D hD)
    (by
      refine Matrix.ext fun m m' ↦ ?_
      simp only [Matrix.mul_apply, linkU, linkUrev, Matrix.of_apply, ← mulOp_mul, ← mulOp_sum]
      rw [Matrix.one_apply, ← mulOp_one]
      split_ifs with h
      · congr 1
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h]
      · convert (mulOp_smul μ 0 1).trans (zero_smul ℂ _) using 2
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h])
    (by
      refine Matrix.ext fun m m' ↦ ?_
      simp only [Matrix.mul_apply, linkU, linkUrev, Matrix.of_apply, ← mulOp_mul, ← mulOp_sum]
      rw [Matrix.one_apply, ← mulOp_one]
      split_ifs with h
      · congr 1
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h]
      · convert (mulOp_smul μ 0 1).trans (zero_smul ℂ _) using 2
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h])
    (fun g ↦ by
      refine Matrix.ext fun m m' ↦ conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
      change leftOp μ g * mulOp μ _ = _ * leftOp μ g
      rw [leftOp_mul_mulOp]
      congr 1
      change _ = ∑ k, algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (D g⁻¹ m k) *
        mulOp μ (matrixCoeff D hD k m')
      simp only [← Algebra.smul_def, ← mulOp_smul, ← mulOp_sum]
      congr 1
      ext x
      simp [Matrix.mul_apply])
    (fun g ↦ by
      refine Matrix.ext fun m m' ↦ conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
      change rightOp μ g * mulOp μ _ = _ * rightOp μ g
      rw [rightOp_mul_mulOp]
      congr 1
      change _ = ∑ k, mulOp μ (matrixCoeff D hD m k) *
        algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (D g k m')
      simp only [← Algebra.commutes, ← Algebra.smul_def, ← mulOp_smul, ← mulOp_sum]
      congr 1
      ext x
      simp [Matrix.mul_apply, mul_comm])

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The link variable of the gauge link is the multiplication by the matrix coefficients. -/
theorem gaugeLink_U (D : G →* Matrix n n ℂ) (hD : Continuous D) (m m' : n) :
    (gaugeLink μ D hD).U m m' = mulOp μ (matrixCoeff D hD m m') :=
  rfl

/-- **The link on `L²(G)` is untruncated**: its link variable is invertible. -/
theorem isInvertible_gaugeLink (D : G →* Matrix n n ℂ) (hD : Continuous D) :
    (gaugeLink μ D hD).IsInvertible :=
  GaugeLink.isInvertible_ofInverse ..

/-- For a unitary representation the reverse link variable is the matrix of adjoints,
`(U⁻¹)_{mm'} = (U_{m'm})†`. -/
theorem gaugeLink_Urev (D : G →* Matrix n n ℂ) (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (m m' : n) :
    (gaugeLink μ D hD).Urev m m' = ContinuousLinearMap.adjoint ((gaugeLink μ D hD).U m' m) := by
  rw [gaugeLink_U, adjoint_mulOp]
  change mulOp μ _ = _
  congr 1
  ext g
  exact map_inv_apply_eq_star _ (hU g) m' m

end Link

/-! ### The link variable in the representation basis -/

namespace IrrepFamily

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- `√(dim J) √(dim K) / dim K = √(dim J / dim K)`. -/
theorem sqrtDim_mul_sqrtDim_mul_inv [Group G] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : IrrepFamily G d) (J K : ι) :
    sqrtDim d J * sqrtDim d K * (Fintype.card (d K) : ℂ)⁻¹ =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) := by
  have h := D.sqrtDim_ne_zero K
  rw [← sqrtDim_mul_self K, Real.sqrt_div (by positivity)]
  push_cast
  change _ = sqrtDim d J / sqrtDim d K
  field_simp

variable [Group G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : IrrepFamily G d)
  {n : Type*} [Fintype n] [DecidableEq n] (Dj : G →* Matrix n n ℂ) (hDj : Continuous Dj)

/-- **The link variable in the representation basis** (arXiv:1409.3085v2, Proposition 3, the matrix
element from which the proof starts, lines 469–474, with the Haar measure of mass one):
`⟨K N N'| U^j_{mm'} |J M M'⟩ =
√(dim J) √(dim K) ∫ conj D^K_{NN'}(g) D^j_{mm'}(g) D^J_{MM'}(g) dμ(g)`. -/
theorem inner_U_repState (m m' : n) (J K : ι) (M M' : d J) (N N' : d K) :
    inner ℂ (D.repState μ ⟨K, N, N'⟩) ((gaugeLink μ Dj hDj).U m m' (D.repState μ ⟨J, M, M'⟩)) =
      sqrtDim d J * sqrtDim d K *
        ∫ g, star (D.rep K g N N') * Dj g m m' * D.rep J g M M' ∂μ := by
  rw [gaugeLink_U, D.inner_repState, mul_comm (sqrtDim d J), mul_assoc,
    ← integral_const_mul (sqrtDim d J)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp μ (matrixCoeff Dj hDj m m') (D.repState μ ⟨J, M, M'⟩),
    D.coeFn_repState μ J M M'] with g h1 h2
  rw [h1, h2, matrixCoeff_apply]
  ring

/-- The representation `D^J ⊗ D^j`. -/
private def tensorRep (J : ι) : G →* Matrix (d J × n) (d J × n) ℂ where
  toFun g := D.rep J g ⊗ₖ Dj g
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_kronecker_mul]

include hDj in
/-- **The Haar integral of three matrix coefficients**: if the Clebsch–Gordan coefficients `C_α`
form a basis of the intertwiners `D^K(g) C = C (D^J(g) ⊗ D^j(g))`, orthonormal in the normalization
`tr(C_α† C_β) = dim K δ_{αβ}`, then
`∫ conj D^K_{NN'} D^j_{mm'} D^J_{MM'} dμ = (dim K)⁻¹ Σ_α conj C_α(N, (M, m)) C_α(N', (M', m'))`. -/
theorem integral_three_coeff (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι) {α : Type*}
    [Fintype α] [DecidableEq α] (C : α → Matrix (d K) (d J × n) ℂ)
    (hC : ∀ a g, D.rep K g * C a = C a * (D.rep J g ⊗ₖ Dj g))
    (hCorth : ∀ a b, ((C a)ᴴ * C b).trace = if a = b then (Fintype.card (d K) : ℂ) else 0)
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ,
      (∀ g, D.rep K g * T = T * (D.rep J g ⊗ₖ Dj g)) → T ∈ Submodule.span ℂ (Set.range C))
    (m m' : n) (M M' : d J) (N N' : d K) :
    ∫ g, star (D.rep K g N N') * Dj g m m' * D.rep J g M M' ∂μ =
      (Fintype.card (d K) : ℂ)⁻¹ * ∑ a, star (C a N (M, m)) * C a N' (M', m') := by
  let E : G →* Matrix (d J × n) (d J × n) ℂ := tensorRep D Dj J
  have hEc : Continuous E := continuous_matrix fun a b ↦
    ((D.continuous_rep J).matrix_elem _ _).mul (hDj.matrix_elem _ _)
  have hE : ∀ g, E g = D.rep J g ⊗ₖ Dj g := fun _ ↦ rfl
  have hEU : ∀ g, E g ∈ unitaryGroup (d J × n) ℂ := fun g ↦
    Matrix.kronecker_mem_unitary (D.unitary J g) (hUj g)
  have hKc := D.continuous_rep K
  set X : Matrix (d K) (d J × n) ℂ := Matrix.single N' (M', m') 1
  set P := twirl μ E (D.rep K) X with hP
  have hPint : ∀ g, D.rep K g * P = P * (D.rep J g ⊗ₖ Dj g) := mul_twirl hEc hKc X
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hCspan P hPint)
  have htr : ∀ b, ((C b)ᴴ * P).trace = star (C b N' (M', m')) := by
    intro b
    have hX : ((C b)ᴴ * X).trace = star (C b N' (M', m')) := by
      simp [X, Matrix.trace_mul_single]
    have hg : ∀ g, ((C b)ᴴ * (D.rep K g * X * E g⁻¹)).trace = ((C b)ᴴ * X).trace := fun g ↦ by
      have h1 : E g⁻¹ * (C b)ᴴ * D.rep K g = (C b)ᴴ := by
        have h2 : (D.rep K g⁻¹ * C b)ᴴ = (C b * E g⁻¹)ᴴ := by rw [hC, hE]
        have h3 : ∀ g, (D.rep K g⁻¹)ᴴ = D.rep K g := fun g ↦ by
          ext x y
          rw [conjTranspose_apply, map_inv_apply_eq_star _ (D.unitary K _), star_star]
        have h4 : ∀ g, (E g⁻¹)ᴴ = E g := fun g ↦ by
          ext x y
          rw [conjTranspose_apply, map_inv_apply_eq_star _ (hEU _), star_star]
        rw [conjTranspose_mul, conjTranspose_mul, h3, h4] at h2
        rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
          Matrix.one_mul]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h1]
    have h := linearMap_entrywiseIntegral (μ := μ) (continuous_twirl_integrand hEc hKc X)
      ((Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ mulLeftLinearMap _ ℂ (C b)ᴴ)
    simp only [LinearMap.comp_apply, mulLeftLinearMap_apply, traceLinearMap_apply, hg,
      integral_const, probReal_univ, one_smul] at h
    rw [hP, twirl, h, hX]
  have hcard : (Fintype.card (d K) : ℂ) ≠ 0 := by
    have : Nonempty (d K) := ⟨N⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc' : ∀ b, c b = star (C b N' (M', m')) / Fintype.card (d K) := by
    intro b
    have h := htr b
    rw [← hc, Matrix.mul_sum, Matrix.trace_sum] at h
    simp only [Matrix.mul_smul, Matrix.trace_smul, hCorth, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h]
    field_simp
  have h := congrFun₂ hc N (M, m)
  rw [hP, twirl_single_apply, Matrix.sum_apply] at h
  have h' := congrArg (starRingEnd ℂ) h
  rw [← integral_conj] at h'
  have hint : ∫ g, star (D.rep K g N N') * Dj g m m' * D.rep J g M M' ∂μ =
      ∫ g, (starRingEnd ℂ) (D.rep K g N N' * E g⁻¹ (M', m') (M, m)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [map_inv_apply_eq_star _ (hEU _), map_mul, hE, Matrix.kronecker_apply,
      Complex.star_def, Complex.conj_conj]
    ring
  rw [hint, ← h', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, hc', map_mul, map_div₀, Complex.star_def,
    Complex.conj_conj, map_natCast]
  field_simp

/-- **Proposition 3 of arXiv:1409.3085v2 for a compact group** (equation `Uj`, lines 480–482, with
multiplicity labels): let `⟨K N α | J M j m⟩ = C_α(N, (M, m))` be a basis of the intertwiners
`D^K(g) C = C (D^J(g) ⊗ D^j(g))`, orthonormal in the normalization
`Σ_{N M m} conj C_α(N, (M, m)) C_β(N, (M, m)) = dim K δ_{αβ}` of an isometric embedding of `K` into
`J ⊗ j`. Then
`⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J / dim K) Σ_α ⟨J M j m | K N α⟩ ⟨K N' α | J M' j m'⟩`. -/
theorem inner_U_repState_eq_sum (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι) {α : Type*}
    [Fintype α] [DecidableEq α] (C : α → Matrix (d K) (d J × n) ℂ)
    (hC : ∀ a g, D.rep K g * C a = C a * (D.rep J g ⊗ₖ Dj g))
    (hCorth : ∀ a b, ((C a)ᴴ * C b).trace = if a = b then (Fintype.card (d K) : ℂ) else 0)
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ,
      (∀ g, D.rep K g * T = T * (D.rep J g ⊗ₖ Dj g)) → T ∈ Submodule.span ℂ (Set.range C))
    (m m' : n) (M M' : d J) (N N' : d K) :
    inner ℂ (D.repState μ ⟨K, N, N'⟩) ((gaugeLink μ Dj hDj).U m m' (D.repState μ ⟨J, M, M'⟩)) =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) *
        ∑ a, star (C a N (M, m)) * C a N' (M', m') := by
  rw [inner_U_repState, D.integral_three_coeff μ Dj hDj hUj J K C hC hCorth hCspan, ← mul_assoc,
    D.sqrtDim_mul_sqrtDim_mul_inv]

/-- **Proposition 3 of arXiv:1409.3085v2 as printed** (`Uj`, lines 480–482), for a compact group
and `K` occurring in `J ⊗ j` once: if the Clebsch–Gordan coefficients
`⟨K N | J M j m⟩ = C(N, (M, m))` span the intertwiners of `J ⊗ j` with `K`, normalized by
`Σ_{N M m} |⟨K N | J M j m⟩|² = dim K`, then
`⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J / dim K) ⟨J M j m | K N⟩ ⟨K N' | J M' j m'⟩`. -/
theorem inner_U_repState_eq_mul (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι)
    (C : Matrix (d K) (d J × n) ℂ) (hC : ∀ g, D.rep K g * C = C * (D.rep J g ⊗ₖ Dj g))
    (hCorth : (Cᴴ * C).trace = Fintype.card (d K))
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ,
      (∀ g, D.rep K g * T = T * (D.rep J g ⊗ₖ Dj g)) → T ∈ ℂ ∙ C)
    (m m' : n) (M M' : d J) (N N' : d K) :
    inner ℂ (D.repState μ ⟨K, N, N'⟩) ((gaugeLink μ Dj hDj).U m m' (D.repState μ ⟨J, M, M'⟩)) =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) *
        (star (C N (M, m)) * C N' (M', m')) := by
  rw [D.inner_U_repState_eq_sum μ Dj hDj hUj J K (fun _ : Unit ↦ C) (fun _ ↦ hC)
    (fun _ _ ↦ by simpa using hCorth) fun T hT ↦ by simpa [Set.range_const] using hCspan T hT]
  simp

end IrrepFamily

end CompactGroup

end LGT

end
