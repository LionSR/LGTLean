/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Haar
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# The link space of `SU(2)` inside `L²(SU(2))`: the algebraic half of Peter–Weyl

The sources identify the link space of an `SU(2)` lattice gauge theory in the representation
basis with the square-integrable functions on the group: the state `|j m n⟩` is the function
`g ↦ √(2j + 1) D^j_{mn}(g)` (arXiv:1409.3085v2, equation `Fourier`, lines 92–98 and 694–697;
arXiv:1511.08426, equation `FTrans`, lines 188–193, and line 232 for `SU(2)` with Euler angles,
with the Haar measure normalized to mass one in place of `8π²`; arXiv:1708.00362v2, lines
913–919, "isomorphic to the function space spanned by the `D^{r_k}_{m,n}`, with `R(g)` and
`L(g)` equivalent to the right and left translations").

This file constructs that map on the link space `⊕_J V_J ⊗ V_J^*` of finitely supported wave
functions (`LGT.RepBasis.Space`, blocks in the monomial bases of
`LGTLean/Realization/SU2Unitarity.lean`) and proves the half of the identification that is
algebra.

* `LGT.SU2Irreps.linkFunction` sends a wave function `Ψ` to the continuous function
  `g ↦ Σ_J √(J + 1) tr(Ψ̃_Jᵀ D^{J/2}(g))`, where `Ψ̃_J` is the coefficient matrix
  `⟨J/2, a, b | Ψ⟩` of the block (`LGT.SU2Irreps.toOrthonormal`); on a basis state it is
  `√(2j + 1) D^j_{ab}` (`LGT.SU2Irreps.blockFunction_apply_eq_sum`).
* `LGT.SU2Irreps.linkL2 μ` is the same map into `L²(SU(2), μ)`, for every left invariant
  probability measure `μ`, for instance the Haar measure `LGT.SU2Irreps.haarSU2`.
* **It preserves inner products** (`LGT.SU2Irreps.inner_linkL2`):
  `⟪W Ψ, W Φ⟫_{L²} = ⟨Ψ, Φ⟩`, the inner product `LGT.SU2Irreps.linkInnerHom` of the link space.
  This is the Schur orthogonality of `LGTLean/Realization/SU2Haar.lean`.
* **It intertwines the translations** (`LGT.SU2Irreps.linkFunction_leftHom`,
  `LGT.SU2Irreps.linkFunction_rightHom`): the left translation `Ψ_J ↦ D_J(h⁻¹)ᵀ Ψ_J` of the link
  space becomes `f ↦ f(h⁻¹ ·)` and the right translation `Ψ_J ↦ Ψ_J D_J(h)ᵀ` becomes
  `f ↦ f(· h)`.

## What remains

The analytic half of the Peter–Weyl theorem, that the range of `LGT.SU2Irreps.linkL2` is dense
in `L²(SU(2))`, is not proved here. It needs that the matrix coefficients of the `D^j` span the
polynomial functions in the entries of `g` and `ḡ` (every product of matrix coefficients
decomposes by the Clebsch–Gordan series, and the conjugate of a matrix coefficient is, up to a
sign, again one), Stone–Weierstrass on the compact group, and density of continuous functions in
`L²`. The isometry is therefore the
identification of the link space with a dense subspace of `L²(SU(2))` only once density is
known; the link space of finitely supported wave functions is the subspace spanned by the matrix
coefficients, which is what the representation-basis formulation of the sources uses.

The constructions mention gauge theory only through the link space; the statements on matrix
coefficients belong with `LGT.SU2Irreps` in QICLean.

## Main definitions

* `LGT.SU2Irreps.blockFunction` — the function on `SU(2)` of one block.
* `LGT.SU2Irreps.linkFunction` — the function on `SU(2)` of a wave function on the link.
* `LGT.SU2Irreps.linkL2` — the same into `L²(SU(2), μ)`.

## Main results

* `LGT.SU2Irreps.inner_linkL2` — the map preserves inner products.
* `LGT.SU2Irreps.linkFunction_leftHom`, `LGT.SU2Irreps.linkFunction_rightHom` — it intertwines
  the left and right translations with the regular representations.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–98 and 680–697.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193 and 232.
* J. Kull, A. Molnár, E. Zohar, J. I. Cirac, arXiv:1708.00362v2, lines 905–919.
-/

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The function of a block -/

/-- `√(J + 1)`, the normalization `√(dim j)` of the Fourier transform, `j = J / 2`. -/
def sqrtDim (J : ℕ) : ℂ :=
  ((√((J : ℝ) + 1) : ℝ) : ℂ)

/-- `|√(J + 1)|² = J + 1`. -/
theorem star_sqrtDim_mul_sqrtDim (J : ℕ) : star (sqrtDim J) * sqrtDim J = (J : ℂ) + 1 := by
  simp only [sqrtDim, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- The coefficient matrix of a block is additive. -/
theorem toOrthonormal_add (J : ℕ) (X Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    toOrthonormal J J (X + Y) = toOrthonormal J J X + toOrthonormal J J Y := by
  ext a b
  simp [toOrthonormal_apply, mul_add]

/-- The coefficient matrix of a block is homogeneous. -/
theorem toOrthonormal_smul (J : ℕ) (z : ℂ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    toOrthonormal J J (z • X) = z • toOrthonormal J J X := by
  ext a b
  simp only [toOrthonormal_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `tr(Yᵀ Z) = Σ_{ab} Y_{ab} Z_{ab}`. -/
theorem trace_transpose_mul {n : ℕ} (Y Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (Yᵀ * Z).trace = ∑ p : Fin (n + 1) × Fin (n + 1), Y p.1 p.2 * Z p.1 p.2 := by
  rw [Matrix.trace]
  simp only [diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type' fun a b ↦ Y a b * Z a b).symm

/-- **The function on `SU(2)` of a block** `X` of spin `J/2`:
`g ↦ √(J + 1) tr(X̃ᵀ D^{J/2}(g)) = Σ_{ab} ⟨J/2, a, b | X⟩ √(J + 1) D^{J/2}_{ab}(g)`, the
non-Abelian Fourier transform `⟨g | j a b⟩ = √(dim j) D^j_{ab}(g)` of arXiv:1409.3085v2, equation
`Fourier` (lines 92–98), and arXiv:1511.08426, equation `FTrans` (lines 188–193). -/
def blockFunction (J : ℕ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ →ₗ[ℂ] C(SU2, ℂ) where
  toFun X := ⟨fun g ↦ sqrtDim J * ((toOrthonormal J J X)ᵀ * wigner J g).trace,
    continuous_const.mul ((continuous_const.matrix_mul
      ((continuous_wigner J).comp continuous_subtype_val)).matrix_trace)⟩
  map_add' X Y := by
    ext g
    simp [toOrthonormal_add, transpose_add, Matrix.add_mul, trace_add, mul_add]
  map_smul' z X := by
    ext g
    simp only [toOrthonormal_smul, transpose_smul, Matrix.smul_mul, trace_smul,
      ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring

/-- The function of a block, by definition. -/
theorem blockFunction_apply (J : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) (g : SU2) :
    blockFunction J X g = sqrtDim J * ((toOrthonormal J J X)ᵀ * wigner J g).trace :=
  rfl

/-- The function of a block in the basis of matrix coefficients:
`Σ_{ab} ⟨J/2, a, b | X⟩ √(J + 1) D^{J/2}_{ab}(g)`. -/
theorem blockFunction_apply_eq_sum (J : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ)
    (g : SU2) : blockFunction J X g = ∑ p : Fin (J + 1) × Fin (J + 1),
      (sqrtDim J * toOrthonormal J J X p.1 p.2) * wigner J g p.1 p.2 := by
  rw [blockFunction_apply, trace_transpose_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-! ### The inner product -/

variable {μ : Measure SU2} [IsProbabilityMeasure μ]

/-- The integral of `(Σ_i u_i f_i) conj(Σ_j v_j h_j)` for continuous `f_i`, `h_j`. -/
theorem integral_sum_mul_star_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℂ) (v : κ → ℂ) (f : ι → SU2 → ℂ) (h : κ → SU2 → ℂ) (hf : ∀ i, Continuous (f i))
    (hh : ∀ j, Continuous (h j)) :
    ∫ g, (∑ i, u i * f i g) * star (∑ j, v j * h j g) ∂μ =
      ∑ i, ∑ j, u i * star (v j) * ∫ g, f i g * star (h j g) ∂μ := by
  have hint : ∀ i j, Integrable (fun g ↦ u i * star (v j) * (f i g * star (h j g))) μ :=
    fun i j ↦ (integrable_of_continuous ((hf i).mul (continuous_star.comp (hh j)))).const_mul _
  calc ∫ g, (∑ i, u i * f i g) * star (∑ j, v j * h j g) ∂μ
      = ∫ g, ∑ i, ∑ j, u i * star (v j) * (f i g * star (h j g)) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        simp only [star_sum, star_mul', Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∫ g, ∑ j, u i * star (v j) * (f i g * star (h j g)) ∂μ :=
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
    _ = ∑ i, ∑ j, ∫ g, u i * star (v j) * (f i g * star (h j g)) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        integral_const_mul _ _

/-- The matrix coefficients indexed by pairs are continuous. -/
theorem continuous_wigner_coe_apply_prod (J : ℕ) (p : Fin (J + 1) × Fin (J + 1)) :
    Continuous fun g : SU2 ↦ wigner J g p.1 p.2 :=
  continuous_wigner_coe_apply J p.1 p.2

/-- `tr(Y† Z) = Σ_{ab} conj(Y_{ab}) Z_{ab}`. -/
theorem trace_conjTranspose_mul {n : ℕ} (Y Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (Yᴴ * Z).trace = ∑ p : Fin (n + 1) × Fin (n + 1), star (Y p.1 p.2) * Z p.1 p.2 := by
  rw [Matrix.trace]
  simp only [diag_apply, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type' fun a b ↦ star (Y a b) * Z a b).symm

variable [μ.IsMulLeftInvariant]

/-- **The functions of two blocks are orthogonal unless the spins agree, and then their inner
product is that of the link space**: `∫ F_K(Y) conj(F_J(X)) dμ = ⟨X, Y⟩` for the blocks `X` of
spin `J/2` and `Y` of spin `K/2`, which vanishes for `J ≠ K`. -/
theorem integral_blockFunction_mul_star (J K : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ)
    (Y : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) :
    ∫ g, blockFunction K Y g * star (blockFunction J X g) ∂μ =
      linkInnerHom (DFinsupp.single J X) (DFinsupp.single K Y) := by
  simp_rw [blockFunction_apply_eq_sum]
  rw [integral_sum_mul_star_sum _ _ _ _ (continuous_wigner_coe_apply_prod K)
    (continuous_wigner_coe_apply_prod J), linkInnerHom_single]
  rcases eq_or_ne J K with rfl | hJK
  · simp only [integral_wigner_mul_star_wigner, ← Prod.ext_iff, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, DFinsupp.single_eq_same,
      blockInner_eq_trace_toOrthonormal, trace_conjTranspose_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hk : (J : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
    have hs := star_sqrtDim_mul_sqrtDim J
    rw [star_mul']
    field_simp
    linear_combination (star (toOrthonormal J J X p.1 p.2) * toOrthonormal J J Y p.1 p.2) * hs
  · simp only [integral_wigner_mul_star_wigner_of_ne (Ne.symm hJK), mul_zero,
      Finset.sum_const_zero]
    simp [DFinsupp.single_apply, hJK, blockInner]

/-! ### The map into `L²(SU(2))` -/

/-- **The function on `SU(2)` of a wave function on the link**,
`Ψ ↦ Σ_J Σ_{ab} ⟨J/2, a, b | Ψ⟩ √(J + 1) D^{J/2}_{ab}`: the non-Abelian Fourier transform of
arXiv:1409.3085v2, equation `Fourier` (lines 92–98), on the finitely supported wave functions
of the representation basis. -/
def linkFunction : RepBasis.Space (fun k : ℕ ↦ Fin (k + 1)) →ₗ[ℂ] C(SU2, ℂ) :=
  DFinsupp.lsum ℕ blockFunction

/-- The function of a wave function supported on one block. -/
theorem linkFunction_single (J : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    linkFunction (DFinsupp.single J X) = blockFunction J X := by
  rw [linkFunction, DFinsupp.lsum_single]

variable (μ) in
/-- **The link space of `SU(2)` in `L²(SU(2), μ)`**: `LGT.SU2Irreps.linkFunction` followed by
the class of a continuous function in `L²`. Source: arXiv:1409.3085v2, lines 92–98 and 694–697;
arXiv:1511.08426, lines 188–193 and 232. -/
def linkL2 : RepBasis.Space (fun k : ℕ ↦ Fin (k + 1)) →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ : C(SU2, ℂ) →L[ℂ] Lp ℂ 2 μ).toLinearMap ∘ₗ linkFunction

omit [μ.IsMulLeftInvariant] in
/-- The class in `L²` of the function of a wave function. -/
theorem linkL2_apply (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkL2 μ Ψ = ContinuousMap.toLp 2 μ ℂ (linkFunction Ψ) :=
  rfl

/-- The inner product in `L²` of the functions of two blocks. -/
theorem inner_linkL2_single (J K : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ)
    (Y : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) :
    inner ℂ (linkL2 μ (DFinsupp.single J X)) (linkL2 μ (DFinsupp.single K Y)) =
      linkInnerHom (DFinsupp.single J X) (DFinsupp.single K Y) := by
  rw [linkL2_apply, linkL2_apply, ContinuousMap.inner_toLp, linkFunction_single,
    linkFunction_single, ← integral_blockFunction_mul_star (μ := μ)]
  rfl

/-- **The map of the link space into `L²(SU(2))` preserves inner products**:
`⟪W Ψ, W Φ⟫_{L²(SU(2), μ)} = ⟨Ψ, Φ⟩` for every left invariant probability measure `μ`, with the
inner product `LGT.SU2Irreps.linkInnerHom` of the link space, in which the states `|j a b⟩` are
orthonormal. This is the normalization of the non-Abelian Fourier transform, "following from the
great orthogonality theorem" (arXiv:1409.3085v2, lines 92–98). -/
theorem inner_linkL2 (Ψ Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    inner ℂ (linkL2 μ Ψ) (linkL2 μ Φ) = linkInnerHom Ψ Φ := by
  have hsingle : ∀ (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) K Y,
      inner ℂ (linkL2 μ Ψ) (linkL2 μ (DFinsupp.single K Y)) =
        linkInnerHom Ψ (DFinsupp.single K Y) := fun Ψ K Y ↦ by
    induction Ψ using DFinsupp.induction with
    | h0 => simp [linkInnerHom_zero]
    | ha J X Ψ _ _ ihΨ =>
      rw [map_add, inner_add_left, ihΨ, linkInnerHom_add, inner_linkL2_single]
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha K Y Φ _ _ ihΦ =>
    rw [map_add, inner_add_right, ihΦ, map_add, hsingle]

/-- The norm of `W Ψ` in `L²(SU(2))` is that of `Ψ` in the link space. -/
theorem norm_linkL2_sq (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    ((‖linkL2 μ Ψ‖ ^ 2 : ℝ) : ℂ) = linkInnerHom Ψ Ψ := by
  rw [← inner_linkL2 (μ := μ), inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [μ.IsMulLeftInvariant] in
/-- A wave function sent to zero is orthogonal to the image. -/
theorem inner_linkL2_eq_zero_of_eq_zero {Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)}
    (hΨ : linkL2 μ Ψ = 0) (Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    inner ℂ (linkL2 μ Ψ) (linkL2 μ Φ) = 0 := by
  rw [hΨ, inner_zero_left]

/-- **The map of the link space into `L²(SU(2))` is injective**: distinct wave functions on the
link are distinct functions on the group, since the inner product of the link space is positive
definite (`LGT.SU2Irreps.blockInner_self_eq_zero_iff`). -/
theorem linkL2_injective : Function.Injective (linkL2 μ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Ψ hΨ
  refine DFinsupp.ext fun J ↦ ?_
  have h := inner_linkL2 (μ := μ) Ψ (DFinsupp.single J (Ψ J))
  rw [inner_linkL2_eq_zero_of_eq_zero hΨ, linkInnerHom_single] at h
  exact (blockInner_self_eq_zero_iff J _).1 h.symm

/-! ### The translations -/

/-- The defining representation of `SU(2)` on `ℂ²`. -/
abbrev su2Hom : SU2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

/-- The left translation of one block: `F(D(h⁻¹)ᵀ X)(g) = F(X)(h⁻¹ g)`. -/
theorem blockFunction_transpose_rep_mul (J : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ)
    (h g : SU2) :
    blockFunction J ((irrep su2Hom J h⁻¹)ᵀ * X) g = blockFunction J X (h⁻¹ * g) := by
  rw [blockFunction_apply, blockFunction_apply, irrep_apply, toOrthonormal_mul,
    toOrthonormal_transpose_rep, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    wigner_coe_mul]
  rfl

/-- The right translation of one block: `F(X D(h)ᵀ)(g) = F(X)(g h)`. -/
theorem blockFunction_mul_transpose_rep (J : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ)
    (h g : SU2) :
    blockFunction J (X * (irrep su2Hom J h)ᵀ) g = blockFunction J X (g * h) := by
  rw [blockFunction_apply, blockFunction_apply, irrep_apply, toOrthonormal_mul,
    toOrthonormal_transpose_rep, transpose_mul, transpose_transpose, wigner_coe_mul,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rfl

/-- **The left translations of the link space are the left regular representation**:
`W(L_h Ψ)(g) = (W Ψ)(h⁻¹ g)`, where `L_h` acts on the blocks by `Ψ_J ↦ D_J(h⁻¹)ᵀ Ψ_J`
(`LGT.RepBasis.leftHom`). Source: arXiv:1708.00362v2, lines 913–919 (`L(g)` equivalent to the
left translation); arXiv:1511.08426, lines 188–193. -/
theorem linkFunction_leftHom (h : SU2) (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) (g : SU2) :
    linkFunction (RepBasis.leftHom (irrep su2Hom) h Ψ) g = linkFunction Ψ (h⁻¹ * g) := by
  induction Ψ using DFinsupp.induction with
  | h0 => simp
  | ha J X Ψ _ _ ih =>
    rw [map_add, map_add, ContinuousMap.add_apply, ih, RepBasis.leftHom_single,
      linkFunction_single, blockFunction_transpose_rep_mul, map_add, ContinuousMap.add_apply,
      linkFunction_single]

/-- **The right translations of the link space are the right regular representation**:
`W(R_h Ψ)(g) = (W Ψ)(g h)`, where `R_h` acts on the blocks by `Ψ_J ↦ Ψ_J D_J(h)ᵀ`
(`LGT.RepBasis.rightHom`). Source: arXiv:1708.00362v2, lines 913–919 (`R(g)` equivalent to the
right translation); arXiv:1511.08426, lines 188–193. -/
theorem linkFunction_rightHom (h : SU2) (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) (g : SU2) :
    linkFunction (RepBasis.rightHom (irrep su2Hom) h Ψ) g = linkFunction Ψ (g * h) := by
  induction Ψ using DFinsupp.induction with
  | h0 => simp
  | ha J X Ψ _ _ ih =>
    rw [map_add, map_add, ContinuousMap.add_apply, ih, RepBasis.rightHom_single,
      linkFunction_single, blockFunction_mul_transpose_rep, map_add, ContinuousMap.add_apply,
      linkFunction_single]

end SU2Irreps

end LGT

end
