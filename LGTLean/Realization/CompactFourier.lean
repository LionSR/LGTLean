/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactPeterWeyl
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The non-Abelian Fourier transform of a compact group

Let `G` be a compact group with Haar measure `μ` of total mass one and irreducible representations
`D^j` (`LGT.CompactGroup.IrrepFamily`). The link space of a lattice gauge theory has two bases, the
group element states `|g⟩` and the representation states `|j m n⟩`, related by

`⟨g | j m n⟩ = √(dim j / |G|) D^j_{mn}(g)`

(arXiv:1409.3085v2, equation `Fourier`, lines 93–96, for "any finite or compact Lie group",
line 76). In the group element basis a wave function is a square-integrable function on `G`, and
`|G|` is the total mass one of `μ`. This file proves the relation for every compact group.

* **The representation states** `√(dim j) D^j_{mn}` form a Hilbert basis of `L²(G)`
  (`LGT.CompactGroup.IrrepFamily.peterWeylBasis`): they are orthonormal by the great orthogonality
  theorem and span a dense subspace by the Peter–Weyl theorem.
* **The Fourier transform** `LGT.CompactGroup.IrrepFamily.fourier` is a unitary map of the Hilbert
  sum `⊕_J ℂ^{d_J × d_J}` of the representation blocks onto `L²(G)`; it sends `|j m n⟩` to
  `√(dim j) D^j_{mn}` (`LGT.CompactGroup.IrrepFamily.fourier_single`), and its inverse is
  `f ↦ √(dim j) ∫ conj D^j_{mn}(g) f(g) dμ(g)`
  (`LGT.CompactGroup.IrrepFamily.fourier_symm_apply`).
* **It intertwines the actions of the group.** The left translation `(λ_h f)(g) = f(h⁻¹ g)` acts on
  the blocks by `Ψ_J ↦ D^J(h⁻¹)ᵀ Ψ_J`, that is `|j m n⟩ ↦ Σ_k conj D^j_{km}(h) |j k n⟩`, and the
  right translation `(ρ_h f)(g) = f(g h)` by `Ψ_J ↦ Ψ_J D^J(h)ᵀ`, that is
  `|j m n⟩ ↦ Σ_k D^j_{kn}(h) |j m k⟩`
  (`LGT.CompactGroup.IrrepFamily.block_leftRegular`,
  `LGT.CompactGroup.IrrepFamily.block_rightRegular`), the actions of
  `LGT.RepBasis.leftHom`, `LGT.RepBasis.rightHom`.
* **The representation basis of the library**, the space `LGT.RepBasis.Space` of finitely supported
  wave functions, is mapped onto a dense subspace of `L²(G)`, its blocks to the blocks
  (`LGT.CompactGroup.IrrepFamily.linkL2`, `LGT.CompactGroup.IrrepFamily.block_linkL2`), and its
  translations to the translations of `L²(G)`
  (`LGT.CompactGroup.IrrepFamily.linkL2_leftHom`, `LGT.CompactGroup.IrrepFamily.linkL2_rightHom`).

The group is any compact topological group. A finite group with the discrete topology is one:
`L²(G)` is then the space of functions on `G` with the normalized counting measure, and the
source's normalization `√(dim j / |G|)` refers to the counting measure; that case is treated
without measures in `LGTLean/Realization/FiniteFourier.lean`. For `SU(2)` with the Wigner matrices
see `LGTLean/Realization/SU2RegularRep.lean`.

Except for the statements about `LGT.RepBasis.Space` this file mentions no gauge theory; the
Hilbert basis and the transform belong in QICLean and move there with the Peter–Weyl theorem.

## Main definitions

* `LGT.CompactGroup.IrrepFamily.repState` — the function `√(dim j) D^j_{mn}` in `L²(G)`.
* `LGT.CompactGroup.IrrepFamily.peterWeylBasis` — the Hilbert basis of representation states.
* `LGT.CompactGroup.IrrepFamily.fourier` — the unitary Fourier transform.
* `LGT.CompactGroup.block` — the matrix of the block `J` of a vector of the Hilbert sum.
* `LGT.CompactGroup.IrrepFamily.linkL2` — the Fourier transform on finitely supported wave
  functions.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 76–110.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193.
* J. Kull, A. Molnár, E. Zohar, J. I. Cirac, arXiv:1708.00362v2, lines 905–919.
-/

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type*} {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

/-! ### The Hilbert sum of the blocks -/

variable (d) in
/-- **The link space in the representation basis**: the Hilbert sum `⊕_J ℂ^{d_J × d_J}` of the
blocks, with orthonormal basis `|J m n⟩`. -/
abbrev BlockSum : Type _ :=
  lp (fun J ↦ EuclideanSpace ℂ (d J × d J)) 2

/-- The block `Ψ_J` of a vector of the Hilbert sum, as a matrix. -/
def block (Ψ : BlockSum d) (J : ι) : Matrix (d J) (d J) ℂ :=
  Matrix.of fun m n ↦ Ψ J (m, n)

omit [∀ J, DecidableEq (d J)] in
/-- The entries of a block. -/
@[simp]
theorem block_apply (Ψ : BlockSum d) (J : ι) (m n : d J) : block Ψ J m n = Ψ J (m, n) :=
  rfl

omit [∀ J, DecidableEq (d J)] in
/-- A vector of the Hilbert sum is determined by its blocks. -/
theorem block_ext {Ψ Φ : BlockSum d} (h : ∀ J, block Ψ J = block Φ J) : Ψ = Φ := by
  refine lp.ext (funext fun J ↦ ?_)
  ext ⟨m, n⟩
  exact congrFun₂ (h J) m n

/-! ### The representation states -/

variable (d) in
/-- `√(dim j)`, the normalization of the Fourier transform for the Haar measure of mass one. -/
def sqrtDim (J : ι) : ℂ :=
  ((√(Fintype.card (d J) : ℝ) : ℝ) : ℂ)

omit [∀ J, DecidableEq (d J)] in
/-- `√(dim j)` is real. -/
@[simp]
theorem star_sqrtDim (J : ι) : (starRingEnd ℂ) (sqrtDim d J) = sqrtDim d J := by
  simp [sqrtDim]

omit [∀ J, DecidableEq (d J)] in
/-- `√(dim j)² = dim j`. -/
theorem sqrtDim_mul_self (J : ι) : sqrtDim d J * sqrtDim d J = Fintype.card (d J) := by
  rw [sqrtDim, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

namespace IrrepFamily

/-- The normalization `√(dim j)` is nonzero for an irreducible representation. -/
theorem sqrtDim_ne_zero (D : IrrepFamily G d) (J : ι) : sqrtDim d J ≠ 0 := by
  have := nonempty_of_isIrreducible (D.rep J) (D.irreducible J)
  rw [sqrtDim, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact Nat.cast_pos.2 Fintype.card_pos

variable (D : IrrepFamily G d) [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- **The representation state** `|j m n⟩` in the group element basis: the function
`⟨g | j m n⟩ = √(dim j) D^j_{mn}(g)` in `L²(G)`, arXiv:1409.3085v2, equation `Fourier`
(lines 93–96), with `|G|` the total mass one of the Haar measure. -/
def repState (x : Σ J, d J × d J) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ (sqrtDim d x.1 • D.coeff x)

/-- The representation state is the function `√(dim j) D^j_{mn}`, almost everywhere. -/
theorem coeFn_repState (J : ι) (m n : d J) :
    D.repState μ ⟨J, m, n⟩ =ᵐ[μ] fun g ↦ sqrtDim d J * D.rep J g m n :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (sqrtDim d J • D.coeff ⟨J, m, n⟩)

/-- The inner product of a representation state with a function:
`⟨j m n | f⟩ = √(dim j) ∫ conj D^j_{mn}(g) f(g) dμ(g)`. -/
theorem inner_repState (J : ι) (m n : d J) (f : Lp ℂ 2 μ) :
    inner ℂ (D.repState μ ⟨J, m, n⟩) f =
      sqrtDim d J * ∫ g, star (D.rep J g m n) * f g ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [D.coeFn_repState μ J m n] with g hg
  rw [hg, RCLike.inner_apply, map_mul, star_sqrtDim, Complex.star_def]
  ring

variable [IsTopologicalGroup G] [μ.IsMulLeftInvariant]

/-- **The representation states are orthonormal**, "the normalization follows from the great
orthogonality theorem" (arXiv:1409.3085v2, lines 97–98). -/
theorem orthonormal_repState : Orthonormal ℂ (D.repState μ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨J, a, b⟩ ⟨K, c, e⟩
  have hJ := D.irreducible J
  have hK := D.irreducible K
  have hint : inner ℂ (D.repState μ ⟨J, a, b⟩) (D.repState μ ⟨K, c, e⟩) =
      sqrtDim d J * sqrtDim d K * ∫ g, D.rep K g c e * star (D.rep J g a b) ∂μ := by
    rw [D.inner_repState, mul_assoc, ← integral_const_mul (sqrtDim d K)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [D.coeFn_repState μ K c e] with g hg
    rw [hg]
    ring
  rw [hint]
  rcases eq_or_ne J K with rfl | hJK
  · rw [integral_mul_star_self (D.continuous_rep J) (D.unitary J), sqrtDim_mul_self]
    have hcard : (Fintype.card (d J) : ℂ) ≠ 0 := by
      have : Nonempty (d J) := ⟨a⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases h : a = c ∧ b = e
    · obtain ⟨rfl, rfl⟩ := h
      simp [hcard]
    · have h' : ¬(c = a ∧ e = b) := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
      have h'' : (⟨J, a, b⟩ : Σ J, d J × d J) ≠ ⟨J, c, e⟩ := by
        intro h''
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h''
        exact h h''
      simp [h', h'']
  · have := D.inequivalent hJK
    rw [integral_mul_star_of_isEmpty_equiv (D.continuous_rep J) (D.continuous_rep K)
      (D.unitary J), mul_zero, ite_eq_right fun h ↦ hJK (congrArg Sigma.fst h)]

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- The representation states span the matrix coefficients. -/
theorem span_repState : Submodule.span ℂ (Set.range (D.repState μ)) = D.coeffSpanL2 μ := by
  rw [coeffSpanL2_eq_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    rw [repState, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    have h : ContinuousMap.toLp 2 μ ℂ (D.coeff x) = (sqrtDim d x.1)⁻¹ • D.repState μ x := by
      rw [repState, map_smul, inv_smul_smul₀ (D.sqrtDim_ne_zero x.1)]
    change ContinuousMap.toLp 2 μ ℂ (D.coeff x) ∈ _
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **The Peter–Weyl basis of `L²(G)`**: for a compact group the representation states
`√(dim j) D^j_{mn}` form a Hilbert basis of the square-integrable functions on `G`, the statement
of arXiv:1409.3085v2, lines 93–101, that the group element states and the representation states
are two bases of the link space. -/
def peterWeylBasis : HilbertBasis (Σ J, d J × d J) ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (D.orthonormal_repState μ)
    (by rw [span_repState, orthogonal_coeffSpanL2])

/-- The vectors of the Peter–Weyl basis are the representation states. -/
@[simp]
theorem coe_peterWeylBasis : ⇑(D.peterWeylBasis μ) = D.repState μ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### The Fourier transform -/

/-- The Fourier transform on one block, `Ψ_J ↦ Σ_{mn} (Ψ_J)_{mn} √(dim J) D^J_{mn}`, a linear
isometry. -/
def blockIsometry (J : ι) : EuclideanSpace ℂ (d J × d J) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  ((EuclideanSpace.basisFun (d J × d J) ℂ).toBasis.constr ℂ
    fun p ↦ D.repState μ ⟨J, p⟩).isometryOfOrthonormal (v := (EuclideanSpace.basisFun _ ℂ).toBasis)
    (by simp) (by
      have h : ⇑((EuclideanSpace.basisFun (d J × d J) ℂ).toBasis.constr ℂ
          fun p ↦ D.repState μ ⟨J, p⟩) ∘ ⇑(EuclideanSpace.basisFun (d J × d J) ℂ).toBasis =
          D.repState μ ∘ Sigma.mk J := funext fun p ↦ by
        rw [Function.comp_apply, Module.Basis.constr_basis]
        rfl
      rw [h]
      exact (D.orthonormal_repState μ).comp _ sigma_mk_injective)

/-- The Fourier transform on one block. -/
theorem blockIsometry_apply (J : ι) (Ψ : EuclideanSpace ℂ (d J × d J)) :
    D.blockIsometry μ J Ψ = ∑ p, Ψ p • D.repState μ ⟨J, p⟩ := by
  change (EuclideanSpace.basisFun (d J × d J) ℂ).toBasis.constr ℂ _ Ψ = _
  rw [Module.Basis.constr_apply_fintype]
  rfl

/-- **`L²(G)` is the Hilbert sum of the representation blocks.** -/
theorem isHilbertSum : IsHilbertSum ℂ (fun J ↦ EuclideanSpace ℂ (d J × d J))
    (D.blockIsometry μ) := by
  refine IsHilbertSum.mk ?_ ?_
  · intro J K hJK Ψ Φ
    rw [blockIsometry_apply, blockIsometry_apply, sum_inner]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right,
      (D.orthonormal_repState μ).2 fun h ↦ hJK (congrArg Sigma.fst h), mul_zero, mul_zero]
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff,
      ← D.orthogonal_coeffSpanL2 μ, ← span_repState]
    refine Submodule.orthogonal_le (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨J, p⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem J ⟨EuclideanSpace.single p 1, ?_⟩
    change D.blockIsometry μ J _ = _
    rw [blockIsometry_apply, Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq]) (by simp)]
    simp

/-- **The non-Abelian Fourier transform of a compact group** (arXiv:1409.3085v2, equation
`Fourier`, lines 93–96): the unitary map from the representation basis, the Hilbert sum of the
blocks, to the group element basis `L²(G)`, `Ψ ↦ Σ_J Σ_{mn} (Ψ_J)_{mn} √(dim J) D^J_{mn}`. -/
def fourier : BlockSum d ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (D.isHilbertSum μ).linearIsometryEquiv.symm

/-- **The Fourier transform of a representation state**: `⟨g | j m n⟩ = √(dim j) D^j_{mn}(g)`,
arXiv:1409.3085v2, equation `Fourier`, lines 93–96, with `|G| = 1`. -/
theorem fourier_single [DecidableEq ι] (J : ι) (m n : d J) :
    D.fourier μ (lp.single 2 J (EuclideanSpace.single (m, n) 1)) = D.repState μ ⟨J, m, n⟩ := by
  rw [fourier, IsHilbertSum.linearIsometryEquiv_symm_apply_single, blockIsometry_apply,
    Finset.sum_eq_single (m, n) (fun q _ hq ↦ by simp [hq]) (by simp)]
  simp

/-- The Fourier transform as a convergent sum over the representation states. -/
theorem hasSum_fourier (Ψ : BlockSum d) :
    HasSum (fun J ↦ ∑ p, Ψ J p • D.repState μ ⟨J, p⟩) (D.fourier μ Ψ) := by
  simp_rw [← blockIsometry_apply]
  exact (D.isHilbertSum μ).hasSum_linearIsometryEquiv_symm Ψ

/-- The coefficients of the inverse Fourier transform are inner products with the representation
states. -/
theorem block_fourier_symm (f : Lp ℂ 2 μ) (J : ι) (m n : d J) :
    block ((D.fourier μ).symm f) J m n = inner ℂ (D.repState μ ⟨J, m, n⟩) f := by
  classical
  rw [← fourier_single, ← LinearIsometryEquiv.inner_map_map (D.fourier μ).symm,
    LinearIsometryEquiv.symm_apply_apply, lp.inner_single_left, block_apply]
  simp [EuclideanSpace.inner_single_left]

/-- **The inverse Fourier transform**: `⟨j m n | f⟩ = √(dim j) ∫ conj D^j_{mn}(g) f(g) dμ(g)`. -/
theorem fourier_symm_apply (f : Lp ℂ 2 μ) (J : ι) (m n : d J) :
    block ((D.fourier μ).symm f) J m n =
      sqrtDim d J * ∫ g, star (D.rep J g m n) * f g ∂μ := by
  rw [block_fourier_symm, inner_repState]

/-! ### The translations -/

/-- The left translation of a representation state: `λ_h |j m n⟩ = Σ_k D^j_{mk}(h⁻¹) |j k n⟩`. -/
theorem leftRegular_repState (h : G) (J : ι) (m n : d J) :
    leftRegular μ h (D.repState μ ⟨J, m, n⟩) =
      ∑ k, D.rep J h⁻¹ m k • D.repState μ ⟨J, k, n⟩ := by
  simp only [repState, leftRegular_toLp, ← map_smul, ← map_sum]
  congr 1
  ext g
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply, coeff_apply,
    map_mul, Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The right translation of a representation state: `ρ_h |j m n⟩ = Σ_k D^j_{kn}(h) |j m k⟩`. -/
theorem rightRegular_repState (h : G) (J : ι) (m n : d J) :
    rightRegular μ h (D.repState μ ⟨J, m, n⟩) =
      ∑ k, D.rep J h k n • D.repState μ ⟨J, m, k⟩ := by
  simp only [repState, rightRegular_toLp, ← map_smul, ← map_sum]
  congr 1
  ext g
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply, coeff_apply,
    map_mul, Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- `conj D^J_{mn}(g⁻¹) = D^J_{nm}(g)` for a unitary representation. -/
theorem star_rep_inv (J : ι) (g : G) (m n : d J) :
    (starRingEnd ℂ) (D.rep J g⁻¹ m n) = D.rep J g n m := by
  rw [inv_apply_eq_star (D.unitary J), Complex.star_def, Complex.conj_conj]

/-- **The Fourier transform intertwines the left actions**: the left translation
`(λ_h f)(g) = f(h⁻¹ g)` of `L²(G)` is `Ψ_J ↦ D^J(h⁻¹)ᵀ Ψ_J` on the blocks, the left action
`Θ^L_h` of the link in the representation basis (`LGT.RepBasis.leftHom`). Source:
arXiv:1409.3085v2, lines 93–110. -/
theorem block_leftRegular (h : G) (f : Lp ℂ 2 μ) (J : ι) :
    block ((D.fourier μ).symm (leftRegular μ h f)) J =
      (D.rep J h⁻¹)ᵀ * block ((D.fourier μ).symm f) J := by
  ext m n
  have hinv : leftRegular μ h (leftRegular μ h⁻¹ (D.repState μ ⟨J, m, n⟩)) =
      D.repState μ ⟨J, m, n⟩ := by
    change (leftRegular μ h * leftRegular μ h⁻¹) _ = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [block_fourier_symm, ← hinv, LinearIsometryEquiv.inner_map_map, leftRegular_repState,
    sum_inner, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, star_rep_inv, transpose_apply, block_fourier_symm]

/-- **The Fourier transform intertwines the right actions**: the right translation
`(ρ_h f)(g) = f(g h)` of `L²(G)` is `Ψ_J ↦ Ψ_J D^J(h)ᵀ` on the blocks, the right action `Θ^R_h` of
the link in the representation basis (`LGT.RepBasis.rightHom`). Source: arXiv:1409.3085v2,
lines 93–110. -/
theorem block_rightRegular (h : G) (f : Lp ℂ 2 μ) (J : ι) :
    block ((D.fourier μ).symm (rightRegular μ h f)) J =
      block ((D.fourier μ).symm f) J * (D.rep J h)ᵀ := by
  ext m n
  have hinv : rightRegular μ h (rightRegular μ h⁻¹ (D.repState μ ⟨J, m, n⟩)) =
      D.repState μ ⟨J, m, n⟩ := by
    change (rightRegular μ h * rightRegular μ h⁻¹) _ = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [block_fourier_symm, ← hinv, LinearIsometryEquiv.inner_map_map, rightRegular_repState,
    sum_inner, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, star_rep_inv, transpose_apply, block_fourier_symm, mul_comm]

/-! ### Finitely supported wave functions -/

section Link

variable [DecidableEq ι]

/-- **The link space of the representation basis in `L²(G)`**: the Fourier transform of the
finitely supported wave functions, `Ψ ↦ Σ_J Σ_{mn} (Ψ_J)_{mn} √(dim J) D^J_{mn}`. -/
def linkL2 : RepBasis.Space d →ₗ[ℂ] Lp ℂ 2 μ :=
  DFinsupp.lsum ℕ fun J ↦ (D.blockIsometry μ J).toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℂ (d J × d J → ℂ)).symm.toLinearMap ∘ₗ
      (LinearEquiv.curry ℂ ℂ (d J) (d J)).symm.toLinearMap ∘ₗ
        (Matrix.ofLinearEquiv ℂ).symm.toLinearMap

/-- The Fourier transform of a wave function supported on one block. -/
theorem linkL2_single (J : ι) (X : Matrix (d J) (d J) ℂ) :
    D.linkL2 μ (DFinsupp.single J X) = ∑ p : d J × d J, X p.1 p.2 • D.repState μ ⟨J, p⟩ := by
  rw [linkL2, DFinsupp.lsum_single]
  exact D.blockIsometry_apply μ J _

/-- The state `|J m n⟩` of the representation basis goes to the function `√(dim J) D^J_{mn}`. -/
theorem linkL2_single_single (J : ι) (m n : d J) :
    D.linkL2 μ (DFinsupp.single J (Matrix.single m n 1)) = D.repState μ ⟨J, m, n⟩ := by
  rw [linkL2_single, Finset.sum_eq_single (m, n)]
  · simp
  · rintro ⟨a, b⟩ _ hab
    rw [Matrix.single_apply_of_ne, zero_smul]
    rintro ⟨rfl, rfl⟩
    exact hab rfl
  · simp

/-- **The blocks of a finitely supported wave function are the blocks of its image in the Hilbert
sum**: `Ψ ↦ F⁻¹ (W Ψ)` is the inclusion of the finitely supported families of matrices. -/
theorem block_linkL2 (Ψ : RepBasis.Space d) (J : ι) :
    block ((D.fourier μ).symm (D.linkL2 μ Ψ)) J = Ψ J := by
  ext m n
  rw [block_fourier_symm]
  induction Ψ using DFinsupp.induction with
  | h0 => simp
  | ha K X Ψ _ _ ih =>
    rw [map_add, inner_add_right, ih, DFinsupp.add_apply, Matrix.add_apply]
    congr 1
    rw [linkL2_single, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.1 (D.orthonormal_repState μ)]
    rcases eq_or_ne J K with rfl | hJK
    · rw [Finset.sum_eq_single (m, n)]
      · simp
      · rintro ⟨a, b⟩ _ hab
        have : (⟨J, m, n⟩ : Σ J, d J × d J) ≠ ⟨J, a, b⟩ := by
          intro h
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
          exact hab (Prod.ext h.1.symm h.2.symm)
        simp [this]
      · simp
    · rw [DFinsupp.single_eq_of_ne hJK]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right fun h ↦ hJK (congrArg Sigma.fst h), mul_zero]

/-- The Fourier transform is injective on the finitely supported wave functions. -/
theorem linkL2_injective : Function.Injective (D.linkL2 μ) := fun Ψ Φ h ↦
  DFinsupp.ext fun J ↦ by rw [← D.block_linkL2 μ Ψ J, h, block_linkL2]

/-- **The finitely supported wave functions are dense in `L²(G)`.** -/
theorem denseRange_linkL2 : DenseRange (D.linkL2 μ) := by
  rw [DenseRange, ← LinearMap.coe_range]
  refine (D.dense_coeffSpanL2 μ).mono ?_
  rw [← span_repState]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨J, m, n⟩, rfl⟩
  exact ⟨_, D.linkL2_single_single μ J m n⟩

/-- **The left translations of the representation basis are the left regular representation**:
`W(Θ^L_h Ψ) = λ_h (W Ψ)`. Source: arXiv:1409.3085v2, lines 93–110. -/
theorem linkL2_leftHom (h : G) (Ψ : RepBasis.Space d) :
    D.linkL2 μ (RepBasis.leftHom D.rep h Ψ) = leftRegular μ h (D.linkL2 μ Ψ) := by
  refine (D.fourier μ).symm.injective (block_ext fun J ↦ ?_)
  rw [block_leftRegular, block_linkL2, block_linkL2, RepBasis.leftHom_apply]

/-- **The right translations of the representation basis are the right regular representation**:
`W(Θ^R_h Ψ) = ρ_h (W Ψ)`. Source: arXiv:1409.3085v2, lines 93–110. -/
theorem linkL2_rightHom (h : G) (Ψ : RepBasis.Space d) :
    D.linkL2 μ (RepBasis.rightHom D.rep h Ψ) = rightRegular μ h (D.linkL2 μ Ψ) := by
  refine (D.fourier μ).symm.injective (block_ext fun J ↦ ?_)
  rw [block_rightRegular, block_linkL2, block_linkL2, RepBasis.rightHom_apply]

end Link

end IrrepFamily

end CompactGroup

end LGT

end
