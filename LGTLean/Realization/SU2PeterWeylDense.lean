/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2PeterWeyl
import LGTLean.TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the matrix coefficients of `SU(2)`: the analytic half of Peter–Weyl

The sources identify the link space of an `SU(2)` lattice gauge theory in the representation
basis with `L²(SU(2))` through the non-Abelian Fourier transform `|j m n⟩ ↦ √(2j + 1) D^j_{mn}`
(arXiv:1409.3085v2, equation `Fourier`, lines 92–98 and 694–697; arXiv:1511.08426, equation
`FTrans`, lines 188–193 and 232). `LGTLean/Realization/SU2PeterWeyl.lean` proves that this map
`LGT.SU2Irreps.linkL2` preserves inner products. This file proves that its range is dense, so
that its closure is all of `L²(SU(2))`.

* **The products of matrix coefficients decompose by the Clebsch–Gordan series**
  (`LGT.SU2Irreps.coeffFun_mul`): `D^{j₁}_{a₁ a₁'} D^{j₂}_{a₂ a₂'}` is
  `Σ_{j b b'} ⟨j₁ a₁ j₂ a₂ | j b⟩ ⟨j₁ a₁' j₂ a₂' | j b'⟩ D^j_{b b'}`,
  from the intertwining property `LGT.SU2Irreps.sum_clebschGordan_mul_wigner_mul_wigner` and the
  orthogonality of the coefficients in the product indices
  (`TauCeti.SU2.sum_clebschGordan_mul_clebschGordan_right`).
* **The conjugate of a matrix coefficient is a combination of matrix coefficients**
  (`LGT.SU2Irreps.star_coeffFun`): `D^j(g)† = D^j(w) D^j(g)ᵀ D^j(wᵀ)` for the Weyl element `w`,
  since `g⁻¹ = w gᵀ wᵀ` for `det g = 1`.
* Hence the span of the matrix coefficients is a star subalgebra of `C(SU(2), ℂ)`
  (`LGT.SU2Irreps.coeffAlgebra`); it contains the constants (`D^0 = 1`) and separates points
  (`D^{1/2}(g) = g`), so it is dense by the Stone–Weierstrass theorem
  (`LGT.SU2Irreps.dense_coeffSpan`).
* The span of the matrix coefficients is the range of `LGT.SU2Irreps.linkFunction`
  (`LGT.SU2Irreps.range_linkFunction`), and continuous functions are dense in `L²` for every
  finite Borel measure on the compact metrizable space `SU(2)`, so **the range of
  `LGT.SU2Irreps.linkL2 μ` is dense in `L²(SU(2), μ)`** for every probability measure `μ`
  (`LGT.SU2Irreps.denseRange_linkL2`), in particular for the Haar measure
  `LGT.SU2Irreps.haarSU2`. Its orthogonal complement is zero
  (`LGT.SU2Irreps.orthogonal_range_linkL2`).

Together with `LGT.SU2Irreps.inner_linkL2` this is the statement of the sources that the
normalized matrix coefficients `√(2j + 1) D^j_{mn}` form an orthonormal basis of
`L²(SU(2))` in the sense of Hilbert spaces: orthonormal, with dense span.

The statements on matrix coefficients mention no gauge theory and belong with `LGT.SU2Irreps`
in QICLean, where they move with the rest of `LGT.SU2Irreps`.

## Main definitions

* `LGT.SU2Irreps.coeffFun` — the matrix coefficient `g ↦ D^j_{ab}(g)` as a continuous function.
* `LGT.SU2Irreps.coeffSpan` — the span of all matrix coefficients.
* `LGT.SU2Irreps.coeffAlgebra` — the same span as a star subalgebra of `C(SU(2), ℂ)`.

## Main results

* `LGT.SU2Irreps.coeffFun_mul` — the Clebsch–Gordan series of a product of coefficients.
* `LGT.SU2Irreps.dense_coeffSpan` — density in `C(SU(2), ℂ)`.
* `LGT.SU2Irreps.denseRange_linkL2`, `LGT.SU2Irreps.topologicalClosure_range_linkL2`,
  `LGT.SU2Irreps.orthogonal_range_linkL2` — density in `L²(SU(2), μ)`.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–98 and 680–697.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193 and 232.
* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, (3.5.3) and §4.3.
-/

open Matrix MeasureTheory TauCeti.SU2
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The matrix coefficients -/

/-- **The matrix coefficient** `g ↦ D^j_{ab}(g)` of the spin `j = K / 2` representation, as a
continuous function on `SU(2)`. Up to the factor `√(2j + 1)` it is the function `⟨g | j a b⟩` of
the non-Abelian Fourier transform, arXiv:1409.3085v2, equation `Fourier` (lines 92–98). -/
def coeffFun (K : ℕ) (a b : Fin (K + 1)) : C(SU2, ℂ) :=
  ⟨fun g ↦ wigner K g a b, continuous_wigner_coe_apply K a b⟩

/-- The matrix coefficient at `g`, by definition. -/
theorem coeffFun_apply (K : ℕ) (a b : Fin (K + 1)) (g : SU2) :
    coeffFun K a b g = wigner K g a b :=
  rfl

/-- The orthogonality of the Clebsch–Gordan coefficients in the product indices [Edmonds,
(3.5.3)], `Σ_{j m} ⟨j₁ a₁ j₂ a₂ | j m⟩ ⟨j₁ c₁ j₂ c₂ | j m⟩ = δ_{a₁ c₁} δ_{a₂ c₂}`, with the
magnetic index summed over `Fin (K + 1)` and the coefficients in `ℂ`. -/
theorem sum_clebschGordan_mul_clebschGordan_fin (J₁ J₂ : ℕ) (a₁ c₁ : Fin (J₁ + 1))
    (a₂ c₂ : Fin (J₂ + 1)) :
    ∑ K ∈ Finset.range (J₁ + J₂ + 1), ∑ i : Fin (K + 1),
        (clebschGordan J₁ J₂ K a₁ a₂ i : ℂ) * clebschGordan J₁ J₂ K c₁ c₂ i =
      if a₁ = c₁ ∧ a₂ = c₂ then 1 else 0 := by
  have h := sum_clebschGordan_mul_clebschGordan_right (i₁' := c₁) (i₂' := c₂)
    (Nat.lt_succ_iff.1 a₁.2) (Nat.lt_succ_iff.1 a₂.2)
  have h' := congrArg (fun x : ℝ ↦ (x : ℂ)) h
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Fin.val_inj,
    apply_ite (fun x : ℝ ↦ (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ (clebschGordan J₁ J₂ K a₁ a₂ i : ℂ) * clebschGordan J₁ J₂ K c₁ c₂ i) (K + 1)

/-- **The Clebsch–Gordan series of a product of matrix coefficients**:
`D^{j₁}_{a₁ a₁'} D^{j₂}_{a₂ a₂'} = Σ_{j b b'} ⟨j₁ a₁ j₂ a₂ | j b⟩ ⟨j₁ a₁' j₂ a₂' | j b'⟩ D^j_{b b'}`
on `SU(2)` [Edmonds, §4.3], the decomposition of products of matrix elements behind the
Clebsch–Gordan expansions of arXiv:1511.08426. It follows from the intertwining property of the
coefficients and their orthogonality in the product indices. -/
theorem coeffFun_mul (J₁ J₂ : ℕ) (a₁ a₁' : Fin (J₁ + 1)) (a₂ a₂' : Fin (J₂ + 1)) :
    coeffFun J₁ a₁ a₁' * coeffFun J₂ a₂ a₂' =
      ∑ K ∈ Finset.range (J₁ + J₂ + 1), ∑ b : Fin (K + 1), ∑ b' : Fin (K + 1),
        ((clebschGordan J₁ J₂ K a₁ a₂ b : ℂ) * clebschGordan J₁ J₂ K a₁' a₂' b') •
          coeffFun K b b' := by
  ext g
  simp only [ContinuousMap.mul_apply, coeffFun_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.2.2
  calc wigner J₁ g a₁ a₁' * wigner J₂ g a₂ a₂'
      = ∑ c₁ : Fin (J₁ + 1), ∑ c₂ : Fin (J₂ + 1), (if a₁ = c₁ ∧ a₂ = c₂ then 1 else 0) *
          (wigner J₁ g c₁ a₁' * wigner J₂ g c₂ a₂') := by
        simp [ite_and]
    _ = ∑ c₁ : Fin (J₁ + 1), ∑ c₂ : Fin (J₂ + 1), ∑ K ∈ Finset.range (J₁ + J₂ + 1),
          ∑ i : Fin (K + 1), (clebschGordan J₁ J₂ K a₁ a₂ i : ℂ) *
            (clebschGordan J₁ J₂ K c₁ c₂ i * wigner J₁ g c₁ a₁' * wigner J₂ g c₂ a₂') := by
        simp only [← sum_clebschGordan_mul_clebschGordan_fin, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ K ∈ Finset.range (J₁ + J₂ + 1), ∑ i : Fin (K + 1),
          (clebschGordan J₁ J₂ K a₁ a₂ i : ℂ) * ∑ c₁ : Fin (J₁ + 1), ∑ c₂ : Fin (J₂ + 1),
            clebschGordan J₁ J₂ K c₁ c₂ i * wigner J₁ g c₁ a₁' * wigner J₂ g c₂ a₂' := by
        simp only [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_clebschGordan_mul_wigner_mul_wigner J₁ J₂ K hg i a₁' a₂', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### The star subalgebra of matrix coefficients -/

/-- **The span of the matrix coefficients** `D^j_{ab}` of all spins `j = K / 2`, in
`C(SU(2), ℂ)`: the functions on `SU(2)` of the finitely supported wave functions of the link
(`LGT.SU2Irreps.range_linkFunction`). -/
def coeffSpan : Submodule ℂ C(SU2, ℂ) :=
  Submodule.span ℂ
    (Set.range fun x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) ↦ coeffFun x.1 x.2.1 x.2.2)

/-- Every matrix coefficient lies in the span. -/
theorem coeffFun_mem_coeffSpan (K : ℕ) (a b : Fin (K + 1)) : coeffFun K a b ∈ coeffSpan :=
  Submodule.subset_span ⟨⟨K, a, b⟩, rfl⟩

/-- The constant function `1` is the matrix coefficient of spin zero, `D^0 = 1`. -/
theorem one_mem_coeffSpan : (1 : C(SU2, ℂ)) ∈ coeffSpan := by
  convert coeffFun_mem_coeffSpan 0 0 0
  ext g
  simp [coeffFun_apply, wigner_zero]

/-- **The span of the matrix coefficients is closed under products**, by the Clebsch–Gordan
series `LGT.SU2Irreps.coeffFun_mul`. -/
theorem mul_mem_coeffSpan {f h : C(SU2, ℂ)} (hf : f ∈ coeffSpan) (hh : h ∈ coeffSpan) :
    f * h ∈ coeffSpan := by
  have hle : coeffSpan * coeffSpan ≤ coeffSpan := by
    rw [coeffSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨J₁, a₁, a₁'⟩, rfl⟩, _, ⟨⟨J₂, a₂, a₂'⟩, rfl⟩, rfl⟩
    change coeffFun J₁ a₁ a₁' * coeffFun J₂ a₂ a₂' ∈ coeffSpan
    rw [coeffFun_mul]
    exact Submodule.sum_mem _ fun K _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.sum_mem _ fun b' _ ↦ Submodule.smul_mem _ _ (coeffFun_mem_coeffSpan K b b')
  exact hle (Submodule.mul_mem_mul hf hh)

/-- The inverse of a matrix of determinant one is `w Mᵀ wᵀ`, for the Weyl element
`w = [[0, -1], [1, 0]]`: `M (w Mᵀ wᵀ) = 1`. -/
theorem mul_weyl_mul_transpose_mul_weyl_transpose {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) : M * (weyl * Mᵀ * weylᵀ) = 1 := by
  rw [Matrix.det_fin_two] at hM
  have hT : ∀ a b c d : ℂ, !![a, b; c, d]ᵀ = !![a, c; b, d] := fun a b c d ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.eta_fin_two M]
  simp only [weyl, hT, Matrix.mul_fin_two, Matrix.one_fin_two, zero_mul, neg_mul, one_mul,
    zero_add, mul_zero, mul_neg, mul_one, neg_neg, add_zero, EmbeddingLike.apply_eq_iff_eq,
    vecCons_inj, and_true]
  exact ⟨⟨by linear_combination hM, by ring⟩, by ring, by linear_combination hM⟩

/-- **The conjugate Wigner matrix of `g ∈ SU(2)`**: `D^j(g)† = D^j(w) D^j(g)ᵀ D^j(wᵀ)`, so the
complex conjugate of a matrix coefficient is a fixed combination of matrix coefficients. -/
theorem conjTranspose_wigner_coe (k : ℕ) (g : SU2) :
    (wigner k g)ᴴ = wigner k weyl * (wigner k g)ᵀ * wigner k weylᵀ := by
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.2.2
  have hU := conjTranspose_wigner_mul_wigner k (Matrix.mem_unitaryGroup_iff'.1 g.2.1)
  calc (wigner k g)ᴴ
      = (wigner k g)ᴴ * (wigner k g * wigner k (weyl * (g : Matrix _ _ ℂ)ᵀ * weylᵀ)) := by
        rw [← wigner_mul, mul_weyl_mul_transpose_mul_weyl_transpose hg, wigner_one,
          Matrix.mul_one]
    _ = _ := by
        rw [← Matrix.mul_assoc, hU, Matrix.one_mul, wigner_mul, wigner_mul, wigner_transpose]

/-- The complex conjugate of a matrix coefficient:
`conj D^j_{ab}(g) = Σ_{cd} D^j_{bc}(w) D^j_{da}(wᵀ) D^j_{dc}(g)`. -/
theorem star_coeffFun (K : ℕ) (a b : Fin (K + 1)) :
    star (coeffFun K a b) = ∑ c : Fin (K + 1), ∑ d : Fin (K + 1),
      (wigner K weyl b c * wigner K weylᵀ d a) • coeffFun K d c := by
  ext g
  have h := congrFun (congrFun (conjTranspose_wigner_coe K g) b) a
  simp only [conjTranspose_apply, Matrix.mul_apply, transpose_apply] at h
  simp only [ContinuousMap.star_apply, coeffFun_apply, h, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The span of the matrix coefficients is closed under complex conjugation.** -/
theorem star_mem_coeffSpan {f : C(SU2, ℂ)} (hf : f ∈ coeffSpan) : star f ∈ coeffSpan := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨K, a, b⟩, rfl⟩ := hx
    rw [star_coeffFun]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (coeffFun_mem_coeffSpan K d c)
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- **The algebra of matrix coefficients**: the span of the matrix coefficients `D^j_{ab}` as a
star subalgebra of `C(SU(2), ℂ)`. -/
def coeffAlgebra : StarSubalgebra ℂ C(SU2, ℂ) where
  toSubalgebra := coeffSpan.toSubalgebra one_mem_coeffSpan fun _ _ ↦ mul_mem_coeffSpan
  star_mem' := star_mem_coeffSpan

/-- The algebra of matrix coefficients has the span of the matrix coefficients as its set. -/
theorem coe_coeffAlgebra : (coeffAlgebra : Set C(SU2, ℂ)) = coeffSpan :=
  rfl

/-- **The matrix coefficients separate the points of `SU(2)`**: those of spin one half are the
entries, `D^{1/2}(g) = g` (`LGT.SU2Irreps.wigner_spinHalf`). -/
theorem coeffAlgebra_separatesPoints : coeffAlgebra.SeparatesPoints := by
  intro g h hgh
  have hne : (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ h := fun e ↦ hgh (Subtype.ext e)
  obtain ⟨i, j, hij⟩ : ∃ i j, (g : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ (h : Matrix _ _ ℂ) i j := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  refine ⟨_, ⟨coeffFun 1 i j, coeffFun_mem_coeffSpan 1 i j, rfl⟩, ?_⟩
  simpa [coeffFun_apply, wigner_spinHalf] using hij

/-- **Stone–Weierstrass for the matrix coefficients**: the closure of the algebra of matrix
coefficients in the uniform norm is all of `C(SU(2), ℂ)`. -/
theorem coeffAlgebra_topologicalClosure : coeffAlgebra.topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    coeffAlgebra_separatesPoints

/-- **The matrix coefficients span a dense subspace of `C(SU(2), ℂ)`** in the uniform norm. -/
theorem dense_coeffSpan : Dense (coeffSpan : Set C(SU2, ℂ)) := by
  rw [← coe_coeffAlgebra, dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe,
    coeffAlgebra_topologicalClosure, StarSubalgebra.coe_top]

/-! ### The range of the map of the link space -/

/-- The normalization `√(J + 1)` is nonzero. -/
theorem sqrtDim_ne_zero (K : ℕ) : sqrtDim K ≠ 0 := by
  rw [sqrtDim, Complex.ofReal_ne_zero]
  positivity

/-- The function of a block is a combination of matrix coefficients of its spin. -/
theorem blockFunction_eq_sum (J : ℕ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockFunction J X = ∑ p : Fin (J + 1) × Fin (J + 1),
      (sqrtDim J * toOrthonormal J J X p.1 p.2) • coeffFun J p.1 p.2 := by
  ext g
  simp only [blockFunction_apply_eq_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, coeffFun_apply]

/-- Every matrix coefficient is the function of a wave function on the link supported on one
block: `D^j_{ab} = W(|j a b⟩) / √(2j + 1)`. -/
theorem coeffFun_mem_range_linkFunction (K : ℕ) (a b : Fin (K + 1)) :
    coeffFun K a b ∈ LinearMap.range linkFunction := by
  have ha : ((monoNorm K a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K a).ne'
  have hb : ((monoNorm K b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K b).ne'
  refine ⟨DFinsupp.single K (Matrix.single a b
    ((sqrtDim K)⁻¹ * ((monoNorm K a : ℝ) : ℂ) / ((monoNorm K b : ℝ) : ℂ))), ?_⟩
  ext g
  rw [linkFunction_single, blockFunction_apply_eq_sum, Finset.sum_eq_single (a, b)]
  · rw [toOrthonormal_apply, Matrix.single_apply_same, coeffFun_apply, Complex.ofReal_div]
    field_simp [sqrtDim_ne_zero K]
  · rintro ⟨c, d⟩ _ hcd
    rw [toOrthonormal_apply, Matrix.single_apply_of_ne, mul_zero, mul_zero, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact hcd rfl
  · simp

/-- **The functions of the wave functions on the link are exactly the span of the matrix
coefficients**: the range of `LGT.SU2Irreps.linkFunction` is `LGT.SU2Irreps.coeffSpan`. -/
theorem range_linkFunction : LinearMap.range linkFunction = coeffSpan := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨Ψ, rfl⟩
    induction Ψ using DFinsupp.induction with
    | h0 => simp
    | ha J X Ψ _ _ ih =>
      rw [map_add, linkFunction_single, blockFunction_eq_sum]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (coeffFun_mem_coeffSpan J p.1 p.2)) ih
  · rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨⟨K, a, b⟩, rfl⟩
    exact coeffFun_mem_range_linkFunction K a b

/-- **The functions of the wave functions on the link are dense in `C(SU(2), ℂ)`.** -/
theorem denseRange_linkFunction : DenseRange linkFunction := by
  rw [DenseRange, ← LinearMap.coe_range, range_linkFunction]
  exact dense_coeffSpan

/-! ### Density in `L²(SU(2))` -/

/-- `SU(2)` is metrizable, as a subspace of the `2 × 2` matrices; in particular every finite
Borel measure on it is weakly regular, so continuous functions are dense in its `L²`. -/
instance instMetrizableSpaceSU2 : TopologicalSpace.MetrizableSpace SU2 :=
  have : TopologicalSpace.MetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin 2 → Fin 2 → ℂ))
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- **The analytic half of the Peter–Weyl theorem for `SU(2)`**: the range of the map
`Ψ ↦ Σ_J Σ_{ab} ⟨J/2, a, b | Ψ⟩ √(J + 1) D^{J/2}_{ab}` of the link space into
`L²(SU(2), μ)` is dense, for every probability measure `μ`, in particular for the Haar measure
`LGT.SU2Irreps.haarSU2`. With `LGT.SU2Irreps.inner_linkL2`, the states `|j a b⟩` are carried to
an orthonormal family of `L²(SU(2))` with dense span, the identification of the link space with
`L²(SU(2))` of arXiv:1409.3085v2, equation `Fourier` (lines 92–98 and 694–697), and of
arXiv:1511.08426, equation `FTrans` (lines 188–193 and 232). -/
theorem denseRange_linkL2 (μ : Measure SU2) [IsProbabilityMeasure μ] :
    DenseRange (linkL2 μ) :=
  (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.ofNat_ne_top).comp
    denseRange_linkFunction (ContinuousMap.toLp 2 μ ℂ).continuous

/-- The closure of the range of the link space in `L²(SU(2), μ)` is everything. -/
theorem topologicalClosure_range_linkL2 (μ : Measure SU2) [IsProbabilityMeasure μ] :
    (LinearMap.range (linkL2 μ)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
  exact denseRange_linkL2 μ

/-- **A square-integrable function orthogonal to every matrix coefficient vanishes**: the
orthogonal complement of the range of the link space in `L²(SU(2), μ)` is zero. -/
theorem orthogonal_range_linkL2 (μ : Measure SU2) [IsProbabilityMeasure μ] :
    (LinearMap.range (linkL2 μ))ᗮ = ⊥ :=
  Submodule.topologicalClosure_eq_top_iff.1 (topologicalClosure_range_linkL2 μ)

end SU2Irreps

end LGT

end
