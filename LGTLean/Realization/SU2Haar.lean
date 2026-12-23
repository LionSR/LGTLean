/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Schur
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The Haar measure of `SU(2)` and the orthogonality of the Wigner matrix coefficients

`SU(2)` is a compact topological group (`LGT.SU2Irreps.SU2`), so it carries a left invariant
probability measure, the normalized Haar measure `LGT.SU2Irreps.haarSU2`. The matrix coefficients
of the Wigner matrices are continuous functions on it (`LGT.SU2Irreps.continuous_wigner_apply`)
and satisfy the **Schur orthogonality relations**

`∫ D^j_{ab}(g) conj(D^{j'}_{cd}(g)) dμ(g) = δ_{jj'} δ_{ac} δ_{bd} / (2j + 1)`

for every left invariant probability measure `μ` (`LGT.SU2Irreps.integral_wigner_mul_star_wigner`,
`LGT.SU2Irreps.integral_wigner_mul_star_wigner_of_ne`). This is the "great orthogonality theorem"
behind the normalization `√(dim j)` of the non-Abelian Fourier transform
`⟨g | j m n⟩ = √(dim j) D^j_{mn}(g)` of arXiv:1409.3085v2 (equation `Fourier`, lines 92–98) and
arXiv:1511.08426 (equation `FTrans`, lines 188–193; for `SU(2)` with Euler angles, line 232).

## Proof

For fixed `b, d` the matrix `A_{ac} = ∫ D^j_{ab}(g) conj(D^{j'}_{cd}(g)) dμ`, that is
`A = ∫ D^j(g) E_{bd} D^{j'}(g)† dμ`, intertwines `D^j` and `D^{j'}` by left invariance of `μ` and
unitarity of the Wigner matrices (`LGT.SU2Irreps.wigner_mul_orthoMatrix`). By Schur's lemma
(`LGTLean/Realization/SU2Schur.lean`) it vanishes for `j ≠ j'` and is a scalar `λ_{bd}` for
`j = j'`; the trace `Σ_a A_{aa} = ∫ (D^j(g)† D^j(g))_{db} dμ = δ_{bd}` gives
`λ_{bd} = δ_{bd} / (2j + 1)`.

The topological and measure-theoretic statements about `SU(2)` (compactness, the topological
group structure) mention no gauge theory and belong in Mathlib or QICLean; the orthogonality
relations move to QICLean with `LGT.SU2Irreps` (`docs/paper-gaps/su2_monomial_coupling.tex`).

## Main definitions

* `LGT.SU2Irreps.wignerHom` — `g ↦ D^j(g)` as a homomorphism on `SU(2)`.
* `LGT.SU2Irreps.haarSU2` — the normalized Haar measure of `SU(2)`.

## Main results

* `LGT.SU2Irreps.instCompactSpaceSU2`, `LGT.SU2Irreps.instIsTopologicalGroupSU2`.
* `LGT.SU2Irreps.continuous_wigner_apply` — the matrix coefficients are continuous.
* `LGT.SU2Irreps.integral_wigner_mul_star_wigner`,
  `LGT.SU2Irreps.integral_wigner_mul_star_wigner_of_ne` — Schur orthogonality.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–98 and 680–697.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193 and 232.
-/

open Matrix MeasureTheory MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### `SU(2)` as a compact topological group -/

/-- `SU(2)` is a topological group: its inverse is the conjugate transpose. -/
instance instIsTopologicalGroupSU2 : IsTopologicalGroup SU2 where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtypeVal

/-- **`SU(2)` is compact**: a closed set of matrices with entries of modulus at most one. -/
instance instCompactSpaceSU2 : CompactSpace SU2 := by
  have hclosed :
      IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {M | M * star M = 1} ∩ {M | M.det = 1} := by
      ext M
      exact and_congr Matrix.mem_unitaryGroup_iff Iff.rfl
    rw [this]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  have hbdd : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1 :=
    fun M hM i _ j _ ↦ by
      simpa using entry_norm_bound_of_unitary hM.1 i j
  have hcpt : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦
      Set.pi Set.univ fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  exact isCompact_iff_compactSpace.1 (hcpt.of_isClosed_subset hclosed hbdd)

/-- **The normalized Haar measure of `SU(2)`**, the measure `dg` of arXiv:1511.08426, line 185,
normalized to total mass one (the factor `1 / 8π²` of line 232 for the Euler angles). -/
def haarSU2 : Measure SU2 :=
  Measure.haarMeasure ⊤

/-- The normalized Haar measure has total mass one. -/
instance : IsProbabilityMeasure haarSU2 := ⟨by
  have h := Measure.haarMeasure_self (G := SU2) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- The normalized Haar measure is left invariant. -/
instance : haarSU2.IsMulLeftInvariant := by
  unfold haarSU2
  infer_instance

/-! ### Continuity of the matrix coefficients -/

/-- The coefficients of a substituted polynomial depend continuously on the matrix. -/
theorem continuous_coeff_subst (q : Poly) :
    ∀ s, Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ (subst A q).coeff s := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    intro s
    simp only [subst, aeval_C]
    exact continuous_const
  | add p q hp hq =>
    intro s
    simp only [map_add]
    refine ((hp s).add (hq s)).congr fun A ↦ ?_
    simp
  | mul_X p n hp =>
    intro s
    simp only [map_mul, subst_X, Finset.mul_sum, mul_smul_comm, coeff_sum,
      AddMonoidAlgebra.coeff_smul_apply, coeff_mul_X', smul_eq_mul]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    refine (continuous_id.matrix_elem n j).mul ?_
    split_ifs
    · exact hp _
    · exact continuous_const

/-- **The matrix coefficients of the Wigner matrices are continuous.** -/
theorem continuous_wigner_apply (k : ℕ) (a b : Fin (k + 1)) :
    Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ wigner k M a b := by
  simp only [wigner_apply, rep, mat_apply, AlgHom.toLinearMap_apply]
  exact continuous_const.mul ((continuous_coeff_subst _ _).comp continuous_id.matrix_transpose)

/-- The Wigner matrices depend continuously on the matrix. -/
theorem continuous_wigner (k : ℕ) : Continuous (wigner k) :=
  continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_wigner_apply k a b

/-! ### The Wigner representations of `SU(2)` -/

/-- The Wigner matrices form a representation of `SU(2)`. -/
theorem wigner_coe_mul (k : ℕ) (g h : SU2) :
    wigner k ↑(g * h) = wigner k g * wigner k h :=
  wigner_mul k g h

/-- On `SU(2)` the Wigner matrices are unitary: `D^j(g⁻¹) = D^j(g)†`. -/
theorem wigner_coe_inv (k : ℕ) (g : SU2) : wigner k ↑g⁻¹ = (wigner k g)ᴴ := by
  have hU := conjTranspose_wigner_mul_wigner k (Matrix.mem_unitaryGroup_iff'.1 g.property.1)
  calc wigner k ↑g⁻¹ = ((wigner k g)ᴴ * wigner k g) * wigner k ↑g⁻¹ := by
        rw [hU, Matrix.one_mul]
    _ = (wigner k g)ᴴ := by
        rw [Matrix.mul_assoc, ← wigner_coe_mul, mul_inv_cancel, OneMemClass.coe_one, wigner_one,
          Matrix.mul_one]

/-- The Wigner representation `g ↦ D^j(g)` of `SU(2)`, `j = k / 2`. -/
def wignerHom (k : ℕ) : SU2 →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ where
  toFun g := wigner k g
  map_one' := wigner_one k
  map_mul' := wigner_coe_mul k

/-- The Wigner representation of `SU(2)` at `g` is `D^j(g)`. -/
theorem wignerHom_apply (k : ℕ) (g : SU2) : wignerHom k g = wigner k g :=
  rfl

/-- The Wigner representations of `SU(2)` are continuous. -/
theorem continuous_wignerHom (k : ℕ) : Continuous (wignerHom k) :=
  (continuous_wigner k).comp continuous_subtypeVal

/-- The matrix coefficients `g ↦ D^j_{ab}(g)` are continuous functions on `SU(2)`. -/
theorem continuous_wigner_coe_apply (k : ℕ) (a b : Fin (k + 1)) :
    Continuous fun g : SU2 ↦ wigner k g a b :=
  (continuous_wigner_apply k a b).comp continuous_subtypeVal

/-! ### Schur orthogonality -/

variable {μ : Measure SU2} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [μ.IsMulLeftInvariant] in
/-- A continuous function on `SU(2)` is integrable for a probability measure. -/
theorem integrable_of_continuous {f : SU2 → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [μ.IsMulLeftInvariant] in
/-- The products `D^j_{ab}(g) conj(D^{j'}_{cd}(g))` are integrable. -/
theorem integrable_wigner_mul_star_wigner (J K : ℕ) (a b : Fin (J + 1)) (c d : Fin (K + 1)) :
    Integrable (fun g : SU2 ↦ wigner J g a b * star (wigner K g c d)) μ :=
  integrable_of_continuous ((continuous_wigner_coe_apply J a b).mul
    (continuous_star.comp (continuous_wigner_coe_apply K c d)))

variable (μ) in
/-- The matrix of integrals `A_{ac} = ∫ D^j_{ab}(g) conj(D^{j'}_{cd}(g)) dμ(g)`, that is
`∫ D^j(g) E_{bd} D^{j'}(g)† dμ(g)` with the matrix unit `E_{bd}`. -/
def orthoMatrix (J K : ℕ) (b : Fin (J + 1)) (d : Fin (K + 1)) :
    Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ :=
  Matrix.of fun a c ↦ ∫ g, wigner J g a b * star (wigner K g c d) ∂μ

/-- **The averaged matrix intertwines**: `D^j(h) A = A D^{j'}(h)` for every `h ∈ SU(2)`, by left
invariance of `μ` and unitarity of the Wigner matrices. -/
theorem wigner_mul_orthoMatrix (J K : ℕ) (b : Fin (J + 1)) (d : Fin (K + 1)) (h : SU2) :
    wigner J h * orthoMatrix μ J K b d = orthoMatrix μ J K b d * wigner K h := by
  ext a c
  simp only [Matrix.mul_apply, orthoMatrix, of_apply]
  calc ∑ e, wigner J h a e * ∫ g, wigner J g e b * star (wigner K g c d) ∂μ
      = ∑ e, ∫ g, wigner J h a e * (wigner J g e b * star (wigner K g c d)) ∂μ :=
        Finset.sum_congr rfl fun e _ ↦ (integral_const_mul _ _).symm
    _ = ∫ g, ∑ e, wigner J h a e * (wigner J g e b * star (wigner K g c d)) ∂μ :=
        (integral_finsetSum _ fun e _ ↦
          (integrable_wigner_mul_star_wigner J K e b c d).const_mul _).symm
    _ = ∫ g, wigner J ↑(h * g) a b * star (wigner K g c d) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [wigner_coe_mul, Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
    _ = ∫ g, wigner J g a b * star (wigner K ↑(h⁻¹ * g) c d) ∂μ := by
        rw [← integral_mul_left_eq_self (fun g : SU2 ↦ wigner J g a b *
          star (wigner K ((h⁻¹ * g : SU2) : Matrix (Fin 2) (Fin 2) ℂ) c d)) h]
        simp only [inv_mul_cancel_left]
    _ = ∫ g, ∑ e, wigner J g a b * star (wigner K g e d) * wigner K h e c ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [wigner_coe_mul, wigner_coe_inv, Matrix.mul_apply]
        simp only [conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
    _ = ∑ e, ∫ g, wigner J g a b * star (wigner K g e d) * wigner K h e c ∂μ :=
        integral_finsetSum _ fun e _ ↦ (integrable_wigner_mul_star_wigner J K a b e d).mul_const _
    _ = ∑ e, (∫ g, wigner J g a b * star (wigner K g e d) ∂μ) * wigner K h e c :=
        Finset.sum_congr rfl fun e _ ↦ integral_mul_const _ _

/-- **Schur orthogonality, distinct spins**: `∫ D^j_{ab}(g) conj(D^{j'}_{cd}(g)) dμ(g) = 0` for
`j ≠ j'` and every left invariant probability measure `μ` on `SU(2)`. Source: the great
orthogonality theorem quoted at arXiv:1409.3085v2, lines 92–98. -/
theorem integral_wigner_mul_star_wigner_of_ne {J K : ℕ} (hJK : J ≠ K) (a b : Fin (J + 1))
    (c d : Fin (K + 1)) : ∫ g, wigner J g a b * star (wigner K g c d) ∂μ = 0 := by
  have h := eq_zero_of_forall_wigner_mul_eq hJK (wigner_mul_orthoMatrix (μ := μ) J K b d)
  exact congrFun (congrFun h a) c

omit [μ.IsMulLeftInvariant] in
/-- The trace of the averaged matrix: `Σ_a ∫ D^j_{ab}(g) conj(D^j_{ad}(g)) dμ(g) = δ_{bd}`, by
unitarity. -/
theorem sum_orthoMatrix_self (k : ℕ) (b d : Fin (k + 1)) :
    ∑ x, orthoMatrix μ k k b d x x = if b = d then 1 else 0 := by
  simp only [orthoMatrix, of_apply]
  rw [← integral_finsetSum _ fun x _ ↦ integrable_wigner_mul_star_wigner k k x b x d]
  have hpt : ∀ g : SU2, ∑ x, wigner k g x b * star (wigner k g x d) =
      if b = d then 1 else 0 := fun g ↦ by
    have hU := conjTranspose_wigner_mul_wigner k (Matrix.mem_unitaryGroup_iff'.1 g.property.1)
    have := congrFun (congrFun hU d) b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    rw [Finset.sum_congr rfl fun x _ ↦ mul_comm _ _]
    exact this.trans (if_congr eq_comm rfl rfl)
  simp only [hpt]
  split_ifs <;> simp

/-- **Schur orthogonality, equal spins**: `∫ D^j_{ab}(g) conj(D^j_{cd}(g)) dμ(g) =
δ_{ac} δ_{bd} / (2j + 1)` for every left invariant probability measure `μ` on `SU(2)`, in the
doubled labelling `k = 2j`. Source: the great orthogonality theorem quoted at
arXiv:1409.3085v2, lines 92–98, with `|G|` replaced by the total mass one. -/
theorem integral_wigner_mul_star_wigner (k : ℕ) (a b c d : Fin (k + 1)) :
    ∫ g, wigner k g a b * star (wigner k g c d) ∂μ =
      if a = c ∧ b = d then ((k : ℂ) + 1)⁻¹ else 0 := by
  have h := eq_smul_one_of_forall_wigner_mul_eq (wigner_mul_orthoMatrix (μ := μ) k k b d)
  have hentry : ∀ x y, orthoMatrix μ k k b d x y =
      if x = y then orthoMatrix μ k k b d 0 0 else 0 := fun x y ↦ by
    conv_lhs => rw [h]
    simp [Matrix.one_apply]
  have hsum : ∑ x, orthoMatrix μ k k b d x x = ((k : ℂ) + 1) * orthoMatrix μ k k b d 0 0 := by
    rw [Finset.sum_congr rfl fun x _ ↦ (hentry x x).trans
      (ite_eq_left_of_eq_true _ _ (eq_self x)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_orthoMatrix_self] at hsum
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h00 : orthoMatrix μ k k b d 0 0 = if b = d then ((k : ℂ) + 1)⁻¹ else 0 := by
    by_cases hbd : b = d
    · simp only [hbd, ↓reduceIte] at hsum ⊢
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum.symm)
    · simp only [hbd, ↓reduceIte] at hsum ⊢
      exact (mul_eq_zero.1 hsum.symm).resolve_left hk
  have hac := hentry a c
  rw [orthoMatrix, of_apply] at hac
  rw [hac]
  by_cases hac' : a = c
  · simp only [hac', ↓reduceIte, true_and]
    exact h00
  · simp [hac']

end SU2Irreps

end LGT

end
