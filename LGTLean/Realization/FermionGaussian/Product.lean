/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockProduct
import LGTLean.Realization.FermionGaussian.Classification

/-!
# The covariance matrix of a product of Gaussian vectors

For a vector `v` of the modes `m ⊕ k` the Majorana covariance matrix, with the Majorana operators of
the modes of `m` before those of `k`, has the block form `[[M_A, M_B], [-M_Bᵀ, M_D]]`
(`LGT.FermionFock.covSplit`). For the product `x ⊠ y` of a vector `x` with a Gaussian vector `y` it
is the direct sum `Γ_x ⊕ Γ_y` (`LGT.FermionFock.covSplit_prodVec`), and the product of two Gaussian
vectors is Gaussian (`LGT.FermionFock.IsGaussian.prodVec`).

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 435–443 (the covariance matrix of a
Gaussian product state is a direct sum) and 456–465 (the block form).

## Main definitions

* `LGT.FermionFock.modeSplit` — the order of the Majorana operators.
* `LGT.FermionFock.covSplit` — the Majorana covariance matrix in that order.

## Main results

* `LGT.FermionFock.covSplit_prodVec`, `LGT.FermionFock.IsGaussian.prodVec`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {m k n : Type*}

variable (m k) in
/-- **The Majorana operators of the modes of `m` before those of `k`**: the relabelling
`(m ⊕ m) ⊕ (k ⊕ k) ≃ (m ⊕ k) ⊕ (m ⊕ k)`. -/
def modeSplit : (m ⊕ m) ⊕ (k ⊕ k) ≃ (m ⊕ k) ⊕ (m ⊕ k) :=
  Equiv.sumSumSumComm m m k k

variable [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-- **The Majorana covariance matrix with the modes of `m` before those of `k`**. Its blocks are the
matrices `M_A`, `M_B`, `-M_Bᵀ`, `M_D` of arXiv:1710.11013, lines 456–465. -/
def covSplit (v : Fock (m ⊕ k)) : Matrix ((m ⊕ m) ⊕ (k ⊕ k)) ((m ⊕ m) ⊕ (k ⊕ k)) ℂ :=
  (covMajorana v).submatrix (modeSplit m k) (modeSplit m k)

theorem covSplit_transpose (v : Fock (m ⊕ k)) : (covSplit v)ᵀ = -covSplit v := by
  rw [covSplit, transpose_submatrix, covMajorana_transpose]
  rfl

theorem star_covSplit_apply (v : Fock (m ⊕ k)) (A B : (m ⊕ m) ⊕ (k ⊕ k)) :
    star (covSplit v A B) = covSplit v A B :=
  star_covMajorana_apply v _ _

/-- **The block form** `[[M_A, M_B], [-M_Bᵀ, M_D]]`. Source: arXiv:1710.11013, lines 456–465. -/
theorem covSplit_eq_fromBlocks (v : Fock (m ⊕ k)) :
    covSplit v = fromBlocks (covSplit v).toBlocks₁₁ (covSplit v).toBlocks₁₂
      (-(covSplit v).toBlocks₁₂ᵀ) (covSplit v).toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks (covSplit v)]
  congr 1
  ext A B
  have h := congrFun (congrFun (covSplit_transpose v) (Sum.inr A)) (Sum.inl B)
  simp only [transpose_apply, Matrix.neg_apply] at h
  simp only [toBlocks₂₁, toBlocks₁₂, of_apply, transpose_apply, Matrix.neg_apply, h, neg_neg]

theorem IsGaussian.covSplit_mul_self {v : Fock (m ⊕ k)} (hv : IsGaussian v) :
    covSplit v * covSplit v = -1 := by
  rw [covSplit, submatrix_mul_equiv, hv.covMajorana_mul_self, submatrix_neg, Pi.neg_apply,
    Pi.neg_apply, submatrix_one_equiv]

/-! ### The Majorana operators on a product -/

omit [Fintype m] [Fintype k] in
/-- The Majorana operators of the first set of modes act on the first factor. -/
theorem majoranaMode_inl_prodVec [Finite m] [Finite k] (A : m ⊕ m) (x : Fock m) (y : Fock k) :
    majoranaMode (modeSplit m k (Sum.inl A)) (prodVec x y) = prodVec (majoranaMode A x) y := by
  rcases A with a | a
  · change (c (Sum.inl a) + cdag (Sum.inl a) : Module.End ℂ (Fock (m ⊕ k))) (prodVec x y) =
      prodVec ((c a + cdag a) x) y
    simp only [LinearMap.add_apply, c_inl_prodVec, cdag_inl_prodVec, map_add]
  · change (Complex.I • (c (Sum.inl a) - cdag (Sum.inl a)) : Module.End ℂ (Fock (m ⊕ k)))
        (prodVec x y) =
      prodVec ((Complex.I • (c a - cdag a)) x) y
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, c_inl_prodVec, cdag_inl_prodVec, map_sub,
      map_smul]

omit [Fintype m] [Fintype k] in
/-- The Majorana operators of the second set of modes act on the second factor, after the parity of
the first. -/
theorem majoranaMode_inr_prodVec [Finite m] [Finite k] (B : k ⊕ k) (x : Fock m) (y : Fock k) :
    majoranaMode (modeSplit m k (Sum.inr B)) (prodVec x y) =
      prodVec (parity x) (majoranaMode B y) := by
  rcases B with b | b
  · change (c (Sum.inr b) + cdag (Sum.inr b) : Module.End ℂ (Fock (m ⊕ k))) (prodVec x y) =
      prodVec (parity x) ((c b + cdag b) y)
    simp only [LinearMap.add_apply, c_inr_prodVec, cdag_inr_prodVec, map_add]
  · change (Complex.I • (c (Sum.inr b) - cdag (Sum.inr b)) : Module.End ℂ (Fock (m ⊕ k)))
        (prodVec x y) =
      prodVec (parity x) ((Complex.I • (c b - cdag b)) y)
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, c_inr_prodVec, cdag_inr_prodVec, map_sub,
      map_smul]

/-- `⟨γ_A v, γ_B v⟩ / ⟨v, v⟩ = δ_{AB} - i Γ_{AB}`. -/
theorem fockInner_majoranaMode_div {v : Fock n} (hv : v ≠ 0) (A B : n ⊕ n) :
    fockInner n (majoranaMode A v) (majoranaMode B v) / fockInner n v v =
      (1 - Complex.I • covMajorana v) A B := by
  rw [← expect_majoranaMode_mul hv, expect_apply, fockInner_majoranaMode_left]
  rfl

omit [Fintype n] in
/-- The Majorana operators anticommute with the parity. -/
theorem majoranaMode_parity (A : n ⊕ n) (v : Fock n) :
    majoranaMode A (parity v) = -parity (majoranaMode A v) := by
  rcases A with a | a
  · change (c a + cdag a) (parity v) = -parity ((c a + cdag a) v)
    simp only [LinearMap.add_apply, c_parity, cdag_parity, map_add, neg_add]
  · change (Complex.I • (c a - cdag a)) (parity v) = -parity ((Complex.I • (c a - cdag a)) v)
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, c_parity, cdag_parity, map_sub, map_smul]
    module

/-- The expectation value of a Majorana operator in a Gaussian vector vanishes. -/
theorem IsGaussian.fockInner_majoranaMode {v : Fock n} (hv : IsGaussian v) (A : n ⊕ n) :
    fockInner n v (majoranaMode A v) = 0 := by
  have h := fockInner_parity_left v (majoranaMode A v)
  rw [← neg_neg (parity (majoranaMode A v)), ← majoranaMode_parity, map_neg] at h
  rcases hv.parity_eq_or with hp | hp <;>
    simp only [hp, map_neg, LinearMap.neg_apply, neg_neg] at h
  · exact self_eq_neg.mp h
  · exact neg_eq_self.mp h

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
theorem prodVec_ne_zero [Finite m] [Finite k] {x : Fock m} {y : Fock k} (hx : x ≠ 0) (hy : y ≠ 0) :
    prodVec x y ≠ 0 := fun h ↦ by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite k
  have h1 := fockInner_prodVec x x y y
  rw [h, map_zero] at h1
  exact mul_ne_zero (fockInner_self_ne_zero hx) (fockInner_self_ne_zero hy) h1.symm

/-- **The covariance matrix of a product is the direct sum** `Γ_x ⊕ Γ_y`. Source:
arXiv:1710.11013, lines 439–442. -/
theorem covSplit_prodVec {x : Fock m} {y : Fock k} (hx : x ≠ 0) (hy : IsGaussian y) :
    covSplit (prodVec x y) = fromBlocks (covMajorana x) 0 0 (covMajorana y) := by
  have hxy := prodVec_ne_zero hx hy.ne_zero
  have hx1 := fockInner_self_ne_zero hx
  have hy1 := fockInner_self_ne_zero hy.ne_zero
  have hP : fockInner m (parity x) (parity x) = fockInner m x x := by
    rw [fockInner_parity_left]
    exact congrArg _ (LinearMap.congr_fun parity_mul_self x)
  have h0 : ∀ B, fockInner k (majoranaMode B y) y = 0 := fun B ↦ by
    rw [fockInner_majoranaMode_left, hy.fockInner_majoranaMode]
  have h : (1 : Matrix ((m ⊕ m) ⊕ (k ⊕ k)) _ ℂ) - Complex.I • covSplit (prodVec x y) =
      1 - Complex.I • fromBlocks (covMajorana x) 0 0 (covMajorana y) := by
    ext A B
    have h1 := fockInner_majoranaMode_div hxy (modeSplit m k A) (modeSplit m k B)
    have h2 : (1 - Complex.I • covMajorana (prodVec x y)) (modeSplit m k A) (modeSplit m k B) =
        (1 - Complex.I • covSplit (prodVec x y)) A B := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, covSplit, submatrix_apply, Matrix.one_apply,
        (modeSplit m k).injective.eq_iff]
    rw [← h2, ← h1, fockInner_prodVec]
    rcases A with A | A <;> rcases B with B | B
    · rw [majoranaMode_inl_prodVec, majoranaMode_inl_prodVec, fockInner_prodVec,
        mul_div_mul_right _ _ hy1, fockInner_majoranaMode_div hx]
      simp [Matrix.one_apply]
    · rw [majoranaMode_inl_prodVec, majoranaMode_inr_prodVec, fockInner_prodVec,
        hy.fockInner_majoranaMode]
      simp
    · rw [majoranaMode_inr_prodVec, majoranaMode_inl_prodVec, fockInner_prodVec, h0]
      simp
    · rw [majoranaMode_inr_prodVec, majoranaMode_inr_prodVec, fockInner_prodVec, hP,
        mul_div_mul_left _ _ hx1, fockInner_majoranaMode_div hy.ne_zero]
      simp [Matrix.one_apply]
  exact smul_right_injective _ Complex.I_ne_zero (sub_right_inj.mp h)

theorem isGaussian_iff_covSplit {v : Fock (m ⊕ k)} (hv : v ≠ 0) :
    IsGaussian v ↔ covSplit v * covSplit v = -1 := by
  refine ⟨fun h ↦ h.covSplit_mul_self, fun h ↦ (isGaussian_iff_covMajorana hv).mpr ?_⟩
  rw [covSplit, submatrix_mul_equiv] at h
  have h1 := congrArg (fun M ↦ M.submatrix (modeSplit m k).symm (modeSplit m k).symm) h
  simpa [submatrix_submatrix, submatrix_neg] using h1

/-- **The product of two Gaussian vectors is Gaussian.** -/
theorem IsGaussian.prodVec {x : Fock m} {y : Fock k} (hx : IsGaussian x) (hy : IsGaussian y) :
    IsGaussian (prodVec x y) := by
  rw [isGaussian_iff_covSplit (prodVec_ne_zero hx.ne_zero hy.ne_zero),
    covSplit_prodVec hx.ne_zero hy, fromBlocks_multiply, hx.covMajorana_mul_self,
    hy.covMajorana_mul_self, ← fromBlocks_one (l := m ⊕ m) (m := k ⊕ k), fromBlocks_neg]
  simp

end FermionFock

end LGT
