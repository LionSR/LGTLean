/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.GaussianNorm
import LGTLean.Realization.FermionGaussian.GaussianState
import LGTLean.Realization.FermionGaussian.Product
import Mathlib.Data.Matrix.Block

/-!
# Covariance matrices of pairing states: explicit form, direct sums, changes of modes

* **Explicit form** (`LGT.FermionFock.corr_gaussianState`). For the pairing state
  `exp(Σ T_{ij} c†_i c†_j) |Ω⟩` with `A = T - Tᵀ` and `N = (1 + A A†)⁻¹`, the matrix of two-point
  functions `⟨X_A X_B†⟩`, `X = (c†, c)`, is `[[A† N A, -A† N], [-N A, N]]`.
* **Direct sums** (`LGT.FermionFock.covMajorana_gaussianState_blockDiagonal`). If the modes are
  divided into sets and `T` is block diagonal, the covariance matrix of the pairing state is the
  direct sum of those of the blocks, and its norm squared is the product of theirs
  (`LGT.FermionFock.fockInner_gaussianState_blockDiagonal`).
* **Changes of modes** (`LGT.FermionFock.covMajorana_secondQ`). A unitary change of modes `U` acts
  on the Majorana covariance matrix by the orthogonal matrix `O(U) = [[Re U, Im U], [-Im U, Re U]]`.

This file mentions no gauge theory; it belongs in QICLean with the Fock space.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appd`, lines 435–443 (the direct
sum) and lines 475–502 (the orthogonal transformations); Zohar, Burrello, Wahl and Cirac,
arXiv:1507.08837, `U1PEPS.tex`, lines 2065–2078 and 2162–2181.

## Main definitions

* `LGT.FermionFock.sigmaModes` — the Majorana operators of a union of sets of modes, set by set.
* `LGT.FermionFock.majoranaRotation` — the orthogonal matrix of a change of modes.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The explicit form -/

/-- **The two-point functions of a pairing state**: with `A = T - Tᵀ` and `N = (1 + A A†)⁻¹`,
`⟨c_k c†_l⟩ = N_{kl}`, `⟨c_k c_l⟩ = -(N A)_{kl}` and `⟨c†_k c_l⟩ = (A† N A)_{kl}`. -/
theorem corr_gaussianState (T : Matrix n n ℂ) :
    corr (gaussianState T) =
      fromBlocks ((T - Tᵀ)ᴴ * (1 + (T - Tᵀ) * (T - Tᵀ)ᴴ)⁻¹ * (T - Tᵀ))
        (-((T - Tᵀ)ᴴ * (1 + (T - Tᵀ) * (T - Tᵀ)ᴴ)⁻¹))
        (-((1 + (T - Tᵀ) * (T - Tᵀ)ᴴ)⁻¹ * (T - Tᵀ))) (1 + (T - Tᵀ) * (T - Tᵀ)ᴴ)⁻¹ := by
  set A := T - Tᵀ with hA
  have hAT : ∀ k j, A k j = -A j k := fun k j ↦ by simp [A]
  set v := gaussianState T
  have hv : v ≠ 0 := gaussianState_ne_zero T
  have hc : ∀ k, c k v = ∑ j, A k j • cdag j v := c_gaussianState T
  set C := corr v
  have hker : ∀ B k, C B (Sum.inl k) = -∑ j, C B (Sum.inr j) * A j k := fun B k ↦ by
    have h := congrFun ((corr_mulVec_eq_zero_iff hv (graphAnnihilator A k)).mpr (by
      rw [← field_apply_apply, field_graphAnnihilator, hc, sub_self])) B
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
    simp only [graphAnnihilator, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    congr 1
    · simp [C, Pi.single_apply]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hAT j k, Pi.neg_apply]
  have himg : ∀ B k, C B (Sum.inr k) - ∑ j, C B (Sum.inl j) * star (A k j) =
      (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) B (Sum.inr k) - Sum.elim (fun j ↦ star (A k j)) 0 B :=
    fun B k ↦ by
    have h := congrFun ((one_sub_corr_mulVec_eq_zero_iff hv
      (Sum.elim (fun j ↦ -star (A k j)) (Pi.single k 1))).mpr (by
        rw [Fintype.sum_sum_type]
        simp [hc, Pi.single_apply, apply_ite star])) B
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [sub_eq_neg_add, ← h]
    rcases B with B | B <;> simp [Matrix.one_apply, Pi.single_apply]
  have h21 : C.toBlocks₂₁ = -(C.toBlocks₂₂ * A) := by
    ext i k
    simpa [Matrix.mul_apply, toBlocks₂₁, toBlocks₂₂] using hker (Sum.inr i) k
  have h11 : C.toBlocks₁₁ = -(C.toBlocks₁₂ * A) := by
    ext i k
    simpa [Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂] using hker (Sum.inl i) k
  have h22 : C.toBlocks₂₂ * (1 + A * Aᴴ) = 1 := by
    have h : C.toBlocks₂₂ - C.toBlocks₂₁ * Aᴴ = 1 := by
      ext i k
      simpa [Matrix.mul_apply, Matrix.one_apply, toBlocks₂₁, toBlocks₂₂] using himg (Sum.inr i) k
    rw [h21] at h
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← h, Matrix.neg_mul, sub_neg_eq_add]
  have hN : C.toBlocks₂₂ = (1 + A * Aᴴ)⁻¹ := (inv_eq_left_inv h22).symm
  have hH : Cᴴ = C := corr_conjTranspose v
  have h22H : C.toBlocks₂₂ᴴ = C.toBlocks₂₂ := by
    ext i j
    exact congrFun (congrFun hH (Sum.inr i)) (Sum.inr j)
  have h12 : C.toBlocks₁₂ = -(Aᴴ * C.toBlocks₂₂) := by
    have : C.toBlocks₁₂ = C.toBlocks₂₁ᴴ := by
      ext i j
      exact (congrFun (congrFun hH (Sum.inl i)) (Sum.inr j)).symm
    rw [this, h21, conjTranspose_neg, conjTranspose_mul, h22H]
  rw [← fromBlocks_toBlocks C, h11, h12, h21, hN, Matrix.neg_mul, neg_neg]

/-! ### Direct sums -/

section DirectSum

variable {β : Type*} [Fintype β] [DecidableEq β] {m : β → Type*} [∀ x, Fintype (m x)]
  [∀ x, DecidableEq (m x)]

omit [Fintype n] [∀ x, DecidableEq (m x)] in
/-- A sum of matrices of disjoint sets of modes is the block-diagonal matrix. -/
theorem sum_submatrix_one_mul_mul [Finite n] (σ : (Σ x, m x) ≃ n)
    (T : ∀ x, Matrix (m x) (m x) ℂ) :
    ∑ x, (1 : Matrix n n ℂ).submatrix id (fun i ↦ σ ⟨x, i⟩) * T x *
        ((1 : Matrix n n ℂ).submatrix id fun i ↦ σ ⟨x, i⟩)ᵀ =
      (blockDiagonal' T).submatrix σ.symm σ.symm := by
  classical
  have := Fintype.ofFinite n
  ext i j
  obtain ⟨⟨y, i⟩, rfl⟩ := σ.surjective i
  obtain ⟨⟨z, j⟩, rfl⟩ := σ.surjective j
  rw [Matrix.sum_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [extend_apply, σ.injective.eq_iff]
  by_cases hyz : y = z
  · subst hyz
    rw [blockDiagonal'_apply_eq, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single i, Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
    · intro x _ hx
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ ?_
      exact hx (congrArg Sigma.fst h.1).symm
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ hyz]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
      ite_eq_right fun h ↦ ?_
    exact hyz ((congrArg Sigma.fst h.1).trans (congrArg Sigma.fst h.2).symm)

omit [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] [∀ x, Fintype (m x)]
  [∀ x, DecidableEq (m x)] in
/-- **The Majorana operators of a union of sets of modes**, set by set. -/
def sigmaModes (σ : (Σ x, m x) ≃ n) : (Σ x, m x ⊕ m x) ≃ n ⊕ n :=
  (Equiv.sigmaSumDistrib m m).trans (σ.sumCongr σ)

omit [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] [∀ x, Fintype (m x)]
  [∀ x, DecidableEq (m x)] in
@[simp]
theorem sigmaModes_inl (σ : (Σ x, m x) ≃ n) (x : β) (i : m x) :
    sigmaModes σ ⟨x, Sum.inl i⟩ = Sum.inl (σ ⟨x, i⟩) :=
  rfl

omit [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] [∀ x, Fintype (m x)]
  [∀ x, DecidableEq (m x)] in
@[simp]
theorem sigmaModes_inr (σ : (Σ x, m x) ≃ n) (x : β) (i : m x) :
    sigmaModes σ ⟨x, Sum.inr i⟩ = Sum.inr (σ ⟨x, i⟩) :=
  rfl

omit [Fintype β] in
/-- **The two-point functions of a pairing state with a block-diagonal matrix** are the direct sum
of those of the blocks. -/
theorem corr_gaussianState_blockDiagonal [Finite β] (σ : (Σ x, m x) ≃ n)
    (T : ∀ x, Matrix (m x) (m x) ℂ) :
    (corr (gaussianState ((blockDiagonal' T).submatrix σ.symm σ.symm))).submatrix (sigmaModes σ)
        (sigmaModes σ) = blockDiagonal' fun x ↦ corr (gaussianState (T x)) := by
  have := Fintype.ofFinite β
  set A : ∀ x, Matrix (m x) (m x) ℂ := fun x ↦ T x - (T x)ᵀ with hAdef
  set N : ∀ x, Matrix (m x) (m x) ℂ := fun x ↦ (1 + A x * (A x)ᴴ)⁻¹ with hNdef
  have hdet : ∀ x, IsUnit (1 + A x * (A x)ᴴ).det := fun x ↦ by
    have h0 : (1 + A x * (A x)ᴴ).PosDef :=
      PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose (A x))
    exact h0.isUnit.map detMonoidHom
  have hsub : ∀ X Y : Matrix (Σ x, m x) (Σ x, m x) ℂ, (X - Y).submatrix σ.symm σ.symm =
      X.submatrix σ.symm σ.symm - Y.submatrix σ.symm σ.symm := fun _ _ ↦ rfl
  have hadd : ∀ X Y : Matrix (Σ x, m x) (Σ x, m x) ℂ, (X + Y).submatrix σ.symm σ.symm =
      X.submatrix σ.symm σ.symm + Y.submatrix σ.symm σ.symm := fun _ _ ↦ rfl
  have hA : (blockDiagonal' T).submatrix σ.symm σ.symm -
      ((blockDiagonal' T).submatrix σ.symm σ.symm)ᵀ =
      (blockDiagonal' A).submatrix σ.symm σ.symm := by
    rw [transpose_submatrix, blockDiagonal'_transpose, ← hsub, ← blockDiagonal'_sub]
    rfl
  have hN : (1 + (blockDiagonal' A).submatrix σ.symm σ.symm *
      ((blockDiagonal' A).submatrix σ.symm σ.symm)ᴴ)⁻¹ =
      (blockDiagonal' N).submatrix σ.symm σ.symm := by
    refine inv_eq_right_inv ?_
    rw [conjTranspose_submatrix, submatrix_mul_equiv, blockDiagonal'_conjTranspose,
      ← blockDiagonal'_mul, ← submatrix_one_equiv σ.symm, ← hadd, submatrix_mul_equiv,
      ← blockDiagonal'_one, ← blockDiagonal'_add, ← blockDiagonal'_mul]
    congr 2
    funext x
    exact mul_nonsing_inv _ (hdet x)
  rw [corr_gaussianState, hA, hN, conjTranspose_submatrix, blockDiagonal'_conjTranspose,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hxy : x = y
  · subst hxy
    rw [blockDiagonal'_apply_eq, corr_gaussianState]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [A, N, -blockDiagonal'_mul]
  · rw [blockDiagonal'_apply_ne _ _ _ hxy]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blockDiagonal'_apply_ne _ _ _ hxy, -blockDiagonal'_mul]

omit [Fintype β] in
/-- **The covariance matrix of a pairing state without pairs between different sets of modes is
the direct sum of those of the sets**, `M = ⨁_x M(x)`. Source: arXiv:1710.11013, lines 439–443. -/
theorem covMajorana_gaussianState_blockDiagonal [Finite β] (σ : (Σ x, m x) ≃ n)
    (T : ∀ x, Matrix (m x) (m x) ℂ) :
    (covMajorana (gaussianState ((blockDiagonal' T).submatrix σ.symm σ.symm))).submatrix
        (sigmaModes σ) (sigmaModes σ) =
      blockDiagonal' fun x ↦ covMajorana (gaussianState (T x)) := by
  have := Fintype.ofFinite β
  have hS : (majoranaChange n).submatrix (sigmaModes σ) (sigmaModes σ) =
      blockDiagonal' fun x ↦ majoranaChange (m x) := by
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases hxy : x = y
    · subst hxy
      rw [blockDiagonal'_apply_eq]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [majoranaChange, Matrix.one_apply]
    · have hne : ∀ (i : m x) (j : m y), (⟨x, i⟩ : Σ x, m x) ≠ ⟨y, j⟩ :=
        fun i j h ↦ hxy (congrArg Sigma.fst h)
      rw [blockDiagonal'_apply_ne _ _ _ hxy]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [majoranaChange, hxy]
  have hC : ∀ X : Matrix (n ⊕ n) (n ⊕ n) ℂ, (Complex.I • (X - (1 / 2 : ℂ) • 1)).submatrix
      (sigmaModes σ) (sigmaModes σ) = Complex.I • (X.submatrix (sigmaModes σ) (sigmaModes σ) -
        (1 / 2 : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ).submatrix (sigmaModes σ) (sigmaModes σ)) :=
    fun _ ↦ rfl
  have h1 : ∀ x, covMajorana (gaussianState (T x)) = majoranaChange (m x) *
      (Complex.I • (corr (gaussianState (T x)) - (1 / 2 : ℂ) • 1)) * (majoranaChange (m x))ᴴ :=
    fun x ↦ by
      rw [covMajorana_eq (gaussianState_ne_zero _), covDirac_eq_corr (gaussianState_ne_zero _)]
  rw [covMajorana_eq (gaussianState_ne_zero _), covDirac_eq_corr (gaussianState_ne_zero _),
    ← submatrix_mul_equiv _ _ _ (sigmaModes σ), ← submatrix_mul_equiv _ _ _ (sigmaModes σ),
    ← conjTranspose_submatrix, hS, hC, corr_gaussianState_blockDiagonal, submatrix_one_equiv,
    blockDiagonal'_conjTranspose, ← blockDiagonal'_one,
    ← blockDiagonal'_smul, ← blockDiagonal'_sub, ← blockDiagonal'_smul, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  congr 1
  funext x
  rw [h1]
  rfl

/-- The determinant of a block-diagonal matrix is the product of those of the blocks. -/
private theorem det_blockDiagonal'_eq_prod
    (M : ∀ x, Matrix (m x) (m x) ℂ) : (blockDiagonal' M).det = ∏ x, (M x).det := by
  let : LinearOrder β := LinearOrder.lift' (Fintype.equivFin β) (Fintype.equivFin β).injective
  have h : BlockTriangular (blockDiagonal' M) Sigma.fst := fun ⟨i, i'⟩ ⟨j, j'⟩ h ↦
    blockDiagonal'_apply_ne _ _ _ fun h' ↦ ne_of_lt h h'.symm
  rw [show (blockDiagonal' M).det = _ from by convert h.det_fintype]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype x).symm]
  congr 1
  ext i j
  exact blockDiagonal'_apply_eq M x i j

/-- **The norm squared of a pairing state without pairs between different sets of modes** is the
product of those of the sets. -/
theorem fockInner_gaussianState_blockDiagonal (σ : (Σ x, m x) ≃ n)
    (T : ∀ x, Matrix (m x) (m x) ℂ) :
    fockInner n (gaussianState ((blockDiagonal' T).submatrix σ.symm σ.symm))
        (gaussianState ((blockDiagonal' T).submatrix σ.symm σ.symm)) =
      ∏ x, fockInner (m x) (gaussianState (T x)) (gaussianState (T x)) := by
  have hsq : ∀ z w : ℂ, 0 ≤ z → 0 ≤ w → z ^ 2 = w ^ 2 → z = w := fun z w hz hw h ↦ by
    rw [eq_ofReal_sqrt_re_sq hz, h, ← eq_ofReal_sqrt_re_sq hw]
  refine hsq _ _ (fockInner_self_nonneg _)
    (Finset.prod_nonneg fun x _ ↦ fockInner_self_nonneg _) ?_
  rw [fockInner_gaussianState_sq, ← Finset.prod_pow]
  simp only [fockInner_gaussianState_sq]
  have hsub : ∀ X Y : Matrix (Σ x, m x) (Σ x, m x) ℂ, X.submatrix σ.symm σ.symm -
      Y.submatrix σ.symm σ.symm = (X - Y).submatrix σ.symm σ.symm := fun _ _ ↦ rfl
  have hadd : ∀ X Y : Matrix (Σ x, m x) (Σ x, m x) ℂ, X.submatrix σ.symm σ.symm +
      Y.submatrix σ.symm σ.symm = (X + Y).submatrix σ.symm σ.symm := fun _ _ ↦ rfl
  rw [transpose_submatrix, hsub, blockDiagonal'_transpose, ← blockDiagonal'_sub,
    conjTranspose_submatrix, submatrix_mul_equiv, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, ← submatrix_one_equiv σ.symm, hadd, det_submatrix_equiv_self,
    ← blockDiagonal'_one, ← blockDiagonal'_add, det_blockDiagonal'_eq_prod]
  rfl

end DirectSum

/-! ### Changes of modes -/

/-- **The matrix `O(U) = [[Re U, Im U], [-Im U, Re U]]`** by which a change of modes acts on the
Majorana operators. It is real, and orthogonal for unitary `U`. Source: arXiv:1710.11013,
lines 501–503. -/
def majoranaRotation (U : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (U.map fun z ↦ (z.re : ℂ)) (U.map fun z ↦ (z.im : ℂ))
    (-U.map fun z ↦ (z.im : ℂ)) (U.map fun z ↦ (z.re : ℂ))

theorem two_smul_majoranaRotation (U : Matrix n n ℂ) :
    (2 : ℂ) • majoranaRotation U =
      majoranaChange n * fromBlocks (U.map star) 0 0 U * (majoranaChange n)ᴴ := by
  have hre : ∀ z : ℂ, 2 * (z.re : ℂ) = star z + z := fun z ↦ by
    rw [add_comm]
    exact (Complex.add_conj z).symm.trans (by rfl) |>.symm ▸ by push_cast; ring
  have him : ∀ z : ℂ, 2 * (z.im : ℂ) = Complex.I * (star z - z) := fun z ↦ by
    apply Complex.ext
    · simp
      ring
    · simp
  rw [majoranaRotation, majoranaChange, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul]
  congr 1
  · ext i j
    simp [hre]
  · ext i j
    simp [him]
    ring
  · ext i j
    simp [him]
    ring
  · ext i j
    simp [hre, ← mul_assoc]

omit [Fintype n] [DecidableEq n] in
theorem majoranaRotation_conjTranspose (U : Matrix n n ℂ) :
    (majoranaRotation U)ᴴ = (majoranaRotation U)ᵀ := by
  rw [majoranaRotation, fromBlocks_conjTranspose, fromBlocks_transpose]
  congr 1 <;>
  · ext i j
    simp

/-- **`O(U)` is orthogonal** for unitary `U`. -/
theorem majoranaRotation_mul_transpose {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) :
    majoranaRotation U * (majoranaRotation U)ᵀ = 1 := by
  have h4 : (4 : ℂ) • (majoranaRotation U * (majoranaRotation U)ᴴ) = (4 : ℂ) • 1 := by
    have hU' : U.map star * (U.map star)ᴴ = 1 := by
      have := congrArg (fun X ↦ X.map (star : ℂ → ℂ)) hU
      rw [show U.map star * (U.map star)ᴴ = (U * Uᴴ).map star from by
        ext i j; simp [Matrix.mul_apply]]
      simpa using this
    calc (4 : ℂ) • (majoranaRotation U * (majoranaRotation U)ᴴ)
        = ((2 : ℂ) • majoranaRotation U) * ((2 : ℂ) • majoranaRotation U)ᴴ := by
          rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          norm_num
      _ = majoranaChange n * fromBlocks (U.map star) 0 0 U *
            ((majoranaChange n)ᴴ * majoranaChange n) *
            (fromBlocks (U.map star) 0 0 U)ᴴ * (majoranaChange n)ᴴ := by
          rw [two_smul_majoranaRotation]
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (4 : ℂ) • 1 := by
          rw [majoranaChange_conjTranspose_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.smul_mul, Matrix.mul_assoc (majoranaChange n), fromBlocks_conjTranspose,
            fromBlocks_multiply]
          simp only [hU, hU', conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
            zero_add, fromBlocks_one, Matrix.mul_one, majoranaChange_mul_conjTranspose, smul_smul]
          norm_num
  rw [← majoranaRotation_conjTranspose]
  exact smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- **A unitary change of modes acts on the Majorana covariance matrix by an orthogonal matrix**,
`Γ ↦ O(U) Γ O(U)ᵀ`. Source: arXiv:1710.11013, lines 494–503. -/
theorem covMajorana_secondQ {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) {v : Fock n} (hv : v ≠ 0) :
    covMajorana (secondQ U v) = majoranaRotation U * covMajorana v * (majoranaRotation U)ᵀ := by
  have h : ((2 : ℂ) • majoranaRotation U) * covMajorana v * ((2 : ℂ) • majoranaRotation U)ᴴ =
      (4 : ℂ) • (majoranaRotation U * covMajorana v * (majoranaRotation U)ᵀ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      majoranaRotation_conjTranspose]
    norm_num
  rw [covMajorana_eq (secondQ_ne_zero hU hv), covDirac_secondQ hU hv, covDirac_eq_covMajorana hv]
  refine smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) ?_
  change (4 : ℂ) • _ = (4 : ℂ) • _
  rw [← h, two_smul_majoranaRotation]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  norm_num

section Split

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- **A unitary change of the modes within each of two sets** acts on the blocks of the
covariance matrix. Source: arXiv:1710.11013, lines 494–503. -/
theorem covSplit_secondQ {U : Matrix k k ℂ} {W : Matrix l l ℂ} (hU : U * Uᴴ = 1)
    (hW : W * Wᴴ = 1) {v : Fock (k ⊕ l)} (hv : v ≠ 0) :
    covSplit (secondQ (fromBlocks U 0 0 W) v) =
      fromBlocks (majoranaRotation U) 0 0 (majoranaRotation W) * covSplit v *
        (fromBlocks (majoranaRotation U) 0 0 (majoranaRotation W))ᵀ := by
  have hUW : fromBlocks U 0 0 W * (fromBlocks U 0 0 W)ᴴ = 1 := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hU, hW]
  have hO : (majoranaRotation (fromBlocks U 0 0 W)).submatrix (modeSplit k l) (modeSplit k l) =
      fromBlocks (majoranaRotation U) 0 0 (majoranaRotation W) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [majoranaRotation, modeSplit]
  rw [covSplit, covMajorana_secondQ hUW hv, ← submatrix_mul_equiv _ _ _ (modeSplit k l),
    ← submatrix_mul_equiv _ _ _ (modeSplit k l), ← transpose_submatrix, hO, covSplit]

end Split

end FermionFock

end LGT

end
