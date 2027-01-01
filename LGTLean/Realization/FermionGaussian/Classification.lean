/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Gaussian
import LGTLean.Realization.FermionGaussian.Bogoliubov

/-!
# Every pure covariance matrix is that of a Gaussian vector

A Gaussian vector is determined up to a scalar by its covariance matrix
(`LGT.FermionFock.IsGaussian.exists_eq_smul`). Conversely, **every real antisymmetric matrix `Γ`
with `Γ² = -1` is the Majorana covariance matrix of a Gaussian vector**
(`LGT.FermionFock.exists_isGaussian_covMajorana`). Hence the Gaussian vectors up to scalars
correspond one to one to these matrices, and an expression for a covariance matrix can be verified
by exhibiting the annihilators of the state.

The combinations `Σ_A x_A γ_A` of the Majorana operators with `(1 - iΓ) x = 0` form an isotropic
space of dimension `|n|`. They anticommute and square to zero, so they have a common null vector,
and this vector has the covariance matrix `Γ`.

This file also shows that a Gaussian vector is the image of the vacuum under an isometry of the Fock
space that transforms the mode operators `X = (α†, α)` by a unitary matrix, a canonical
transformation (`LGT.FermionFock.IsGaussian.exists_isometry`).

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, line 420 ("Fermionic gaussian states are fully
characterized by their covariance matrix"); Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837,
`U1PEPS.tex`, lines 1960–1965 and, for the transformation into the BCS form, lines 2065–2127.

## Main definitions

* `LGT.FermionFock.majoranaField` — the operator `Σ_A x_A γ_A`.

## Main results

* `LGT.FermionFock.majoranaField_apply_eq_zero_iff` — `Σ_A x_A γ_A v = 0` if and only if
  `(1 - iΓ) x = 0`.
* `LGT.FermionFock.exists_isGaussian_corr`, `LGT.FermionFock.exists_isGaussian_covMajorana`.
* `LGT.FermionFock.IsGaussian.exists_isometry` — a Gaussian vector is the image of the vacuum under
  a canonical transformation.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Combinations of the Majorana operators -/

/-- **The operator `Σ_A x_A γ_A`.** -/
def majoranaField : (n ⊕ n → ℂ) →ₗ[ℂ] Module.End ℂ (Fock n) :=
  Fintype.linearCombination ℂ majoranaMode

theorem majoranaField_apply_apply (x : n ⊕ n → ℂ) (v : Fock n) :
    majoranaField x v = ∑ A, x A • majoranaMode A v := by
  rw [majoranaField, Fintype.linearCombination_apply, LinearMap.sum_apply]
  rfl

/-- The adjoint of `Σ_A x_A γ_A` is `Σ_A x̄_A γ_A`. -/
theorem fockInner_majoranaField_left (x : n ⊕ n → ℂ) (u v : Fock n) :
    fockInner n (majoranaField x u) v = fockInner n u (majoranaField (star x) v) := by
  simp only [majoranaField_apply_apply, map_sum, map_smulₛₗ, LinearMap.sum_apply,
    LinearMap.smul_apply, fockInner_majoranaMode_left, starRingEnd_apply, Pi.star_apply,
    RingHom.id_apply]

/-- `⟨γ_A γ_B⟩ = δ_{AB} - i Γ_{AB}`. -/
theorem expect_majoranaMode_mul {v : Fock n} (hv : v ≠ 0) (A B : n ⊕ n) :
    expect v (majoranaMode A * majoranaMode B) =
      (1 - Complex.I • covMajorana v) A B := by
  have h := majoranaMode_mul_majoranaMode A B
  have h1 : majoranaMode A * majoranaMode B - majoranaMode B * majoranaMode A =
      (2 : ℂ) • (majoranaMode A * majoranaMode B) - if A = B then (2 : ℂ) • 1 else 0 := by
    have h2 : (if A = B then (2 : ℂ) • (1 : Module.End ℂ (Fock n)) else 0) =
        if A = B then 2 else 0 := by
      split_ifs
      · rw [ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one]; rfl
      · rfl
    rw [h2, ← h, two_smul]
    abel
  rw [Matrix.sub_apply, Matrix.smul_apply, covMajorana, of_apply, h1, map_sub, map_smul,
    Matrix.one_apply]
  split_ifs
  · rw [map_smul, expect_one hv]
    simp only [smul_eq_mul]
    linear_combination (expect v (majoranaMode A * majoranaMode B) - 1) * Complex.I_mul_I
  · rw [map_zero]
    simp only [smul_eq_mul]
    linear_combination expect v (majoranaMode A * majoranaMode B) * Complex.I_mul_I

/-- `C = S† (1 - iΓ) S / 4` for the Majorana covariance matrix `Γ`. -/
theorem corr_eq_covMajorana {v : Fock n} (hv : v ≠ 0) :
    corr v = (1 / 4 : ℂ) •
      ((majoranaChange n)ᴴ * (1 - Complex.I • covMajorana v) * majoranaChange n) := by
  rw [corr_eq_covDirac hv, covDirac_eq_covMajorana hv, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, majoranaChange_conjTranspose_mul, mul_smul_comm, smul_mul_assoc]
  module

/-- `(1 - iΓ) = S C S†`. -/
theorem one_sub_covMajorana {v : Fock n} (hv : v ≠ 0) :
    1 - Complex.I • covMajorana v = majoranaChange n * corr v * (majoranaChange n)ᴴ := by
  rw [corr_eq_covDirac hv, covMajorana_eq hv, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
    Matrix.mul_one, smul_mul_assoc, majoranaChange_mul_conjTranspose, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  norm_num

/-- **The annihilators of `v` among the combinations of Majorana operators**: `Σ_A x_A γ_A v = 0` if
and only if `(1 - iΓ) x = 0`. -/
theorem majoranaField_apply_eq_zero_iff {v : Fock n} (hv : v ≠ 0) (x : n ⊕ n → ℂ) :
    majoranaField x v = 0 ↔ (1 - Complex.I • covMajorana v) *ᵥ x = 0 := by
  have hpsd : (1 - Complex.I • covMajorana v).PosSemidef := by
    rw [one_sub_covMajorana hv]
    exact (posSemidef_corr v).mul_mul_conjTranspose_same _
  have h : star x ⬝ᵥ ((1 - Complex.I • covMajorana v) *ᵥ x) =
      fockInner n (majoranaField x v) (majoranaField x v) / fockInner n v v := by
    rw [majoranaField_apply_apply, fockInner_sum_smul]
    simp only [dotProduct, mulVec, ← expect_majoranaMode_mul hv, expect_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_div, mul_apply_eq_comp, fockInner_majoranaMode_left]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hpsd.dotProduct_mulVec_zero_iff, h, div_eq_zero_iff,
    or_iff_left (fockInner_self_ne_zero hv), fockInner_self_eq_zero_iff]

/-- **Vectors related through the annihilators of the Majorana form**: if every combination of
Majorana operators annihilating the Gaussian vector `v` annihilates `u`, then `u` is a multiple of
`v`. -/
theorem IsGaussian.exists_eq_smul_of_majoranaField {v u : Fock n} (hv : IsGaussian v)
    (h : ∀ x, majoranaField x v = 0 → majoranaField x u = 0) : ∃ z : ℂ, u = z • v := by
  have hf : ∀ w : n ⊕ n → ℂ, field w = majoranaField ((1 / 2 : ℂ) • (majoranaChange n *ᵥ w)) :=
    fun w ↦ by
      rw [map_smul, majoranaField, Fintype.linearCombination_apply]
      have h1 : ∀ A, majoranaMode A = ∑ B, star (majoranaChange n A B) • nambu B.swap :=
        majoranaMode_eq_sum_nambu_swap
      simp only [h1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, field_apply]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      have h2 : ((majoranaChange n)ᴴ * majoranaChange n) *ᵥ w = (2 : ℂ) • w := by
        rw [majoranaChange_conjTranspose_mul, smul_mulVec, one_mulVec]
      have h3 := congrFun h2 B
      rw [← mulVec_mulVec] at h3
      have h4 : ∑ A, star (majoranaChange n A B) * (majoranaChange n *ᵥ w) A = 2 * w B := h3
      rw [show w B = 1 / 2 * (2 * w B) by ring, ← h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
  refine hv.exists_eq_smul_of_annihilators_le fun w hw ↦ ?_
  rw [mem_annihilators, hf] at hw ⊢
  exact h _ hw

/-! ### Projections with particle-hole symmetry -/

/-- A finite family of anticommuting operators with square zero has a common null vector. -/
theorem exists_ne_zero_forall_apply_eq_zero {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] [Finite κ] {φ : κ → Module.End ℂ V} (h : ∀ i j, φ i * φ j + φ j * φ i = 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, φ i v = 0 := by
  classical
  have := Fintype.ofFinite κ
  have h2 : ∀ i x, φ i (φ i x) = 0 := fun i x ↦ by
    have h1 := LinearMap.congr_fun (h i i) x
    rw [← two_smul ℂ, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_zero_iff_right two_ne_zero] at h1
    exact h1
  have key : ∀ s : Finset κ, ∃ y : V, y ≠ 0 ∧ ∀ i ∈ s, φ i y = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => obtain ⟨y, hy⟩ := exists_ne (0 : V); exact ⟨y, hy, by simp⟩
    | insert a s _ ih =>
      obtain ⟨y, hy0, hs⟩ := ih
      by_cases ha : φ a y = 0
      · exact ⟨y, hy0, fun b hb ↦ (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ ha) (hs b)⟩
      · refine ⟨φ a y, ha, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h2 b y
        · have hab := LinearMap.congr_fun (h b a) y
          simpa [hs b hb] using hab
  obtain ⟨y, hy0, hy⟩ := key Finset.univ
  exact ⟨y, hy0, fun i ↦ hy i (Finset.mem_univ i)⟩

section Projection

variable {C : Matrix (n ⊕ n) (n ⊕ n) ℂ}

/-- The kernels of a projection `C` with `C_{AB} + C_{B†A†} = δ_{AB}` have dimension `|n|`. -/
private theorem finrank_ker_of_swap (hC2 : C * C = C)
    (hswap : 1 - C = (C.submatrix Sum.swap Sum.swap)ᵀ) :
    Module.finrank ℂ (LinearMap.ker C.mulVecLin) = Fintype.card n := by
  have hle : Module.finrank ℂ (LinearMap.ker C.mulVecLin) = (1 - C).rank := by
    suffices hk : LinearMap.ker C.mulVecLin = LinearMap.range (1 - C).mulVecLin by
      rw [← finrank_range_mulVecLin, hk]
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    simp only [mulVecLin_apply]
    constructor
    · intro h
      exact ⟨w, by rw [sub_mulVec, one_mulVec, h, sub_zero]⟩
    · rintro ⟨w', rfl⟩
      rw [mulVec_mulVec, mul_sub, mul_one, hC2, sub_self, zero_mulVec]
  have hr : (1 - C).rank = C.rank := by
    rw [hswap, rank_transpose]
    exact rank_submatrix C (Equiv.sumComm n n) (Equiv.sumComm n n)
  have h := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  rw [hr, ← finrank_range_mulVecLin] at hle
  omega

/-- The kernel is isotropic. -/
private theorem isotropic_of_swap (hCH : Cᴴ = C)
    (hswap : 1 - C = (C.submatrix Sum.swap Sum.swap)ᵀ) {w w' : n ⊕ n → ℂ} (hw : C *ᵥ w = 0)
    (hw' : C *ᵥ w' = 0) : ∑ A, w A.swap * w' A = 0 := by
  have h1 : (1 - C) *ᵥ (star w ∘ Sum.swap) = 0 := by
    funext A
    have h := congrArg star (congrFun hw A.swap)
    rw [Pi.zero_apply, star_zero] at h
    rw [hswap, Pi.zero_apply, ← h]
    simp only [mulVec, dotProduct, star_sum, star_mul', transpose_apply, submatrix_apply,
      Function.comp_apply, Pi.star_apply]
    refine ((Equiv.sumComm n n).sum_comp fun B ↦ C B A.swap * star (w B)).trans ?_
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← conjTranspose_apply C A.swap B, hCH]
  have h2 : star w ∘ Sum.swap = C *ᵥ (star w ∘ Sum.swap) := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1
    exact h1
  have h3 : star (star w ∘ Sum.swap) ⬝ᵥ w' = 0 := by
    rw [h2, star_mulVec, hCH, ← dotProduct_mulVec, hw', dotProduct_zero]
  simpa [dotProduct] using h3

/-- **Every projection `C` with particle-hole symmetry is the matrix `⟨X_A X_B†⟩` of a Gaussian
vector.** -/
theorem exists_isGaussian_corr (hCH : Cᴴ = C) (hC2 : C * C = C)
    (hswap : 1 - C = (C.submatrix Sum.swap Sum.swap)ᵀ) :
    ∃ v : Fock n, IsGaussian v ∧ corr v = C := by
  let b := Module.finBasis ℂ (LinearMap.ker C.mulVecLin)
  have hb : ∀ i, C *ᵥ (b i : n ⊕ n → ℂ) = 0 := fun i ↦ (b i).property
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_forall_apply_eq_zero (V := Fock n)
    (φ := fun i ↦ field (b i : n ⊕ n → ℂ)) fun i j ↦ by
      rw [field_mul_field, isotropic_of_swap hCH hswap (hb i) (hb j), zero_smul]
  have hcard : Fintype.card (Fin (Module.finrank ℂ (LinearMap.ker C.mulVecLin))) =
      Fintype.card n := by rw [Fintype.card_fin, finrank_ker_of_swap hC2 hswap]
  have hli : LinearIndependent ℂ fun i ↦ (b i : n ⊕ n → ℂ) :=
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hG := IsGaussian.of_linearIndependent hv0 hcard hli hv
  refine ⟨v, hG, ?_⟩
  have hker : LinearMap.ker C.mulVecLin = LinearMap.ker (corr v).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (fun w hw ↦ ?_) ?_
    · rw [← annihilators_eq_ker hv0]
      have h := b.sum_repr ⟨w, hw⟩
      have h' : ((∑ i, b.repr ⟨w, hw⟩ i • b i : LinearMap.ker C.mulVecLin) : n ⊕ n → ℂ) = w :=
        congrArg Subtype.val h
      rw [← h', mem_annihilators]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, hv, smul_zero, Finset.sum_const_zero]
    · rw [finrank_ker_of_swap hC2 hswap, ← annihilators_eq_ker hv0, hG.finrank_annihilators]
  have h1 : corr v * (1 - C) = 0 := by
    refine ext_of_mulVec_single fun A ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec, ← mulVecLin_apply, ← LinearMap.mem_ker, ← hker,
      LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_sub, mul_one, hC2, sub_self,
      zero_mulVec]
  have h2 : C * (1 - corr v) = 0 := by
    refine ext_of_mulVec_single fun A ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec, ← mulVecLin_apply, ← LinearMap.mem_ker, hker,
      LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_sub, mul_one, hG.corr_mul_self,
      sub_self, zero_mulVec]
  rw [mul_sub, mul_one, sub_eq_zero] at h1 h2
  have h3 := congrArg conjTranspose h2
  rw [conjTranspose_mul, corr_conjTranspose, hCH] at h3
  exact h1.trans h3.symm

end Projection

/-- **Every real antisymmetric matrix `Γ` with `Γ² = -1` is the Majorana covariance matrix of a
Gaussian vector.** The source, arXiv:1710.11013, line 420, says that a Gaussian state is
determined by its covariance matrix; this is the converse, the existence of the state. -/
theorem exists_isGaussian_covMajorana {Γ : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hT : Γᵀ = -Γ)
    (hreal : ∀ A B, star (Γ A B) = Γ A B) (h2 : Γ * Γ = -1) :
    ∃ v : Fock n, IsGaussian v ∧ covMajorana v = Γ := by
  set S := majoranaChange n with hS
  have hΓH : Γᴴ = -Γ := by
    rw [← hT]
    ext A B
    rw [conjTranspose_apply, hreal, transpose_apply]
  set K := 1 - Complex.I • Γ with hK
  have hKH : Kᴴ = K := by
    rw [hK, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hΓH, Complex.star_def,
      Complex.conj_I, smul_neg, neg_smul, neg_neg]
  have hKK : K * K = (2 : ℂ) • K := by
    rw [hK, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, h2, Complex.I_mul_I]
    simp only [mul_one, one_mul]
    module
  let C := (1 / 4 : ℂ) • (Sᴴ * K * S)
  have hSS := majoranaChange_mul_conjTranspose (n := n)
  have hSS' := majoranaChange_conjTranspose_mul (n := n)
  rw [← hS] at hSS hSS'
  have hCH : Cᴴ = C := by
    simp only [C, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hKH,
      Matrix.mul_assoc]
    norm_num
  have hC2 : C * C = C := by
    have h : Sᴴ * K * S * (Sᴴ * K * S) = Sᴴ * (K * (S * Sᴴ) * K) * S := by
      simp only [Matrix.mul_assoc]
    simp only [C]
    rw [smul_mul_smul_comm, h, hSS]
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hKK, smul_smul]
    norm_num
  have hswapS : ∀ A B, S A (Sum.swap B) = star (S A B) := by
    rintro (a | a) (b | b) <;>
      simp only [hS, majoranaChange, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.swap_inl,
        Sum.swap_inr] <;>
      split_ifs <;> simp
  have hswap : 1 - C = (C.submatrix Sum.swap Sum.swap)ᵀ := by
    have h1 : (Sᴴ * K * S).submatrix Sum.swap Sum.swap = Sᵀ * K * S.map star := by
      ext A B
      simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, hswapS, star_star,
        transpose_apply, map_apply]
    have h2 : (Sᵀ * K * S.map star)ᵀ = Sᴴ * Kᵀ * S := by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rfl
    have h3 : Kᵀ = 1 + Complex.I • Γ := by
      rw [hK, transpose_sub, transpose_one, transpose_smul, hT, smul_neg, sub_neg_eq_add]
    simp only [C]
    rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, transpose_smul, h1, h2, h3]
    have h4 : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) = (1 / 4 : ℂ) • (Sᴴ * ((2 : ℂ) • 1) * S) := by
      rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hSS', smul_smul, smul_smul]
      norm_num
    conv_lhs => rw [h4]
    rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, hK]
    congr 4
    module
  obtain ⟨v, hv, hvC⟩ := exists_isGaussian_corr hCH hC2 hswap
  refine ⟨v, hv, ?_⟩
  have h1 := one_sub_covMajorana hv.ne_zero
  rw [hvC, ← hS] at h1
  have h3 : S * C * Sᴴ = K := by
    have h : S * (Sᴴ * K * S) * Sᴴ = (S * Sᴴ) * K * (S * Sᴴ) := by simp only [Matrix.mul_assoc]
    simp only [C]
    rw [mul_smul_comm, smul_mul_assoc, h, hSS]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
    norm_num
  rw [h3, hK, sub_right_inj] at h1
  exact smul_right_injective _ Complex.I_ne_zero h1

/-! ### Gaussian vectors as images of the vacuum -/

/-- The annihilators of a Gaussian vector have an orthonormal basis indexed by the modes. -/
private theorem IsGaussian.exists_orthonormal {v : Fock n} (hv : IsGaussian v) :
    ∃ w : n → n ⊕ n → ℂ, (∀ i, field (w i) v = 0) ∧
      ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0 := by
  let e := WithLp.linearEquiv 2 ℂ (n ⊕ n → ℂ)
  let K : Submodule ℂ (EuclideanSpace ℂ (n ⊕ n)) := (annihilators v).comap e.toLinearMap
  have hK : Module.finrank ℂ K = Fintype.card n := by
    rw [← hv.finrank_annihilators]
    exact LinearEquiv.finrank_eq (e.submoduleMap K |>.trans (LinearEquiv.ofEq _ _
      (Submodule.map_comap_eq_of_surjective e.surjective _)))
  let b := (stdOrthonormalBasis ℂ K).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hK]) : Fin (Module.finrank ℂ K) ≃ n)
  refine ⟨fun i ↦ e (b i), fun i ↦ (b i).property, fun i j ↦ ?_⟩
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

/-- **A Gaussian vector is the image of the vacuum under a canonical transformation**: an isometry
`B` of the Fock space that transforms the operators `X = (α†, α)` by a unitary matrix `W`,
`X_A† B = B Σ_D W̄_{AD} X_D†`. Source: arXiv:1507.08837, lines 2065–2127. -/
theorem IsGaussian.exists_isometry {v : Fock n} (hv : IsGaussian v) :
    ∃ (B : Module.End ℂ (Fock n)) (W : Matrix (n ⊕ n) (n ⊕ n) ℂ), W * Wᴴ = 1 ∧
      (∀ x y, fockInner n (B x) (B y) = fockInner n x y) ∧
      (∀ A x, nambu A.swap (B x) = B (∑ D, star (W A D) • nambu D.swap x)) ∧
      ∃ z : ℂ, z ≠ 0 ∧ v = z • B 1 := by
  obtain ⟨w, hw, horth⟩ := hv.exists_orthonormal
  have hiso : ∀ i j, ∑ A, w i A.swap * w j A = 0 := fun i j ↦
    sum_mul_swap_eq_zero_of_mem_annihilators hv.ne_zero (hw i) (hw j)
  -- the coefficients of the adjoint of `Σ_B w_B X_B†`
  let wd : n → n ⊕ n → ℂ := fun i A ↦ star (w i A.swap)
  have hadj : ∀ i x y, fockInner n (field (wd i) x) y = fockInner n x (field (w i) y) :=
    fun i x y ↦ by
      simp only [field_apply_apply, map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
        fockInner_nambu_left, Sum.swap_swap, wd, starRingEnd_apply, star_star, RingHom.id_apply]
      rw [← (Equiv.sumComm n n).sum_comp]
      simp only [Equiv.sumComm_apply, Sum.swap_swap]
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℂ, r ≠ 0 ∧ fockInner n (r • v) (r • v) = 1 := by
    have h := Complex.nonneg_iff.mp (fockInner_self_nonneg v)
    obtain ⟨t, ht, h'⟩ : ∃ t : ℝ, 0 ≤ t ∧ fockInner n v v = t :=
      ⟨_, h.1, Complex.ext rfl h.2.symm⟩
    have ht0 : (t : ℂ) ≠ 0 := h' ▸ fockInner_self_ne_zero hv.ne_zero
    have hs : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = t := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
    have hs0 : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := fun h0 ↦ ht0 (by rw [← hs, h0, mul_zero])
    refine ⟨((Real.sqrt t : ℝ) : ℂ)⁻¹, inv_ne_zero hs0, ?_⟩
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, h', ← hs, starRingEnd_apply, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
    field_simp
  obtain ⟨B, hB1, hBcdag, hBc, hB⟩ := exists_isometry_of_isCAR (n := n)
    (φ := fun i ↦ field (w i)) (φ' := fun i ↦ field (wd i)) hadj
    (fun i j ↦ by
      have h : ∑ A, w i A.swap * wd j A = if i = j then 1 else 0 := by
        have h1 := horth j i
        simp only [eq_comm (a := j)] at h1
        rw [← h1, dotProduct, ← (Equiv.sumComm n n).sum_comp]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Equiv.sumComm_apply, Sum.swap_swap, mul_comm]
        simp only [wd, Sum.swap_swap, Pi.star_apply]
      rw [field_mul_field, h]
      split_ifs <;> simp)
    (fun i j ↦ by
      have h : ∑ A, wd i A.swap * wd j A = 0 := by
        have h1 := congrArg star (hiso i j)
        rw [star_zero, star_sum, ← (Equiv.sumComm n n).sum_comp] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        simp only [wd, Equiv.sumComm_apply, star_mul', Sum.swap_swap]
      rw [field_mul_field, h, zero_smul])
    (w := r • v) (fun i ↦ by rw [map_smul, hw, smul_zero]) hr
  let V : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.of (Sum.elim w wd)
  have hV : V * Vᴴ = 1 := by
    ext (i | i) (j | j)
    · have h := horth j i
      simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, Sum.elim_inl, Matrix.one_apply,
        Sum.inl.injEq, eq_comm (a := i)]
      rw [← h]
      exact Finset.sum_congr rfl fun A _ ↦ mul_comm _ _
    · have h := hiso j i
      simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, wd,
        star_star, Matrix.one_apply, reduceCtorEq, ite_false]
      rw [← h]
      exact Finset.sum_congr rfl fun A _ ↦ mul_comm _ _
    · have h := congrArg star (hiso i j)
      rw [star_zero, star_sum] at h
      simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, wd,
        Matrix.one_apply, reduceCtorEq, ite_false]
      rw [← h]
      exact Finset.sum_congr rfl fun A _ ↦ (star_mul' _ _).symm
    · have h := horth i j
      simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, Sum.elim_inr, wd, star_star,
        Matrix.one_apply, Sum.inr.injEq]
      rw [← h, dotProduct, ← (Equiv.sumComm n n).sum_comp]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Equiv.sumComm_apply, Sum.swap_swap]
      rfl
  have hV' := mul_eq_one_comm.mp hV
  have hBX : ∀ D x, B (nambu D.swap x) = ∑ A, V D A • nambu A.swap (B x) := by
    rintro (i | i) x
    · exact (hBc i x).trans (field_apply_apply _ _)
    · exact (hBcdag i x).trans (field_apply_apply _ _)
  refine ⟨B, Vᵀ, ?_, hB, fun A x ↦ ?_, r⁻¹, inv_ne_zero hr0, ?_⟩
  · have h := congrArg transpose hV'
    rw [transpose_mul, transpose_one] at h
    exact h
  · simp only [map_sum, map_smul, hBX, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h : ∀ E, ∑ D, star (Vᵀ A D) * V D E = if A = E then 1 else 0 := fun E ↦ by
      have h := congrFun (congrFun hV' A) E
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact h
    simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [hB1, smul_smul, inv_mul_cancel₀ hr0, one_smul]

end FermionFock

end LGT
