/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Classification
import LGTLean.Realization.FermionGaussian.GaussianNorm

/-!
# The overlap of two Gaussian vectors from their covariance matrices

For Gaussian vectors `v`, `w` with Majorana covariance matrices `Γ_v`, `Γ_w`,

`|⟨v, w⟩|² / (‖v‖² ‖w‖²) = det((1 - Γ_v Γ_w) / 2)^{1/2}`

(`LGT.FermionFock.IsGaussian.overlap`). The left side is the trace of the product of the two density
matrices.

A canonical transformation (`LGT.FermionFock.IsGaussian.exists_isometry`) reduces the statement to
the overlap `⟨Ω, y⟩` of a Gaussian vector `y` with the vacuum. In terms of the projections
`P = ⟨X X†⟩` of the vacuum and `Q` of `y` the determinant is that of `P Q + (1 - P)(1 - Q)`. Two
cases occur (`LGT.FermionFock.IsGaussian.exists_sum_cdag_or`).

* A combination of the creation operators annihilates `y`. Then `⟨Ω, y⟩ = 0`, and the coefficients
  of the combination are a null vector of the matrix.
* `y` is a multiple of an exponential state `ψ_A`. Then `|⟨Ω, y⟩|⁴ / ‖y‖⁴ = 1 / det(1 + A† A)`, and
  the matrix has the inverse `[[1, -A†], [A, 1]]`, of determinant `det(1 + A† A)`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, label `overlap` (lines 512–516), for the
density matrices of lines 436–460.

## Main results

* `LGT.FermionFock.IsGaussian.fockInner_one_ne_zero_iff` — the Gaussian vectors that are not
  orthogonal to the vacuum are the multiples of the exponential states.
* `LGT.FermionFock.IsGaussian.overlap_sq`, `LGT.FermionFock.IsGaussian.overlap`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Gaussian vectors and the vacuum -/

/-- A nonzero vector annihilated by a nonzero combination of the creation operators is orthogonal
to the vacuum. -/
theorem fockInner_one_eq_zero_of_sum_cdag {v : Fock n} {f : n → ℂ} (hf : f ≠ 0)
    (h : ∑ a, f a • cdag a v = 0) : fockInner n 1 v = 0 := by
  let u : Module.End ℂ (Fock n) := ∑ a, star (f a) • c a
  have h1 : ∑ a, f a • cdag a (u v) = (∑ a, f a * star (f a)) • v := by
    have h2 : ∑ a, f a • cdag a (u v) + u (∑ a, f a • cdag a v) =
        (∑ a, f a * star (f a)) • v := by
      simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, c_cdag_apply]
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rw [add_sub_cancel, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [ite_eq_right hb, smul_zero])
        (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left rfl]
    rwa [h, map_zero, add_zero] at h2
  have h3 : ∑ a, f a * star (f a) ≠ 0 := fun h0 ↦ hf (dotProduct_self_star_eq_zero.mp h0)
  have h4 := congrArg (fockInner n 1) h1
  rw [map_smul, map_sum] at h4
  simp only [map_smul, fockInner_one_cdag, smul_zero, Finset.sum_const_zero] at h4
  exact (smul_eq_zero_iff_right h3).mp h4.symm

/-- **Two kinds of Gaussian vectors**: a Gaussian vector is annihilated by a nonzero combination of
the creation operators, or it satisfies `c_k v = Σ_j A_{kj} c†_j v` for some matrix `A`. -/
theorem IsGaussian.exists_sum_cdag_or {v : Fock n} (hv : IsGaussian v) :
    (∃ f : n → ℂ, f ≠ 0 ∧ ∑ a, f a • cdag a v = 0) ∨
      ∃ A : Matrix n n ℂ, ∀ k, c k v = ∑ j, A k j • cdag j v := by
  let p : annihilators v →ₗ[ℂ] n → ℂ :=
    (LinearMap.funLeft ℂ ℂ (Sum.inl : n → n ⊕ n)).comp (annihilators v).subtype
  have hp : ∀ w a, p w a = (w : n ⊕ n → ℂ) (Sum.inl a) := fun _ _ ↦ rfl
  by_cases hinj : Function.Injective p
  · right
    have hdim : Module.finrank ℂ (annihilators v) = Module.finrank ℂ (n → ℂ) := by
      rw [hv.finrank_annihilators, Module.finrank_fintype_fun_eq_card]
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    choose w hw using fun k ↦ hsurj (Pi.single k 1)
    refine ⟨fun k j ↦ -(w k : n ⊕ n → ℂ) (Sum.inr j), fun k ↦ ?_⟩
    have h := mem_annihilators.mp (w k).2
    have hk : ∀ a, (w k : n ⊕ n → ℂ) (Sum.inl a) = if a = k then 1 else 0 := fun a ↦ by
      rw [← hp, hw, Pi.single_apply]
    rw [field_apply_apply, Fintype.sum_sum_type] at h
    simp only [hk, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Sum.swap_inl, Sum.swap_inr, nambu_inl, nambu_inr] at h
    rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
    simp only [neg_smul]
  · left
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hinj
    push Not at hinj
    obtain ⟨w, hw, hw0⟩ := hinj
    have hl : ∀ a, (w : n ⊕ n → ℂ) (Sum.inl a) = 0 := fun a ↦ congrFun hw a
    refine ⟨fun a ↦ (w : n ⊕ n → ℂ) (Sum.inr a), fun h ↦ hw0 ?_, ?_⟩
    · ext (a | a)
      · exact hl a
      · exact congrFun h a
    · have h := mem_annihilators.mp w.2
      rw [field_apply_apply, Fintype.sum_sum_type] at h
      simpa [hl] using h

/-- **The Gaussian vectors not orthogonal to the vacuum are the multiples of the exponential
states** `exp((1/2) Σ_{ij} A_{ij} c†_i c†_j) |Ω⟩` with `A` antisymmetric. -/
theorem IsGaussian.fockInner_one_ne_zero_iff {v : Fock n} (hv : IsGaussian v) :
    fockInner n 1 v ≠ 0 ↔ ∃ A : Matrix n n ℂ, Aᵀ = -A ∧ ∃ z : ℂ, z ≠ 0 ∧
      v = z • gaussianState ((1 / 2 : ℂ) • A) := by
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ | ⟨A, hA⟩ := hv.exists_sum_cdag_or
    · exact absurd (fockInner_one_eq_zero_of_sum_cdag hf hfv) h
    · exact ⟨A, transpose_eq_neg_of_c_eq hv.ne_zero hA, _, h, eq_smul_gaussianState hv.ne_zero hA⟩
  · rintro ⟨A, -, z, hz, rfl⟩
    rwa [map_smul, fockInner_one_gaussianState, smul_eq_mul, mul_one]

/-! ### The determinant for the vacuum -/

/-- The matrix `⟨X X†⟩` of the vacuum. -/
theorem corr_one : corr (1 : Fock n) = fromBlocks 0 0 0 1 := by
  ext (a | a) (b | b) <;>
    simp [corr_eq_fockInner, c_one, fockInner_one_one, fockInner_cdag_left, c_cdag_apply,
      one_apply]
  split_ifs <;> simp [fockInner_one_one]

/-- The overlap of a Gaussian vector with the vacuum. -/
private theorem IsGaussian.overlap_one {v : Fock n} (hv : IsGaussian v) :
    (fockInner n 1 v * fockInner n v 1) ^ 2 = fockInner n v v ^ 2 *
      (corr (1 : Fock n) * corr v + (1 - corr (1 : Fock n)) * (1 - corr v)).det := by
  have hP : 1 - corr (1 : Fock n) = fromBlocks 1 0 0 0 := by
    rw [corr_one, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  obtain ⟨f, hf, hfv⟩ | ⟨A, hA⟩ := hv.exists_sum_cdag_or
  · rw [fockInner_one_eq_zero_of_sum_cdag hf hfv, zero_mul, zero_pow two_ne_zero]
    have h0 : corr v *ᵥ Sum.elim 0 f = 0 := by
      rw [corr_mulVec_eq_zero_iff hv.ne_zero, Fintype.sum_sum_type]
      simpa using hfv
    have hdet : (corr (1 : Fock n) * corr v +
        (1 - corr (1 : Fock n)) * (1 - corr v)).det = 0 := by
      refine exists_mulVec_eq_zero_iff.mp ⟨Sum.elim 0 f, fun h ↦ hf ?_, ?_⟩
      · funext a
        exact congrFun h (Sum.inr a)
      · rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h0, mulVec_zero, zero_add, hP,
          sub_mulVec, h0, one_mulVec, sub_zero, fromBlocks_mulVec]
        ext (a | a) <;> simp
    rw [hdet, mul_zero]
  · have hAT := transpose_eq_neg_of_c_eq hv.ne_zero hA
    have hz := eq_smul_gaussianState hv.ne_zero hA
    set z := fockInner n 1 v with hzdef
    have hz' : fockInner n v 1 = star z := by rw [hzdef, star_fockInner]
    have hnorm : fockInner n v v ^ 2 = (star z * z) ^ 2 * (1 + Aᴴ * A).det := by
      have h := fockInner_gaussianState_sq ((1 / 2 : ℂ) • A) ((1 / 2 : ℂ) • A)
      rw [half_smul_sub_transpose hAT] at h
      rw [← h, hz, map_smul, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul,
        smul_eq_mul]
      ring
    -- the kernels of `Q` and of `1 - Q`
    have h1 : corr v * fromBlocks (1 : Matrix n n ℂ) (0 : Matrix n n ℂ) A 0 = 0 := by
      refine ext_of_mulVec_single fun B ↦ ?_
      rw [← mulVec_mulVec, zero_mulVec, corr_mulVec_eq_zero_iff hv.ne_zero]
      rcases B with k | k
      · have h2 : fromBlocks (1 : Matrix n n ℂ) (0 : Matrix n n ℂ) A 0 *ᵥ
            Pi.single (Sum.inl k) 1 = graphAnnihilator A k := by
          ext (a | a)
          · simp [graphAnnihilator, one_apply, Pi.single_apply]
          · have h3 := congrFun (congrFun hAT k) a
            simp only [transpose_apply, Matrix.neg_apply] at h3
            simp [graphAnnihilator, h3]
        rw [h2, ← field_apply_apply, field_graphAnnihilator, hA, sub_self]
      · have h2 : fromBlocks (1 : Matrix n n ℂ) (0 : Matrix n n ℂ) A 0 *ᵥ
            Pi.single (Sum.inr k) 1 = 0 := by
          ext (a | a) <;> simp
        simp [h2]
    have h1' : (1 - corr v) * fromBlocks (0 : Matrix n n ℂ) (-Aᴴ) (0 : Matrix n n ℂ) 1 = 0 := by
      refine ext_of_mulVec_single fun B ↦ ?_
      rw [← mulVec_mulVec, zero_mulVec, one_sub_corr_mulVec_eq_zero_iff hv.ne_zero]
      rcases B with k | k
      · have h2 : fromBlocks (0 : Matrix n n ℂ) (-Aᴴ) (0 : Matrix n n ℂ) 1 *ᵥ
            Pi.single (Sum.inl k) 1 = 0 := by
          ext (a | a) <;> simp
        simp [h2]
      · rw [Fintype.sum_sum_type]
        simp only [mulVec_single_one, col_apply, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
          Matrix.neg_apply, conjTranspose_apply, star_neg, star_star, neg_smul, nambu_inl,
          nambu_inr, one_apply, Finset.sum_neg_distrib]
        rw [← hA]
        simp
    have hinv : (corr (1 : Fock n) * corr v + (1 - corr (1 : Fock n)) * (1 - corr v)) *
        fromBlocks 1 (-Aᴴ) A 1 = 1 := by
      have hs : fromBlocks 1 (-Aᴴ) A 1 = fromBlocks 1 0 A 0 + fromBlocks 0 (-Aᴴ) 0 1 := by
        rw [fromBlocks_add]
        simp
      have h2 : corr v * fromBlocks 0 (-Aᴴ) 0 1 = fromBlocks 0 (-Aᴴ) 0 1 := by
        rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h1'
        exact h1'.symm
      rw [hs, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_add (corr v), h1, h2,
        Matrix.mul_add (1 - corr v), h1', Matrix.sub_mul 1 (corr v), h1, hP, corr_one, zero_add,
        add_zero, sub_zero, Matrix.one_mul, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_add]
      simp
    have hdet := congrArg det hinv
    rw [det_mul, det_one, det_fromBlocks_one₁₁, mul_neg, sub_neg_eq_add, det_one_add_mul_comm]
      at hdet
    rw [hz', hnorm, mul_assoc, mul_comm (det _), hdet, mul_one, mul_comm z]

/-! ### The overlap of two Gaussian vectors -/

/-- `det((1 - Γ_v Γ_w) / 2) = det(P Q + (1 - P)(1 - Q))` for the matrices `P`, `Q` of `⟨X X†⟩`. -/
theorem det_one_sub_covMajorana_mul {v w : Fock n} (hv : v ≠ 0) (hw : w ≠ 0) :
    ((1 / 2 : ℂ) • (1 - covMajorana v * covMajorana w)).det =
      (corr v * corr w + (1 - corr v) * (1 - corr w)).det := by
  set S := majoranaChange n with hS
  have hSS : S * Sᴴ = (2 : ℂ) • 1 := majoranaChange_mul_conjTranspose
  have hSS' : Sᴴ * S = (2 : ℂ) • 1 := majoranaChange_conjTranspose_mul
  set D := corr v * corr w + (1 - corr v) * (1 - corr w) with hD
  have h : (1 / 2 : ℂ) • (1 - covMajorana v * covMajorana w) = ((1 / 2 : ℂ) • S) * D * Sᴴ := by
    have h1 : covMajorana v * covMajorana w =
        S * ((2 : ℂ) • (covDirac v * covDirac w)) * Sᴴ := by
      rw [covMajorana_eq hv, covMajorana_eq hw, ← hS]
      have h2 : S * covDirac v * Sᴴ * (S * covDirac w * Sᴴ) =
          S * (covDirac v * (Sᴴ * S) * covDirac w) * Sᴴ := by simp only [Matrix.mul_assoc]
      rw [h2, hSS', mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
    have h3 : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) = S * ((1 / 2 : ℂ) • 1) * Sᴴ := by
      rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hSS, smul_smul]
      norm_num
    have h4 : (1 / 2 : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
        (2 : ℂ) • (covDirac v * covDirac w) = D := by
      rw [covDirac_eq_corr hv, covDirac_eq_corr hw, smul_mul_smul_comm, Complex.I_mul_I, hD]
      simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
        Matrix.mul_one]
      module
    rw [h1]
    conv_lhs => rw [h3]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, h4, smul_mul_assoc, smul_mul_assoc]
  have h5 : ((1 / 2 : ℂ) • S).det * (Sᴴ).det = 1 := by
    rw [← det_mul, smul_mul_assoc, hSS, smul_smul]
    norm_num
  rw [h, det_mul, det_mul, mul_right_comm, h5, one_mul]

/-- **The squared overlap formula**: for Gaussian vectors,
`|⟨v, w⟩|⁴ = ‖v‖⁴ ‖w‖⁴ det((1 - Γ_v Γ_w) / 2)`. -/
theorem IsGaussian.overlap_sq {v w : Fock n} (hv : IsGaussian v) (hw : IsGaussian w) :
    (fockInner n v w * fockInner n w v) ^ 2 = (fockInner n v v * fockInner n w w) ^ 2 *
      ((1 / 2 : ℂ) • (1 - covMajorana v * covMajorana w)).det := by
  obtain ⟨B, W, hW, hB, hBW, z, hz, rfl⟩ := hv.exists_isometry
  obtain ⟨y, rfl⟩ := (bijective_of_isometry hB).2 w
  have hy0 : y ≠ 0 := fun h ↦ hw.ne_zero (by rw [h, map_zero])
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have hcorr := corr_map W hB hBW
  have hy : IsGaussian y := by
    rw [isGaussian_iff_corr hy0]
    have h := hw.corr_mul_self
    rw [hcorr] at h
    have h1 := congrArg (fun M ↦ Wᴴ * M * W) h
    have h2 : Wᴴ * (W * corr y * Wᴴ * (W * corr y * Wᴴ)) * W =
        (Wᴴ * W) * corr y * (Wᴴ * W) * corr y * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    have h3 : Wᴴ * (W * corr y * Wᴴ) * W = (Wᴴ * W) * corr y * (Wᴴ * W) := by
      simp only [Matrix.mul_assoc]
    simpa only [h2, h3, hW', Matrix.one_mul, Matrix.mul_one] using h1
  rw [det_one_sub_covMajorana_mul hv.ne_zero hw.ne_zero, corr_smul hz, hcorr, hcorr]
  have hdet : (W * corr (1 : Fock n) * Wᴴ * (W * corr y * Wᴴ) +
      (1 - W * corr (1 : Fock n) * Wᴴ) * (1 - W * corr y * Wᴴ)).det =
      (corr (1 : Fock n) * corr y + (1 - corr (1 : Fock n)) * (1 - corr y)).det := by
    have h1 : ∀ M : Matrix (n ⊕ n) (n ⊕ n) ℂ, 1 - W * M * Wᴴ = W * (1 - M) * Wᴴ := fun M ↦ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW]
    have h2 : ∀ M N : Matrix (n ⊕ n) (n ⊕ n) ℂ, W * M * Wᴴ * (W * N * Wᴴ) = W * (M * N) * Wᴴ :=
      fun M N ↦ by
        have h3 : W * M * Wᴴ * (W * N * Wᴴ) = W * (M * (Wᴴ * W) * N) * Wᴴ := by
          simp only [Matrix.mul_assoc]
        rw [h3, hW', Matrix.mul_one]
    rw [h1, h1, h2, h2, ← Matrix.add_mul, ← Matrix.mul_add, det_mul_right_comm, hW, Matrix.one_mul]
  rw [hdet]
  simp only [map_smul, map_smulₛₗ (fockInner n), LinearMap.smul_apply, hB, smul_eq_mul,
    fockInner_one_one, mul_one]
  linear_combination ((starRingEnd ℂ) z * z) ^ 2 * hy.overlap_one

/-- **The overlap of two Gaussian vectors**: `|⟨v, w⟩|² / (‖v‖² ‖w‖²) = det((1 - Γ_v Γ_w)/2)^{1/2}`
for the Majorana covariance matrices. The left side is the trace of the product of the two
normalized density matrices. Source: arXiv:1710.11013, label `overlap` (lines 512–516). -/
theorem IsGaussian.overlap {v w : Fock n} (hv : IsGaussian v) (hw : IsGaussian w) :
    fockInner n v w * fockInner n w v / (fockInner n v v * fockInner n w w) =
      (Real.sqrt ((1 / 2 : ℂ) • (1 - covMajorana v * covMajorana w)).det.re : ℂ) := by
  have h0 : fockInner n v v * fockInner n w w ≠ 0 :=
    mul_ne_zero (fockInner_self_ne_zero hv.ne_zero) (fockInner_self_ne_zero hw.ne_zero)
  have h := hv.overlap_sq hw
  have h1 : 0 ≤ fockInner n v w * fockInner n w v / (fockInner n v v * fockInner n w w) := by
    refine div_nonneg ?_ (mul_nonneg (fockInner_self_nonneg v) (fockInner_self_nonneg w))
    rw [← star_fockInner w v]
    exact star_mul_self_nonneg _
  have h2 : ((1 / 2 : ℂ) • (1 - covMajorana v * covMajorana w)).det =
      (fockInner n v w * fockInner n w v / (fockInner n v v * fockInner n w w)) ^ 2 := by
    rw [div_pow, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
  obtain ⟨r, hr, h'⟩ : ∃ r : ℝ, 0 ≤ r ∧
      fockInner n v w * fockInner n w v / (fockInner n v v * fockInner n w w) = r :=
    ⟨_, (Complex.nonneg_iff.mp h1).1, Complex.ext rfl (Complex.nonneg_iff.mp h1).2.symm⟩
  rw [h2, h', ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hr]

end FermionFock

end LGT
