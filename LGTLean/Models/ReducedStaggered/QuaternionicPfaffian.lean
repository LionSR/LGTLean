/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ReducedStaggered.OneGroup
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order

/-!
# The Pfaffian of a bipartite quaternionic matrix with a staggered mass

Let `J = 1 ⊗ iσ₂` and let `B` be a matrix with quaternion blocks, `conj B = σ₂ B σ₂`. For real `m`
the Pfaffian of

  `[[m J, B], [-Bᵀ, -m J]]`

is a nonnegative multiple of a constant that does not depend on `m` and `B`
(`LGT.ReducedStaggered.exists_pfaffian_massive_eq`).

For `m ≠ 0` one eliminates the first block. The Schur complement is `-m⁻¹ J (m² + B† B)`. With the
square root `Q` of `m² + B† B`, which has quaternion blocks, it is `-m⁻¹ Qᵀ J Q`, and the Pfaffian
is `det Q ≥ 0` times a constant. The case `m = 0` follows by continuity.

The file mentions no gauge theory and is to be moved to QICLean.
-/

open Matrix ComplexConjugate Filter Topology
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace ReducedStaggered

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `J = 1 ⊗ iσ₂`. -/
def siteEps (P : Type*) [DecidableEq P] : Matrix (P × Fin 2) (P × Fin 2) ℂ :=
  Complex.I • siteTwo P

theorem siteEps_mul_self : siteEps P * siteEps P = -1 := by
  rw [siteEps, Matrix.smul_mul, Matrix.mul_smul, smul_smul, siteTwo_mul_self, Complex.I_mul_I,
    neg_one_smul]

omit [Fintype P] in
theorem siteEps_transpose : (siteEps P)ᵀ = -siteEps P := by
  rw [siteEps, transpose_smul, siteTwo_transpose, smul_neg]

omit [Fintype P] in
theorem siteTwo_conjTranspose : (siteTwo P)ᴴ = siteTwo P := by
  have h : (siteTwo P)ᴴ = ((siteTwo P)ᵀ).map conj := rfl
  rw [h, siteTwo_transpose]
  have h2 : (-siteTwo P).map conj = -(siteTwo P).map conj := by
    ext i j
    simp
  rw [h2, siteTwo_map, neg_neg]

/-- The conjugation `A ↦ σ₂ conj A σ₂`, a real star homomorphism. -/
def quatConj (P : Type*) [Fintype P] [DecidableEq P] :
    Matrix (P × Fin 2) (P × Fin 2) ℂ →⋆ₐ[ℝ] Matrix (P × Fin 2) (P × Fin 2) ℂ where
  toFun A := siteTwo P * A.map conj * siteTwo P
  map_one' := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, siteTwo_mul_self]
  map_mul' A B := by
    rw [Matrix.map_mul]
    calc _ = siteTwo P * A.map conj * (siteTwo P * siteTwo P) * B.map conj * siteTwo P := by
          rw [siteTwo_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    have h1 : (algebraMap ℝ (Matrix (P × Fin 2) (P × Fin 2) ℂ) r).map conj = (r : ℂ) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, siteTwo_mul_self]
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
  map_star' A := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      siteTwo_conjTranspose, Matrix.mul_assoc]
    rfl

theorem quatConj_apply (A : Matrix (P × Fin 2) (P × Fin 2) ℂ) :
    quatConj P A = siteTwo P * A.map conj * siteTwo P := rfl

/-- For a matrix with quaternion blocks `Bᵀ J = J B†`. -/
theorem transpose_mul_siteEps {B : Matrix (P × Fin 2) (P × Fin 2) ℂ} (hB : quatConj P B = B) :
    Bᵀ * siteEps P = siteEps P * Bᴴ := by
  have h1 : Bᴴ = siteTwo P * Bᵀ * siteTwo P := by
    conv_lhs => rw [← hB, quatConj_apply]
    rw [conjTranspose_mul, conjTranspose_mul, siteTwo_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp
  rw [siteEps, Matrix.mul_smul, Matrix.smul_mul, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    siteTwo_mul_self, Matrix.one_mul]

/-- The square root of `m² + B† B`. -/
theorem exists_quaternionic_sqrt (m : ℝ) {B : Matrix (P × Fin 2) (P × Fin 2) ℂ}
    (hB : quatConj P B = B) : ∃ Q : Matrix (P × Fin 2) (P × Fin 2) ℂ,
      Qᴴ * Q = ((m : ℂ) ^ 2) • 1 + Bᴴ * B ∧ quatConj P Q = Q := by
  set H : Matrix (P × Fin 2) (P × Fin 2) ℂ := ((m : ℂ) ^ 2) • 1 + Bᴴ * B with hH
  have hpos : H.PosSemidef := by
    refine PosSemidef.add ?_ (posSemidef_conjTranspose_mul_self B)
    refine PosSemidef.one.smul ?_
    have : (0 : ℝ) ≤ m ^ 2 := sq_nonneg m
    exact_mod_cast this
  have hsa : IsSelfAdjoint H := hpos.isHermitian.isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f ↦
    (Matrix.finite_real_spectrum (A := H)).continuousOn f
  have hspec : ∀ x ∈ spectrum ℝ H, 0 ≤ x := fun x hx ↦ by
    rw [hpos.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hpos.eigenvalues_nonneg i
  have hφH : quatConj P H = H := by
    have h1 : ((m : ℂ) ^ 2) • (1 : Matrix (P × Fin 2) (P × Fin 2) ℂ) =
        algebraMap ℝ (Matrix (P × Fin 2) (P × Fin 2) ℂ) (m ^ 2) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    rw [hH, map_add, map_mul, h1, AlgHomClass.commutes, ← star_eq_conjTranspose, map_star, hB]
  have hφ : Continuous (quatConj P) := by
    have : Continuous fun A : Matrix (P × Fin 2) (P × Fin 2) ℂ ↦
        siteTwo P * A.map conj * siteTwo P :=
      (continuous_const.matrix_mul (continuous_id.matrix_map Complex.continuous_conj)).matrix_mul
        continuous_const
    exact this
  refine ⟨cfc Real.sqrt H, ?_, ?_⟩
  · have h1 : IsSelfAdjoint (cfc Real.sqrt H) := cfc_predicate _ _
    rw [← star_eq_conjTranspose, h1.star_eq, ← cfc_mul _ _ _ (hc _) (hc _)]
    conv_rhs => rw [← cfc_id ℝ H hsa]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hspec x hx)
  · have h1 := StarAlgHom.map_cfc (quatConj P) Real.sqrt H (hc _) hφ hsa (hsa.map _)
    rw [h1, hφH]

/-- The labels ordered by the spin index. -/
def spinEquiv (P : Type*) : P × Fin 2 ⊕ P × Fin 2 ≃ (P ⊕ P) ⊕ (P ⊕ P) where
  toFun := Sum.elim (fun p ↦ if p.2 = 0 then .inl (.inl p.1) else .inr (.inl p.1))
    fun p ↦ if p.2 = 0 then .inl (.inr p.1) else .inr (.inr p.1)
  invFun := Sum.elim (Sum.elim (fun x ↦ .inl (x, 0)) fun x ↦ .inr (x, 0))
    (Sum.elim (fun x ↦ .inl (x, 1)) fun x ↦ .inr (x, 1))
  left_inv p := by
    rcases p with ⟨x, a⟩ | ⟨x, a⟩ <;> fin_cases a <;> simp
  right_inv p := by
    rcases p with (x | x) | (x | x) <;> simp

/-- **The Pfaffian of a bipartite quaternionic matrix with a staggered mass has one sign.** -/
theorem exists_pfaffian_massive_eq {n : Type*} [Fintype n] [DecidableEq n]
    (f : n ≃ P × Fin 2 ⊕ P × Fin 2) {l : List n} (hn : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (m : ℝ) (B : Matrix (P × Fin 2) (P × Fin 2) ℂ), quatConj P B = B →
      ∃ r : ℝ, 0 ≤ r ∧ pfaffianList ((fromBlocks ((m : ℂ) • siteEps P) B (-Bᵀ)
        (-((m : ℂ) • siteEps P))).submatrix f f) l = c * r := by
  let K : Matrix (P × Fin 2 ⊕ P × Fin 2) (P × Fin 2 ⊕ P × Fin 2) ℂ :=
    fromBlocks (siteEps P) 0 0 (-siteEps P)
  have hK : Kᵀ = -K := by
    simp only [K]
    rw [fromBlocks_transpose, fromBlocks_neg, transpose_neg, siteEps_transpose]
    simp
  have hKd : ∀ i, K i i = 0 := fun i ↦ by
    have h := congrFun (congrFun hK i) i
    rw [transpose_apply, Matrix.neg_apply] at h
    exact self_eq_neg.1 h
  have hKs : (K.submatrix f f)ᵀ = -K.submatrix f f := by
    rw [transpose_submatrix, hK]
    rfl
  have hcong : ∀ g : Matrix (P × Fin 2 ⊕ P × Fin 2) (P × Fin 2 ⊕ P × Fin 2) ℂ,
      pfaffianList ((g * K * gᵀ).submatrix f f) l = g.det * pfaffianList (K.submatrix f f) l :=
    fun g ↦ by
      have h1 := pfaffianList_congruence hKs (fun i ↦ hKd (f i)) (g.submatrix f f) hn hall
      rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        det_submatrix_equiv_self] at h1
      exact h1
  -- the constant is not zero
  have hc : pfaffianList (K.submatrix f f) l ≠ 0 := by
    let D : Matrix (P ⊕ P) (P ⊕ P) ℂ := fromBlocks 1 0 0 (-1)
    obtain ⟨c, hc, h⟩ := exists_pfaffianList_bipartite (R := ℂ) (f.trans (spinEquiv P)) hn hall
    have h1 : K.submatrix f f =
        (fromBlocks 0 D (-Dᵀ) 0).submatrix (f.trans (spinEquiv P)) (f.trans (spinEquiv P)) := by
      ext i j
      simp only [submatrix_apply, Equiv.trans_apply]
      generalize f i = p
      generalize f j = q
      rcases p with ⟨x, a⟩ | ⟨x, a⟩ <;> rcases q with ⟨y, b⟩ | ⟨y, b⟩ <;>
        fin_cases a <;> fin_cases b <;>
          simp [K, D, spinEquiv, siteEps, siteTwo, kroneckerMap_apply, SpinCover.pauli_one,
              Matrix.one_apply,
            mul_comm, eq_comm] <;>
          split_ifs <;> simp
    rw [h1, h]
    refine mul_ne_zero hc ?_
    simp only [D]
    rw [det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_neg, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  -- the scaling of `J`
  let G : ℂ → Matrix (P × Fin 2) (P × Fin 2) ℂ := fun s ↦ 1 ⊗ₖ !![s, 0; 0, 1]
  have hG : ∀ s, G s * siteEps P * (G s)ᵀ = s • siteEps P := fun s ↦ by
    have h1 : !![s, 0; 0, 1] * SpinCover.pauli 1 * (!![s, 0; 0, 1])ᵀ = s • SpinCover.pauli 1 := by
      have ht : (!![s, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = !![s, 0; 0, 1] := by
        ext a b
        fin_cases a <;> fin_cases b <;> rfl
      rw [ht]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_one, mul_comm]
    have h2 : (G s)ᵀ = 1 ⊗ₖ (!![s, 0; 0, 1])ᵀ := by
      ext ⟨x, a⟩ ⟨y, b⟩
      by_cases h : x = y <;> simp [G, kroneckerMap_apply, h, eq_comm]
    simp only [siteEps, Matrix.mul_smul, Matrix.smul_mul]
    rw [h2]
    simp only [G, siteTwo]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h1, kronecker_smul, smul_comm]
    simp
  have hGdet : ∀ s, (G s).det = s ^ Fintype.card P := fun s ↦ by
    simp only [G]
    rw [det_kronecker, Matrix.det_one, one_pow, one_mul, det_fin_two_of]
    simp
  have hmain : ∀ (m : ℝ) (B : Matrix (P × Fin 2) (P × Fin 2) ℂ), m ≠ 0 → quatConj P B = B →
      ∃ r : ℝ, 0 ≤ r ∧ pfaffianList ((fromBlocks ((m : ℂ) • siteEps P) B (-Bᵀ)
        (-((m : ℂ) • siteEps P))).submatrix f f) l =
          pfaffianList (K.submatrix f f) l * r := fun m B hm hB ↦ by
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
    obtain ⟨Q, hQ, hQq⟩ := exists_quaternionic_sqrt m hB
    obtain ⟨r, hr, hdet⟩ : ∃ r : ℝ, 0 ≤ r ∧ Q.det = r := by
      refine MirrorFermion.exists_det_eq_ofReal_of_conj (R := siteTwo P) ?_ ?_
      · rw [siteTwo_map, Matrix.mul_neg, siteTwo_mul_self]
      · conv_rhs => rw [← hQq, quatConj_apply]
        rw [Matrix.mul_assoc _ (siteTwo P) (siteTwo P), siteTwo_mul_self, Matrix.mul_one]
    refine ⟨r, hr, ?_⟩
    let X : Matrix (P × Fin 2) (P × Fin 2) ℂ := (m : ℂ)⁻¹ • (Bᵀ * siteEps P)
    let g : Matrix (P × Fin 2 ⊕ P × Fin 2) (P × Fin 2 ⊕ P × Fin 2) ℂ :=
      fromBlocks 1 0 X 1 * fromBlocks (G m) 0 0 (Qᵀ * G (m : ℂ)⁻¹)
    have hgdet : g.det = r := by
      simp only [g]
      rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, Matrix.det_one, det_mul,
        det_transpose, hGdet, hGdet, hdet, inv_pow]
      have := pow_ne_zero (Fintype.card P) hm'
      field_simp
    have hS : Qᵀ * siteEps P * Q = ((m : ℂ) ^ 2) • siteEps P + Bᵀ * siteEps P * B := by
      rw [transpose_mul_siteEps hQq, transpose_mul_siteEps hB, Matrix.mul_assoc, hQ,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    have hXt : Xᵀ = -((m : ℂ)⁻¹ • (siteEps P * B)) := by
      simp only [X]
      rw [transpose_smul, transpose_mul, transpose_transpose, siteEps_transpose, Matrix.neg_mul,
        smul_neg]
    have hD : fromBlocks (G m) 0 0 (Qᵀ * G (m : ℂ)⁻¹) * K *
        (fromBlocks (G m) 0 0 (Qᵀ * G (m : ℂ)⁻¹))ᵀ =
        fromBlocks ((m : ℂ) • siteEps P) 0 0 (-((m : ℂ)⁻¹ • (Qᵀ * siteEps P * Q))) := by
      simp only [K]
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      have h1 : Qᵀ * G (m : ℂ)⁻¹ * siteEps P * (Qᵀ * G (m : ℂ)⁻¹)ᵀ =
          (m : ℂ)⁻¹ • (Qᵀ * siteEps P * Q) := by
        rw [transpose_mul, transpose_transpose]
        calc _ = Qᵀ * (G (m : ℂ)⁻¹ * siteEps P * (G (m : ℂ)⁻¹)ᵀ) * Q := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hG, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero,
        Matrix.mul_neg, Matrix.neg_mul, neg_zero, hG, h1]
    have hg : g * K * gᵀ = fromBlocks ((m : ℂ) • siteEps P) B (-Bᵀ)
        (-((m : ℂ) • siteEps P)) := by
      calc g * K * gᵀ = fromBlocks 1 0 X 1 * (fromBlocks (G m) 0 0 (Qᵀ * G (m : ℂ)⁻¹) * K *
            (fromBlocks (G m) 0 0 (Qᵀ * G (m : ℂ)⁻¹))ᵀ) * (fromBlocks 1 0 X 1)ᵀ := by
            simp only [g]
            rw [transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hD, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hS, hXt]
            have e1 : X * ((m : ℂ) • siteEps P) = -Bᵀ := by
              simp only [X]
              rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hm', one_smul,
                Matrix.mul_assoc, siteEps_mul_self, Matrix.mul_neg, Matrix.mul_one]
            have e2 : (m : ℂ) • siteEps P * (-((m : ℂ)⁻¹ • (siteEps P * B))) = B := by
              rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
                inv_mul_cancel₀ hm', one_smul, ← Matrix.mul_assoc, siteEps_mul_self,
                Matrix.neg_mul, Matrix.one_mul, neg_neg]
            have e3 : Bᵀ * (siteEps P * B) = Bᵀ * siteEps P * B := (Matrix.mul_assoc _ _ _).symm
            have e4 : (m : ℂ)⁻¹ * (m : ℂ) ^ 2 = m := by field_simp
            simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_one,
              transpose_zero, Matrix.one_mul, Matrix.mul_one, e1, e2]
            congr 1
            rw [neg_mul_neg, Matrix.mul_smul, e3, smul_add, smul_smul, e4]
            abel
    rw [← hg, hcong, hgdet, mul_comm]
  refine ⟨_, hc, fun m B hB ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    let A : ℝ → Matrix n n ℂ := fun m ↦ (fromBlocks ((m : ℂ) • siteEps P) B (-Bᵀ)
      (-((m : ℂ) • siteEps P))).submatrix f f
    have hA : ∀ i j, Continuous fun m ↦ A m i j := fun i j ↦ by
      simp only [A, submatrix_apply]
      rcases f i with p | p <;> rcases f j with q | q <;>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.neg_apply, Matrix.smul_apply] <;> fun_prop
    have h1 : Tendsto (fun m ↦ pfaffianList (A m) l / pfaffianList (K.submatrix f f) l)
        (𝓝[≠] 0) (𝓝 (pfaffianList (A 0) l / pfaffianList (K.submatrix f f) l)) :=
      ((tendsto_pfaffianList (fun i j ↦ (hA i j).tendsto 0) l).div_const _).mono_left
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ m in 𝓝[≠] (0 : ℝ),
        0 ≤ pfaffianList (A m) l / pfaffianList (K.submatrix f f) l := by
      filter_upwards [self_mem_nhdsWithin] with m hm
      obtain ⟨r, hr, h⟩ := hmain m B hm hB
      simp only [A]
      rw [h, mul_div_cancel_left₀ _ hc]
      exact_mod_cast hr
    have h3 := ge_of_tendsto h1 h2
    obtain ⟨h4, h5⟩ := Complex.nonneg_iff.1 h3
    refine ⟨_, h4, ?_⟩
    have h6 : ((pfaffianList (A 0) l / pfaffianList (K.submatrix f f) l).re : ℂ) =
        pfaffianList (A 0) l / pfaffianList (K.submatrix f f) l :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, ← h5])
    rw [h6, mul_div_cancel₀ _ hc]
  · exact hmain m B hm hB

end ReducedStaggered

end LGT

end
