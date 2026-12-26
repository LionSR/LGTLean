/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TimeEvolutionFermion.Positivity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A lattice fermion without doublers in two dimensions: the sign of its determinant

A. Takami, T. Hashimoto, M. Horibe and A. Hayashi, arXiv:hep-lat/0001011, study the fermion matrix

  `Λ = 1 - S₀† U_E`, `U_E = 1 - (r/2) (i X (S₁ - S₁†) + (1 - Y) (S₁ - 2 + S₁†))`

on a periodic lattice of two dimensions, with the covariant shifts `S₀`, `S₁` in the time and space
directions, antiperiodic in time, and `X = Γ₁/√r`, `Y = √(1/r + 1) Γ₂`. They conclude that `det Λ`
is real and positive for `U(1)` if the temporal links satisfy one of two conditions, and for `SU(N)`
without conditions, "though we have only a plausible reason for the positivity".

**For every gauge field with values in `U(N)` the number `det Λ · ∏_x det U₀(x)` is real and
nonnegative** (`LGT.TimeEvolutionFermion.exists_det_fermionMatrix_mul_eq_ofReal`). So the phase of
the determinant is known without any condition, and

* `det Λ ≥ 0` for gauge fields in `SU(N)`
  (`LGT.TimeEvolutionFermion.exists_det_fermionMatrix_eq_ofReal`);
* `det Λ ≥ 0` for `U(1)` if the product of all temporal links is `1`, in particular if they are all
  `1`, the *T-condition* of the source. Its *GT-condition* admits the products `1` and `-1`; if the
  product is `-1`, then `det Λ ≤ 0`. The simulations of the source have the product `1`.

The proof is in `LGTLean/Models/TimeEvolutionFermion/Positivity.lean`. It was not found in the
literature.

## Reference

* A. Takami, T. Hashimoto, M. Horibe, A. Hayashi, arXiv:hep-lat/0001011v5: the action, equations
  `fermi_mat1` and `u_e1`; the algebra, `algebraXY`; the matrix of `S₀`, `detQ`; the conclusion,
  end of Section III.
-/

open Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace TimeEvolutionFermion

/-! ### Covariant shifts -/

section Shift

variable {ι c : Type*} [Fintype ι] [DecidableEq ι] [Fintype c] [DecidableEq c]

/-- The covariant shift `(S ψ)(x) = W(x) ψ(σ x)`, with the colour index first. -/
def covariantShift (σ : Equiv.Perm ι) (W : ι → Matrix c c ℂ) : Matrix (c × ι) (c × ι) ℂ :=
  of fun p q ↦ if q.2 = σ p.2 then W p.2 p.1 q.1 else 0

omit [Fintype ι] [Fintype c] [DecidableEq c] in
theorem covariantShift_eq (σ : Equiv.Perm ι) (W : ι → Matrix c c ℂ) :
    covariantShift σ W =
      (blockDiagonal W).submatrix id (Equiv.prodCongrRight fun _ : c ↦ σ⁻¹) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [covariantShift, of_apply, submatrix_apply, id, Equiv.prodCongrRight_apply,
    blockDiagonal_apply]
  have h : y = σ x ↔ x = σ⁻¹ y := by rw [Equiv.Perm.eq_inv_iff_eq, eq_comm]
  simp only [h]

theorem covariantShift_mem_unitaryGroup (σ : Equiv.Perm ι) {W : ι → Matrix c c ℂ}
    (hW : ∀ x, W x ∈ unitaryGroup c ℂ) : covariantShift σ W ∈ unitaryGroup (c × ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, covariantShift_eq, conjTranspose_submatrix,
    submatrix_mul_equiv, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have : (fun x ↦ W x * (W x)ᴴ) = 1 := funext fun x ↦ mem_unitaryGroup_iff.1 (hW x)
  rw [this, blockDiagonal_one, submatrix_id_id]

theorem det_covariantShift (σ : Equiv.Perm ι) (W : ι → Matrix c c ℂ) :
    (covariantShift σ W).det =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ Fintype.card c * ∏ x, (W x).det := by
  rw [covariantShift_eq, det_permute', det_blockDiagonal, Equiv.Perm.sign_prodCongrRight]
  simp [Equiv.Perm.sign_inv]

end Shift

/-! ### The fermion matrix -/

variable {T L : ℕ} [NeZero T] [NeZero L] {c : Type*} [Fintype c] [DecidableEq c]

/-- **The temporal shift** `S₀`, `(S₀ ψ)(t, x) = U₀(t, x) ψ(t + 1, x)`, antiperiodic in time.
Source: `replace` and `detQ`. -/
def timeShift (U₀ : Fin T × Fin L → Matrix c c ℂ) :
    Matrix (c × (Fin T × Fin L)) (c × (Fin T × Fin L)) ℂ :=
  covariantShift (Equiv.prodCongrLeft fun _ ↦ Equiv.addRight 1) fun x ↦
    (if x.1 + 1 = 0 then (-1 : ℂ) else 1) • U₀ x

/-- **The spatial shift** `S₁`, `(S₁ ψ)(t, x) = U₁(t, x) ψ(t, x + 1)`, periodic in space. -/
def spaceShift (U₁ : Fin T × Fin L → Matrix c c ℂ) :
    Matrix (c × (Fin T × Fin L)) (c × (Fin T × Fin L)) ℂ :=
  covariantShift (Equiv.prodCongrRight fun _ ↦ Equiv.addRight 1) U₁

section Matrix

variable {n : Type*} [DecidableEq n]

/-- `X = Γ₁/√r` on spinors, with `Γ₁ = σ₁`. Source: `XYGamma`. -/
def spinX (n : Type*) [DecidableEq n] (r : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  ((√r : ℝ) : ℂ)⁻¹ • fromBlocks 0 1 1 0

/-- `Y = √(1/r + 1) Γ₂` on spinors, with `Γ₂ = σ₂`. Source: `XYGamma` and `algebraXY`. -/
def spinY (n : Type*) [DecidableEq n] (r : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  ((√(1 / r + 1) : ℝ) : ℂ) • fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0

/-- **The Euclidean time evolution operator**
`U_E = 1 - (r/2) (i X (S₁ - S₁†) + (1 - Y) (S₁ - 2 + S₁†))`. Source: `u_e1`. -/
def evolution [Fintype n] (r : ℝ) (S₁ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  1 - ((r : ℂ) / 2) • (Complex.I • (spinX n r * double (S₁ - S₁ᴴ)) +
    (1 - spinY n r) * double (S₁ - (2 : ℂ) • 1 + S₁ᴴ))

/-- The time evolution operator is a boost. -/
theorem evolution_eq_boost [Fintype n] {r : ℝ} (hr : 0 < r) (S₁ : Matrix n n ℂ) :
    evolution r S₁ = boost (evC (√r) S₁) (evQ (√r) S₁) := by
  have h0 : ((√r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have h1 : ((√r : ℝ) : ℂ) ^ 2 = r := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have h2 : (r : ℂ) * ((√(1 / r + 1) : ℝ) : ℂ) = (√r : ℝ) * (√(1 + √r ^ 2) : ℝ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, Real.sq_sqrt hr.le]
    have e1 : 1 + r = r * (1 / r + 1) := by field_simp
    rw [e1, Real.sqrt_mul hr.le, ← mul_assoc, Real.mul_self_sqrt hr.le]
  have h3 : (r : ℂ) * ((√r : ℝ) : ℂ)⁻¹ = (√r : ℝ) := by
    rw [← h1]
    field_simp
  have e2 : 1 - spinY n r = fromBlocks 1 ((((√(1 / r + 1) : ℝ) : ℂ) * Complex.I) • 1)
      (-((((√(1 / r + 1) : ℝ) : ℂ) * Complex.I) • 1)) 1 := by
    rw [spinY, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1
    · simp
    · module
    · module
    · simp
  have e3 : evolution r S₁ = fromBlocks 1 0 0 1 + (-((r : ℂ) / 2)) • (Complex.I •
      (spinX n r * double (S₁ - S₁ᴴ)) +
        (1 - spinY n r) * double (S₁ - (2 : ℂ) • 1 + S₁ᴴ)) := by
    rw [evolution, fromBlocks_one, neg_smul, sub_eq_add_neg]
  rw [e3, e2, boost, evQ_conjTranspose, spinX, double, double, fromBlocks_smul,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add, fromBlocks_smul,
    fromBlocks_add]
  simp only [smul_zero, add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul, smul_mul_assoc,
    Matrix.one_mul, neg_mul, evC, evQ, h1]
  congr 1
  · module
  · match_scalars
    · linear_combination -(Complex.I / 2) * h2 - (Complex.I / 2) * h3
    · linear_combination -(Complex.I / 2) * h2 + (Complex.I / 2) * h3
    · linear_combination Complex.I * h2
  · match_scalars
    · linear_combination (Complex.I / 2) * h2 - (Complex.I / 2) * h3
    · linear_combination (Complex.I / 2) * h2 + (Complex.I / 2) * h3
    · linear_combination -Complex.I * h2
  · module

end Matrix

/-- **The fermion matrix** `Λ = 1 - S₀† U_E`. Source: `fermi_mat1`. -/
def fermionMatrix (r : ℝ) (U₀ U₁ : Fin T × Fin L → Matrix c c ℂ) :
    Matrix ((c × (Fin T × Fin L)) ⊕ (c × (Fin T × Fin L)))
      ((c × (Fin T × Fin L)) ⊕ (c × (Fin T × Fin L))) ℂ :=
  1 - (double (timeShift U₀))ᴴ * evolution r (spaceShift U₁)

omit [NeZero L] in
/-- `det S₀ = (-1)^{N_T N_x N} ∏_x det U₀(x)` on one spinor component. Source: `detS0`. -/
theorem det_timeShift (U₀ : Fin T × Fin L → Matrix c c ℂ) : (timeShift U₀).det =
    (-1) ^ Fintype.card (c × (Fin T × Fin L)) * ∏ x, (U₀ x).det := by
  obtain ⟨T, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos T)).symm⟩
  have h1 : Equiv.Perm.sign (Equiv.addRight (1 : Fin (T + 1))) = (-1) ^ T := by
    have h : Equiv.addRight (1 : Fin (T + 1)) = finRotate (T + 1) := Equiv.ext fun i ↦
      (finRotate_apply i).symm
    rw [h, sign_finRotate, Nat.add_sub_cancel]
  have h2 : ∏ x : Fin (T + 1) × Fin L, (if x.1 + 1 = 0 then (-1 : ℂ) else 1) = (-1) ^ L := by
    rw [Fintype.prod_prod_type]
    have h3 : ∀ t : Fin (T + 1), t + 1 = 0 ↔ t = Fin.last T := fun t ↦ by
      rw [← finRotate_apply, ← finRotate_last (n := T), (finRotate (T + 1)).injective.eq_iff]
    simp [h3, Finset.prod_ite_eq']
  rw [timeShift, det_covariantShift, Equiv.Perm.sign_prodCongrLeft]
  simp only [h1, det_smul, Finset.prod_mul_distrib, Finset.prod_pow, h2, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
  push_cast
  rw [← mul_assoc]
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- **The determinant times the product of the temporal links is nonnegative**:
`det Λ · ∏_x det U₀(x) ≥ 0` for every gauge field with values in `U(N)` and every `r > 0`. The
source proves the reality of `det Λ` under conditions on the temporal links and gives a plausible
reason for the positivity, arXiv:hep-lat/0001011v5, Section III. -/
theorem exists_det_fermionMatrix_mul_eq_ofReal {r : ℝ} (hr : 0 < r)
    {U₀ U₁ : Fin T × Fin L → Matrix c c ℂ} (h₀ : ∀ x, U₀ x ∈ unitaryGroup c ℂ)
    (h₁ : ∀ x, U₁ x ∈ unitaryGroup c ℂ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (fermionMatrix r U₀ U₁).det * ∏ x, (U₀ x).det = ρ := by
  have hS₁ := covariantShift_mem_unitaryGroup (Equiv.prodCongrRight fun _ : Fin T ↦
    Equiv.addRight (1 : Fin L)) h₁
  have hS₀ : timeShift U₀ ∈ unitaryGroup (c × (Fin T × Fin L)) ℂ := by
    refine covariantShift_mem_unitaryGroup _ fun x ↦ ?_
    have := mem_unitaryGroup_iff.1 (h₀ x)
    rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, this]
    split_ifs <;> simp
  obtain ⟨ρ, hρ, h⟩ := exists_det_eq_ofReal (mem_unitaryGroup_iff.1 hS₁)
    (mem_unitaryGroup_iff'.1 hS₁) (Real.sqrt_nonneg r) hS₀
  refine ⟨ρ, hρ, ?_⟩
  rw [← h, det_timeShift, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    fermionMatrix, evolution_eq_boost hr, mul_comm]
  rfl

/-- **The determinant is nonnegative if the product of the determinants of the temporal links is
one**: for `SU(N)` always, and for `U(1)` under the T-condition of the source and under its
GT-condition with total phase zero. -/
theorem exists_det_fermionMatrix_eq_ofReal {r : ℝ} (hr : 0 < r)
    {U₀ U₁ : Fin T × Fin L → Matrix c c ℂ} (h₀ : ∀ x, U₀ x ∈ unitaryGroup c ℂ)
    (h₁ : ∀ x, U₁ x ∈ unitaryGroup c ℂ) (hdet : ∏ x, (U₀ x).det = 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (fermionMatrix r U₀ U₁).det = ρ := by
  have h := exists_det_fermionMatrix_mul_eq_ofReal hr h₀ h₁
  rwa [hdet, mul_one] at h

end TimeEvolutionFermion

end LGT

end
