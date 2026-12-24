/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import LGTLean.Realization.FermionGaussian.MomentumContraction

/-!
# A determinant for the contraction of two pairing states at one momentum

For a complex `n × n` matrix `t` let

`C(t) = [[-t†], [1]] (1 + t t†)⁻¹ [[-t, 1]]`

(`LGT.FermionFock.pairProj`), the orthogonal projection onto the vectors `(-t† y, y)`; its kernel
consists of the vectors `(x, t x)`. For a translation-invariant pairing state this is the matrix
`⟨X_A X_B†⟩` of the operators `X = (c†, c)` at one momentum, where `t` is the value at this momentum
of the Fourier transform of the antisymmetric pairing matrix.

Let `t = [[a, b], [c, d]]` be a matrix for one physical mode and the virtual modes `q`, and `σ` a
matrix for the virtual modes. With `C(t)_{qq}` the block of the virtual modes,

`det(1 + t t†) det(1 + σ σ†) det(1 - C(σ) - C(t)_{qq}) = (-1)^{|q|} (|α|² + |β|²)`,
`α = det(1 + σ† d)`, `β = α a - b adj(1 + σ† d) σ† c`

(`LGT.FermionFock.det_one_sub_pairProj`). This is the algebraic part of the identity between the
determinant of the Gaussian map and the norm of the contracted state of a pair of momenta; the
matrices `α`, `β` are `LGT.FermionFock.bcsAlpha`, `LGT.FermionFock.bcsBeta`.

The left-hand side is, up to sign, the determinant of `[[-S† S, X†], [X, 0]]` for the matrices `S`
and `X` whose rows are those of `[[-t†, 0], [1, 0]]` for the physical and of `[[-t†, 1], [1, σ]]`
for the virtual modes. If the square block of `X` of the virtual modes, whose determinant is
`± ᾱ`, is invertible, the determinant is computed in a basis of the kernel of `X`. Both sides are
continuous in `t`, and `α ≠ 0` for a dense set of multiples of `t`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 2400–2445. The
source obtains the identity from the norm of the output of a Gaussian map.
-/

open Matrix Filter Topology
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

/-! ### The projection -/

section Projection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The projection `C(t)` onto the vectors `(-t† y, y)`.** -/
def pairProj (t : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromRows (-tᴴ) 1 * (1 + t * tᴴ)⁻¹ * (fromRows (-tᴴ) 1)ᴴ

theorem isUnit_one_add_mul_conjTranspose {m : Type*} [Fintype m] (t : Matrix n m ℂ) :
    IsUnit (1 + t * tᴴ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose t)).isUnit

theorem isUnit_one_add_conjTranspose_mul {m : Type*} [Fintype m] (t : Matrix m n ℂ) :
    IsUnit (1 + tᴴ * t).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self t)).isUnit

/-- The projections onto the vectors `(-t† y, y)` and onto the vectors `(x, t x)` add up to `1`. -/
theorem pairProj_add (t : Matrix n n ℂ) :
    pairProj t + fromRows 1 t * (1 + tᴴ * t)⁻¹ * (fromRows 1 t)ᴴ = 1 := by
  set W : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromCols (fromRows (-tᴴ) 1) (fromRows 1 t) with hW
  set D : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks (1 + t * tᴴ)⁻¹ 0 0 (1 + tᴴ * t)⁻¹ with hD
  have h1 : Wᴴ * W = fromBlocks (1 + t * tᴴ) 0 0 (1 + tᴴ * t) := by
    rw [hW, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose]
    simp [fromCols_mul_fromRows, add_comm]
  have h2 : D * (Wᴴ * W) = 1 := by
    rw [h1, hD, fromBlocks_multiply, nonsing_inv_mul _ (isUnit_one_add_mul_conjTranspose t),
      nonsing_inv_mul _ (isUnit_one_add_conjTranspose_mul t)]
    simp
  have h3 : W * (D * Wᴴ) = 1 := mul_eq_one_comm.mp (by rw [Matrix.mul_assoc, h2])
  rw [← h3, hW, hD, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, pairProj]
  simp [Matrix.mul_assoc]

/-- `C(t)` is determined by its action on the vectors `(-t† y, y)` and `(x, t x)`. -/
theorem eq_pairProj {t : Matrix n n ℂ} {C : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (h1 : C * fromRows (-tᴴ) 1 = fromRows (-tᴴ) 1) (h2 : C * fromRows (1 : Matrix n n ℂ) t = 0) :
    C = pairProj t := by
  calc C = C * (pairProj t + fromRows 1 t * (1 + tᴴ * t)⁻¹ * (fromRows 1 t)ᴴ) := by
        rw [pairProj_add, Matrix.mul_one]
    _ = pairProj t := by
        rw [Matrix.mul_add, pairProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul, add_zero]

end Projection

/-! ### A bordered determinant -/

section Bordered

variable {p v s N : Type*} [Fintype p] [DecidableEq p] [Fintype v] [DecidableEq v] [Fintype s]
  [Fintype N] [DecidableEq N]

private theorem det_swap_block (H : Matrix v v ℂ) :
    (fromBlocks H 1 1 (0 : Matrix v v ℂ)).det = (-1) ^ Fintype.card v := by
  have h : fromBlocks H 1 1 (0 : Matrix v v ℂ) = fromBlocks 1 (H - 1) 0 1 *
      fromBlocks (1 : Matrix v v ℂ) 1 1 0 := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul, det_fromBlocks_one₁₁,
    Matrix.one_mul, zero_sub, det_neg, det_one, mul_one]

/-- **The bordered determinant in a basis of the kernel**: if the square block `X_v` of
`X = [X_p, X_v]` is invertible, then
`det [[-S† S, X†], [X, 0]] = (-1)^{|v|} |det X_v|² det(-κ† κ)` with `κ = S_p - S_v X_v⁻¹ X_p`. -/
private theorem det_bordered (Sp : Matrix s p ℂ) (Sv : Matrix s v ℂ) (Xp : Matrix v p ℂ)
    {Xv : Matrix v v ℂ} (h : IsUnit Xv.det) :
    (fromBlocks (-((fromCols Sp Sv)ᴴ * fromCols Sp Sv)) (fromCols Xp Xv)ᴴ (fromCols Xp Xv)
        (0 : Matrix v v ℂ)).det =
      (-1) ^ Fintype.card v * (star Xv.det * Xv.det) *
        (-((Sp - Sv * Xv⁻¹ * Xp)ᴴ * (Sp - Sv * Xv⁻¹ * Xp))).det := by
  set κ := Sp - Sv * Xv⁻¹ * Xp with hκ
  set B := Sv * Xv⁻¹ with hB
  let Y : Matrix (p ⊕ v) (p ⊕ v) ℂ := fromBlocks 1 0 Xp Xv
  have hS : fromCols Sp Sv = fromCols κ B * Y := by
    simp only [Y, fromCols_mul_fromBlocks, hκ, hB, Matrix.mul_one, Matrix.mul_zero, zero_add,
      sub_add_cancel, Matrix.mul_assoc, nonsing_inv_mul _ h]
  have hX : fromCols Xp Xv = fromCols (0 : Matrix v p ℂ) 1 * Y := by
    simp [Y, fromCols_mul_fromBlocks]
  have h1 : fromBlocks (-((fromCols Sp Sv)ᴴ * fromCols Sp Sv)) (fromCols Xp Xv)ᴴ (fromCols Xp Xv)
      (0 : Matrix v v ℂ) = fromBlocks Yᴴ 0 0 1 *
        (fromBlocks (-((fromCols κ B)ᴴ * fromCols κ B)) (fromCols (0 : Matrix v p ℂ) 1)ᴴ
          (fromCols 0 1) (0 : Matrix v v ℂ) * fromBlocks Y 0 0 1) := by
    rw [hS, hX]
    generalize fromCols κ B = Z
    generalize fromCols (0 : Matrix v p ℂ) (1 : Matrix v v ℂ) = Z'
    simp only [fromBlocks_multiply, conjTranspose_mul, Matrix.mul_assoc, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
      zero_add, neg_zero]
  have hY : Y.det = Xv.det := by
    simp only [Y]
    rw [det_fromBlocks_zero₁₂, det_one, one_mul]
  -- the determinant in the adapted basis
  set H : Matrix v v ℂ := -(Bᴴ * B) with hH
  have h2 : (fromBlocks (-((fromCols κ B)ᴴ * fromCols κ B)) (fromCols (0 : Matrix v p ℂ) 1)ᴴ
      (fromCols 0 1) (0 : Matrix v v ℂ)).submatrix (Equiv.sumAssoc p v v).symm
        (Equiv.sumAssoc p v v).symm =
      fromBlocks (-(κᴴ * κ)) (fromCols (-(κᴴ * B)) 0) (fromRows (-(Bᴴ * κ)) 0)
        (fromBlocks H 1 1 0) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      conjTranspose_fromCols_eq_fromRows_conjTranspose]
    ext (i | i | i) (j | j | j) <;> simp [hH]
  have h3 : fromBlocks H 1 1 (0 : Matrix v v ℂ) * fromBlocks 0 1 1 (-H) = 1 := by
    simp [fromBlocks_multiply]
  let := invertibleOfRightInverse _ _ h3
  have h4 : ⅟ (fromBlocks H 1 1 (0 : Matrix v v ℂ)) = fromBlocks 0 1 1 (-H) :=
    invOf_eq_right_inv h3
  rw [h1, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one,
    mul_one, det_conjTranspose, hY, ← det_submatrix_equiv_self (Equiv.sumAssoc p v v).symm, h2,
    det_fromBlocks₂₂, h4, det_swap_block, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.zero_mul, sub_zero]
  ring

/-- Two Gram matrices of opposite sign as a bordered determinant. -/
private theorem det_mul_sub (Rs : Matrix s N ℂ) (Rv : Matrix v N ℂ) {q : Type*} [Fintype q]
    [DecidableEq q] (L : Matrix v q ℂ) (hG : IsUnit (Rsᴴ * Rs + Rvᴴ * Rv).det)
    (hH : IsUnit (Lᴴ * L).det) (hv : Even (Fintype.card v)) :
    (Rsᴴ * Rs + Rvᴴ * Rv).det * (Lᴴ * L).det *
        (L * (Lᴴ * L)⁻¹ * Lᴴ - Rv * (Rsᴴ * Rs + Rvᴴ * Rv)⁻¹ * Rvᴴ).det =
      (-1) ^ Fintype.card N * (fromBlocks (-((fromCols Rs (0 : Matrix s q ℂ))ᴴ * fromCols Rs 0))
        (fromCols Rv L)ᴴ (fromCols Rv L) (0 : Matrix v v ℂ)).det := by
  set G := Rsᴴ * Rs + Rvᴴ * Rv with hGd
  set H := Lᴴ * L with hHd
  let E : Matrix (N ⊕ q) (N ⊕ q) ℂ := fromBlocks (-G) 0 0 H
  let E' : Matrix (N ⊕ q) (N ⊕ q) ℂ := fromBlocks (-G⁻¹) 0 0 H⁻¹
  have hE : E * E' = 1 := by
    simp [E, E', fromBlocks_multiply, mul_nonsing_inv _ hG, mul_nonsing_inv _ hH]
  let := invertibleOfRightInverse _ _ hE
  have hE' : ⅟ E = E' := invOf_eq_right_inv hE
  set X : Matrix v (N ⊕ q) ℂ := fromCols Rv L with hX
  have h1 : (fromBlocks E Xᴴ X (0 : Matrix v v ℂ)).det =
      (-1) ^ Fintype.card N * G.det * H.det * (L * H⁻¹ * Lᴴ - Rv * G⁻¹ * Rvᴴ).det := by
    rw [det_fromBlocks₁₁, hE', zero_sub, det_neg, hv.neg_one_pow, one_mul]
    simp only [E, E', hX, det_fromBlocks_zero₂₁, det_neg, fromCols_mul_fromBlocks,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    rw [neg_add_eq_sub]
  -- completing the square
  let Y : Matrix v (N ⊕ q) ℂ := (1 / 2 : ℂ) • fromCols (-Rv) L
  have h2 : fromBlocks E Xᴴ X (0 : Matrix v v ℂ) = fromBlocks 1 Yᴴ 0 1 *
      (fromBlocks (-((fromCols Rs (0 : Matrix s q ℂ))ᴴ * fromCols Rs 0)) Xᴴ X (0 : Matrix v v ℂ) *
        fromBlocks 1 0 Y 1) := by
    have h3 : E = -((fromCols Rs (0 : Matrix s q ℂ))ᴴ * fromCols Rs 0) + Xᴴ * Y + Yᴴ * X := by
      have h2' : star (1 / 2 : ℂ) = 1 / 2 := by simp
      simp only [E, hX, Y, conjTranspose_smul, h2',
        conjTranspose_fromCols_eq_fromRows_conjTranspose,
        fromRows_mul_fromCols, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_neg,
        conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
        fromBlocks_smul, fromBlocks_neg, fromBlocks_add, hGd, hHd]
      congr 1 <;> module
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [h3]
  rw [h2, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at h1
  simp only [det_one, one_mul, mul_one] at h1
  rw [h1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, (Even.add_self _).neg_one_pow,
    one_mul]

end Bordered

/-! ### The determinant identity -/

section Identity

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- The block of the virtual modes in a matrix for the operators `(c†, c)` of the modes `p ⊕ q`. -/
def virtualPart (C : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) :
    Matrix (q ⊕ q) (q ⊕ q) ℂ :=
  C.submatrix (Sum.map Sum.inr Sum.inr) (Sum.map Sum.inr Sum.inr)

private theorem det_one_sub_eq_bordered (σ : Matrix q q ℂ) (a : Matrix p p ℂ) (b : Matrix p q ℂ)
    (c : Matrix q p ℂ) (d : Matrix q q ℂ) :
    (1 + fromBlocks a b c d * (fromBlocks a b c d)ᴴ).det * (1 + σ * σᴴ).det *
        (1 - pairProj σ - virtualPart (pairProj (fromBlocks a b c d))).det =
      (-1) ^ Fintype.card (p ⊕ q) *
        (fromBlocks (-((fromCols (fromRows (-aᴴ) (1 : Matrix p p ℂ))
            (fromBlocks (-cᴴ) (0 : Matrix p q ℂ) 0 0))ᴴ *
              fromCols (fromRows (-aᴴ) (1 : Matrix p p ℂ)) (fromBlocks (-cᴴ) 0 0 0)))
          (fromCols (fromRows (-bᴴ) (0 : Matrix q p ℂ)) (fromBlocks (-dᴴ) 1 1 σ))ᴴ
          (fromCols (fromRows (-bᴴ) (0 : Matrix q p ℂ)) (fromBlocks (-dᴴ) 1 1 σ))
          (0 : Matrix (q ⊕ q) (q ⊕ q) ℂ)).det := by
  let Rs : Matrix (p ⊕ p) (p ⊕ q) ℂ := fromBlocks (-aᴴ) (-cᴴ) 1 0
  let Rv : Matrix (q ⊕ q) (p ⊕ q) ℂ := fromBlocks (-bᴴ) (-dᴴ) 0 1
  let L : Matrix (q ⊕ q) q ℂ := fromRows 1 σ
  have hG : Rsᴴ * Rs + Rvᴴ * Rv = 1 + fromBlocks a b c d * (fromBlocks a b c d)ᴴ := by
    simp only [Rs, Rv, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add,
      ← fromBlocks_one]
    simp only [conjTranspose_neg, conjTranspose_conjTranspose, conjTranspose_one,
      conjTranspose_zero, neg_mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one,
      Matrix.mul_zero]
    congr 1 <;> abel
  have hH : Lᴴ * L = 1 + σᴴ * σ := by
    simp [L, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have hR : virtualPart (pairProj (fromBlocks a b c d)) = Rv * (Rsᴴ * Rs + Rvᴴ * Rv)⁻¹ * Rvᴴ := by
    have h : (fromRows (-(fromBlocks a b c d)ᴴ) (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ)).submatrix
        (Sum.map Sum.inr Sum.inr) id = Rv := by
      ext (i | i) (j | j) <;> simp [Rv, fromBlocks_conjTranspose, Matrix.one_apply]
    rw [hG, ← h, virtualPart, pairProj]
    rfl
  have hL : 1 - pairProj σ = L * (Lᴴ * L)⁻¹ * Lᴴ := by
    rw [hH, sub_eq_iff_eq_add', pairProj_add]
  have h1 := det_mul_sub Rs Rv L (by rw [hG]; exact isUnit_one_add_mul_conjTranspose _)
    (by rw [hH]; exact isUnit_one_add_conjTranspose_mul _) (by simp)
  rw [← hR, ← hL, hG, hH, ← det_one_add_mul_comm σ σᴴ] at h1
  rw [h1, ← det_submatrix_equiv_self
    ((Equiv.sumAssoc p q q).symm.sumCongr (Equiv.refl (q ⊕ q)))]
  congr 2
  have h2 : (fromCols Rs (0 : Matrix (p ⊕ p) q ℂ)).submatrix id (Equiv.sumAssoc p q q).symm =
      fromCols (fromRows (-aᴴ) (1 : Matrix p p ℂ)) (fromBlocks (-cᴴ) 0 0 0) := by
    ext (i | i) (j | j | j) <;> simp [Rs]
  have h3 : (fromCols Rv L).submatrix id (Equiv.sumAssoc p q q).symm =
      fromCols (fromRows (-bᴴ) (0 : Matrix q p ℂ)) (fromBlocks (-dᴴ) 1 1 σ) := by
    ext (i | i) (j | j | j) <;> simp [Rv, L]
  rw [← h2, ← h3]
  ext (i | i) (j | j) <;> rfl

variable [Unique p]

private theorem det_one_sub_pairProj_of_ne_zero (σ : Matrix q q ℂ) (a : Matrix p p ℂ)
    (b : Matrix p q ℂ) (c : Matrix q p ℂ) (d : Matrix q q ℂ) (h : (1 + σᴴ * d).det ≠ 0) :
    (1 + fromBlocks a b c d * (fromBlocks a b c d)ᴴ).det * (1 + σ * σᴴ).det *
        (1 - pairProj σ - virtualPart (pairProj (fromBlocks a b c d))).det =
      (-1) ^ Fintype.card q * (star (1 + σᴴ * d).det * (1 + σᴴ * d).det *
        (1 + star ((a - b * (1 + σᴴ * d)⁻¹ * σᴴ * c) default default) *
          (a - b * (1 + σᴴ * d)⁻¹ * σᴴ * c) default default)) := by
  set M := 1 + σᴴ * d with hM
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hM' : Mᴴ = 1 + dᴴ * σ := by simp [hM, conjTranspose_mul]
  have hMu' : IsUnit Mᴴ.det := by rw [det_conjTranspose]; exact hMu.star
  set Xv : Matrix (q ⊕ q) (q ⊕ q) ℂ := fromBlocks (-dᴴ) 1 1 σ with hXv
  -- the determinant and the inverse of the square block
  have hdet : Xv.det = (-1) ^ Fintype.card q * star M.det := by
    have h1 : Xv = fromBlocks 1 (-dᴴ) 0 1 * fromBlocks 0 Mᴴ 1 σ := by
      rw [hXv, fromBlocks_multiply, hM']
      simp
    have h2 : fromBlocks 0 Mᴴ 1 σ = fromBlocks Mᴴ 0 0 1 *
        fromBlocks (0 : Matrix q q ℂ) 1 1 σ := by simp [fromBlocks_multiply]
    have h3 : (fromBlocks (0 : Matrix q q ℂ) 1 1 σ).det = (-1) ^ Fintype.card q := by
      rw [← det_submatrix_equiv_self (Equiv.sumComm q q)]
      have h4 : (fromBlocks (0 : Matrix q q ℂ) 1 1 σ).submatrix (Equiv.sumComm q q)
          (Equiv.sumComm q q) = fromBlocks σ 1 1 0 := by
        ext (i | i) (j | j) <;> rfl
      rw [h4, det_swap_block]
    rw [h1, h2, det_mul, det_mul, h3, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
      det_conjTranspose]
    simp [mul_comm]
  have hXu : IsUnit Xv.det := by
    rw [hdet]
    exact ((isUnit_one.neg).pow _).mul hMu.star
  let Z : Matrix (q ⊕ q) p ℂ := fromRows (σ * Mᴴ⁻¹ * bᴴ) (-(Mᴴ⁻¹ * bᴴ))
  have hZ : Xv⁻¹ * fromRows (-bᴴ) (0 : Matrix q p ℂ) = Z := by
    have h1 : Xv * Z = fromRows (-bᴴ) 0 := by
      have h2 : dᴴ * (σ * Mᴴ⁻¹ * bᴴ) + Mᴴ⁻¹ * bᴴ = bᴴ := by
        calc _ = Mᴴ * Mᴴ⁻¹ * bᴴ := by
              nth_rw 3 [hM']
              simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
              abel
          _ = bᴴ := by rw [mul_nonsing_inv _ hMu', Matrix.one_mul]
      rw [hXv, fromBlocks_mul_fromRows]
      congr 1
      · rw [Matrix.neg_mul, Matrix.one_mul, ← neg_add, h2]
      · simp [Matrix.mul_assoc]
    rw [← h1, ← Matrix.mul_assoc, nonsing_inv_mul _ hXu, Matrix.one_mul]
  set g := a - b * M⁻¹ * σᴴ * c with hg
  have hκ : fromRows (-aᴴ) (1 : Matrix p p ℂ) - fromBlocks (-cᴴ) (0 : Matrix p q ℂ) 0 0 * Xv⁻¹ *
      fromRows (-bᴴ) (0 : Matrix q p ℂ) = fromRows (-gᴴ) 1 := by
    rw [Matrix.mul_assoc, hZ, fromBlocks_mul_fromRows]
    have h1 : gᴴ = aᴴ - cᴴ * (σ * Mᴴ⁻¹ * bᴴ) := by
      rw [hg, conjTranspose_sub]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
        Matrix.mul_assoc]
    ext (i | i) j
    · simp [h1, sub_eq_neg_add, add_comm]
    · simp
  rw [det_one_sub_eq_bordered, det_bordered _ _ _ hXu, hκ, hdet]
  have h5 : (-((fromRows (-gᴴ) (1 : Matrix p p ℂ))ᴴ * fromRows (-gᴴ) (1 : Matrix p p ℂ))).det =
      -(1 + star (g default default) * g default default) := by
    rw [det_unique, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp [Matrix.mul_apply, mul_comm, add_comm]
  have h6 : ((-1 : ℂ) ^ Fintype.card q) * (-1) ^ Fintype.card q = 1 := by
    rw [← pow_add, (Even.add_self _).neg_one_pow]
  have h7 : star ((-1 : ℂ) ^ Fintype.card q) = (-1) ^ Fintype.card q := by simp
  rw [h5, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique, pow_add, pow_one, star_mul',
    h7, star_star, pow_add, h6]
  linear_combination ((-1 : ℂ) ^ Fintype.card q * (star M.det * M.det) *
    (1 + star (g default default) * g default default)) * h6

/-- **The determinant of the contraction at one momentum**:
`det(1 + t t†) det(1 + σ σ†) det(1 - C(σ) - C(t)_{qq}) = (-1)^{|q|} (|α|² + |β|²)`
with `α = det(1 + σ† d)` and `β = α a - b adj(1 + σ† d) σ† c`, for all matrices `t` and `σ`.
Source: arXiv:1507.08837, lines 2400–2445. -/
theorem det_one_sub_pairProj (σ : Matrix q q ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (1 + t * tᴴ).det * (1 + σ * σᴴ).det *
        (1 - pairProj σ - virtualPart (pairProj t)).det =
      (-1) ^ Fintype.card q * (star (bcsAlpha σ t) * bcsAlpha σ t +
        star (bcsBeta σ t (-tᵀ) default default) * bcsBeta σ t (-tᵀ) default default) := by
  have key : ∀ t : Matrix (p ⊕ q) (p ⊕ q) ℂ, bcsAlpha σ t ≠ 0 →
      (1 + t * tᴴ).det * (1 + σ * σᴴ).det *
          (1 - pairProj σ - virtualPart (pairProj t)).det =
        (-1) ^ Fintype.card q * (star (bcsAlpha σ t) * bcsAlpha σ t +
          star (bcsBeta σ t (-tᵀ) default default) * bcsBeta σ t (-tᵀ) default default) := by
    intro t h
    have h1 := det_one_sub_pairProj_of_ne_zero σ t.toBlocks₁₁ t.toBlocks₁₂ t.toBlocks₂₁
      t.toBlocks₂₂ h
    rw [fromBlocks_toBlocks] at h1
    have h2 : (-tᵀ).toBlocks₁₂ᵀ = -t.toBlocks₂₁ := rfl
    rw [h1, bcsBeta_eq_smul h, h2, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.smul_apply,
      smul_eq_mul, star_mul', bcsAlpha]
    ring
  obtain ⟨P, hP⟩ := exists_polynomial_bcsAlpha σ t
  have hP0 : P ≠ 0 := by
    rintro rfl
    have h := hP 0
    rw [bcsAlpha_zero_smul, Polynomial.eval_zero] at h
    exact zero_ne_one h
  have hd : Dense {s : ℂ | P.IsRoot s}ᶜ :=
    (Polynomial.finite_setOfPred_isRoot hP0).countable.dense_compl ℝ
  have hs : Continuous fun s : ℂ ↦ s ^ 2 • t := (continuous_pow 2).smul continuous_const
  have hs' : Continuous fun s : ℂ ↦ 1 + (s ^ 2 • t) * (s ^ 2 • t)ᴴ :=
    continuous_const.add (hs.matrix_mul hs.matrix_conjTranspose)
  have hinv : Continuous fun s : ℂ ↦ (1 + (s ^ 2 • t) * (s ^ 2 • t)ᴴ)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hs'.matrix_det.inv₀ fun s ↦ (isUnit_one_add_mul_conjTranspose _).ne_zero).smul
      hs'.matrix_adjugate
  have hR : Continuous fun s : ℂ ↦
      fromRows (-(s ^ 2 • t)ᴴ) (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with i | i
    · exact (hs.matrix_conjTranspose.neg).matrix_elem i j
    · exact continuous_const
  have hC : Continuous fun s : ℂ ↦ pairProj (s ^ 2 • t) :=
    (hR.matrix_mul hinv).matrix_mul hR.matrix_conjTranspose
  have hα : Continuous fun s : ℂ ↦ bcsAlpha σ (s ^ 2 • t) := by
    simp only [← hP]
    exact P.continuous
  have hβ : Continuous fun s : ℂ ↦ bcsBeta σ (s ^ 2 • t) (-(s ^ 2 • t)ᵀ) default default := by
    have h := continuous_bcsBeta σ t (-tᵀ) default default
    simpa only [transpose_smul, smul_neg] using h
  have h1 := Continuous.ext_on hd
    ((hs'.matrix_det.mul continuous_const).mul
      (continuous_const.sub (hC.matrix_submatrix _ _)).matrix_det)
    (continuous_const.mul ((hα.star.mul hα).add (hβ.star.mul hβ)))
    fun s hs ↦ key (s ^ 2 • t) (by rw [← hP]; exact hs)
  have h2 := congrFun h1 1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.star_apply, one_pow, one_smul] at h2
  simpa only [virtualPart] using h2

end Identity

end FermionFock

end LGT
