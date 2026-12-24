/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianU1ParentHamiltonian
import LGTLean.Realization.FermionGaussian.GaussianMapDeterminant

/-!
# The dispersion relation of the staggered `U(1)` state as a determinant

Let `|F⟩` be the Gaussian state of one vertex, in the order of the modes in which it does not depend
on the sublattice, `D` the `16 × 16` block of the virtual modes in its Majorana covariance matrix
and `G_in(k)` the covariance matrix of the bonds at the momentum `k`. For every `5 × 4` matrix `T`
and every momentum,

`det(D - G_in(k)) = E(k) / (256 γ)`, `E(k) = |α(k)|² + |β(k)|²`, `γ = (⟨F|F⟩ / 2⁸)²`,
`⟨F|F⟩ = det(1 + T† T)`

(`LGT.FermionicPEPS.StaggeredU1.det_fiducialBlock_sub`). The source has the constant `γ`, which it
does not compute. The factor `2⁸` belongs to the formula for the norm of the output of a Gaussian
map, which contains `Pf((D - G_in) / 2)`; the source prints it without the `1/2`.

The matrix that enters the Gaussian map of the library is `D + G_in(k)`
(`docs/paper-gaps/zc17_gaussian_map_sign.tex`). Its determinant is the same
(`LGT.FermionicPEPS.StaggeredU1.det_fiducialBlock_add`), because the symbol of the bonds is unitary
and the change `S(k) ↦ -S(k)` leaves `α` invariant and changes the sign of `β`.

At a momentum with `-k = k` the function `β` vanishes and `det(D - G_in(k)) = |α̃(k)|⁴ / (256 γ)`
(`LGT.FermionicPEPS.StaggeredU1.det_fiducialBlock_sub_of_neg_eq`).

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`),
Statement `th:dispersion`, lines 991–996, and its proof, lines 2400–2445.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace StaggeredU1

open FermionFock

variable {L : ℕ}

/-! ### The state of one vertex -/

/-- The pairing of one vertex, in the order matter, `a₁, …, a₄`, `b₁, …, b₄`, in which it does not
depend on the sublattice (`LGT.FermionicPEPS.StaggeredU1.pairMatrix_modeLabel`). -/
def fiducialPairing (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Matrix (Unit ⊕ (Fin 4 ⊕ Fin 4)) (Unit ⊕ (Fin 4 ⊕ Fin 4)) ℂ :=
  fromBlocks 0 (fromCols 0 (matterRow T)) 0 (fromBlocks 0 (virtualBlock T) 0 0)

/-- **The block `D`** of the virtual modes in the Majorana covariance matrix of the state of one
vertex. Source: arXiv:1507.08837, `gaussm`, lines 2209–2227. -/
def fiducialBlock (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Matrix ((Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 4)) ((Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 4)) ℂ :=
  (covSplit (gaussianState (fiducialPairing T))).toBlocks₂₂

theorem fiducialPairing_sub_transpose (T : Matrix (Fin 5) (Fin 4) ℂ) :
    fiducialPairing T - (fiducialPairing T)ᵀ =
      bipartiteSymbol (matterRow T) (virtualBlock T) := by
  ext (i | i | i) (j | j | j) <;> simp [fiducialPairing, bipartiteSymbol]

/-- `1 + T† T = 1 + u† u + τ† τ`. -/
private theorem conjTranspose_mul_self_eq (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Tᴴ * T = (matterRow T)ᴴ * matterRow T + (virtualBlock T)ᴴ * virtualBlock T := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 4), matterRow, virtualBlock]

/-- The determinant of the normalization of the pairing of one vertex. -/
theorem det_one_add_bipartiteSymbol (T : Matrix (Fin 5) (Fin 4) ℂ) :
    (1 + bipartiteSymbol (matterRow T) (virtualBlock T) *
      (bipartiteSymbol (matterRow T) (virtualBlock T))ᴴ).det = (1 + Tᴴ * T).det ^ 2 := by
  set u := matterRow T with hu
  set τ := virtualBlock T with hτ
  let W : Matrix (Unit ⊕ Fin 4) (Fin 4) ℂ := fromRows u τ
  have hW : Wᴴ * W = Tᴴ * T := by
    rw [conjTranspose_mul_self_eq, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows]
  have h1 : (1 + bipartiteSymbol u τ * (bipartiteSymbol u τ)ᴴ).submatrix
      (Equiv.sumAssoc Unit (Fin 4) (Fin 4)) (Equiv.sumAssoc Unit (Fin 4) (Fin 4)) =
        fromBlocks (1 + W * Wᴴ) 0 0 (1 + Wᵀ * Wᵀᴴ) := by
    have h2 : (bipartiteSymbol u τ).submatrix (Equiv.sumAssoc Unit (Fin 4) (Fin 4))
        (Equiv.sumAssoc Unit (Fin 4) (Fin 4)) = fromBlocks 0 W (-Wᵀ) 0 := by
      ext ((i | i) | i) ((j | j) | j) <;> simp [bipartiteSymbol, W]
    rw [submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_one_equiv,
      ← submatrix_mul_equiv _ _ _ (Equiv.sumAssoc Unit (Fin 4) (Fin 4)), ← conjTranspose_submatrix,
      h2, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]
    simp
  have h3 : 1 + Wᵀ * Wᵀᴴ = (1 + Wᴴ * W)ᵀ := by
    rw [transpose_add, transpose_one, transpose_mul]
    rfl
  rw [← det_submatrix_equiv_self (Equiv.sumAssoc Unit (Fin 4) (Fin 4)), h1, det_fromBlocks_zero₂₁,
    h3, det_transpose, det_one_add_mul_comm, hW, sq]

/-- **The norm of the state of one vertex**, `⟨F|F⟩ = det(1 + T† T)`. -/
theorem fockInner_fiducial (T : Matrix (Fin 5) (Fin 4) ℂ) :
    fockInner _ (gaussianState (fiducialPairing T)) (gaussianState (fiducialPairing T)) =
      (1 + Tᴴ * T).det := by
  open scoped ComplexOrder in
  have h0 : 0 ≤ (1 + Tᴴ * T).det :=
    (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self T)).det_pos.le
  rw [eq_ofReal_sqrt_re_sq (fockInner_self_nonneg _), eq_ofReal_sqrt_re_sq h0,
    fockInner_gaussianState_sq, det_one_add_mul_comm, fiducialPairing_sub_transpose,
    det_one_add_bipartiteSymbol]

/-- **The constant `γ = (⟨F|F⟩ / 2⁸)²`** of the source, `⟨F|F⟩ = det(1 + T† T)`. Source:
arXiv:1507.08837, lines 2412–2430, where it is not computed. -/
def gammaConst (T : Matrix (Fin 5) (Fin 4) ℂ) : ℂ :=
  ((1 + Tᴴ * T).det / 2 ^ 8) ^ 2

theorem gammaConst_ne_zero (T : Matrix (Fin 5) (Fin 4) ℂ) : gammaConst T ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (isUnit_one_add_conjTranspose_mul T).ne_zero (by norm_num))

/-! ### The covariance matrices at a momentum -/

variable [NeZero L]

/-- The virtual block of the covariance matrix of all vertices is `D` at every momentum. -/
theorem covMomentumSplit_torusVertexMatrix (s : ZMod L × ZMod L → ℤˣ)
    (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    (covMomentumSplit (matterModes L) (virtualModes s) (gaussianState (torusVertexMatrix s T))
      χ).toBlocks₂₂ = fiducialBlock T := by
  rw [covMomentumSplit, covMomentum_gaussianState (isBlockCirculant_torusVertexMatrix s T),
    fiducialBlock, covSplit, covMajorana_gaussianState, fiducialPairing_sub_transpose,
    ← siteSymbol_torusVertexMatrix s T χ]

theorem conjTranspose_bondMomentum (χ : AddChar (ZMod L × ZMod L) ℂ) :
    (bondMomentum χ)ᴴ = -bondMomentum χ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bondMomentum, AddChar.star_apply_eq]

section

variable {s : ZMod L × ZMod L → ℤˣ} (h₁ : ∀ x, s (x + (1, 0)) = -s x)
  (h₂ : ∀ x, s (x + (0, 1)) = -s x)

include h₁ h₂

/-- The covariance matrix `G_in(χ)` of the bonds. -/
theorem covMomentum_torusBondMatrix (χ : AddChar (ZMod L × ZMod L) ℂ) :
    covMomentum (virtualModes s) (gaussianState (torusBondMatrix L)) χ =
      pairCov (fromBlocks (bondMomentum χ)ᴴ 0 0 (bondMomentum χ)ᴴ) := by
  rw [covMomentum_gaussianState (isBlockCirculant_torusBondMatrix h₁ h₂),
    ← bondSymbol_torusBondMatrix h₁ h₂]

end

/-! ### The determinant -/

private theorem bond_mul_conjTranspose (χ : AddChar (ZMod L × ZMod L) ℂ) :
    fromBlocks (bondMomentum χ)ᴴ 0 0 (bondMomentum χ)ᴴ *
      (fromBlocks (bondMomentum χ)ᴴ 0 0 (bondMomentum χ)ᴴ)ᴴ = 1 := by
  have h : (bondMomentum χ)ᴴ * bondMomentum χ = 1 := by
    rw [conjTranspose_bondMomentum]
    exact mul_eq_one_comm.mp (bondMomentum_mul_self χ)
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [h]

/-- The determinant for the bonds `ε S(χ)` with a sign `ε`. -/
private theorem det_fiducialBlock_add_pairCov (T : Matrix (Fin 5) (Fin 4) ℂ)
    (χ : AddChar (ZMod L × ZMod L) ℂ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    (fiducialBlock T + pairCov (ε • fromBlocks (bondMomentum χ)ᴴ 0 0 (bondMomentum χ)ᴴ)).det =
      bcsEnergy (alpha T) (beta T) χ / (256 * gammaConst T) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεs : star ε = ε := by rcases hε with rfl | rfl <;> simp
  set t := bipartiteSymbol (matterRow T) (virtualBlock T) with ht
  set σ := fromBlocks (bondMomentum χ)ᴴ 0 0 (bondMomentum χ)ᴴ with hσ
  have hS : ε • σ = fromBlocks (ε • (bondMomentum χ)ᴴ) 0 0 (ε • (bondMomentum χ)ᴴ) := by
    rw [hσ, fromBlocks_smul, smul_zero]
  have hSS : (ε • (bondMomentum χ)ᴴ)ᴴ = ε • bondMomentum χ := by
    rw [conjTranspose_smul, conjTranspose_conjTranspose, hεs]
  have hρ : (ε • (bondMomentum χ)ᴴ)ᴴ * (ε • -bondMomentum χ) = 1 := by
    rw [hSS, smul_mul_smul_comm, hε2, one_smul, bondMomentum_mul_self]
  have hN : ε • -bondMomentum χ + (virtualBlock T)ᵀ * (ε • (bondMomentum χ)ᴴ)ᴴ * virtualBlock T =
      ε • virtualMomentum T χ := by
    rw [hSS, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, virtualMomentum, sub_eq_neg_add]
  have h4 : ε ^ 4 = 1 := by linear_combination (ε * ε + 1) * hε2
  have hdet : (ε • (bondMomentum χ)ᴴ)ᴴ.det = 1 := by
    rw [hSS, det_smul, det_bondMomentum, Fintype.card_fin, h4, mul_one]
  have hα : bcsAlpha (ε • σ) t = alpha T χ := by
    rw [hS, ht, bcsAlpha_bipartite hρ, hdet, one_mul, hN, det_smul, Fintype.card_fin, h4, one_mul,
      alpha]
  have ht' : -tᵀ = t := by
    rw [ht, ← fiducialPairing_sub_transpose, transpose_sub, transpose_transpose, neg_sub]
  have hβ : bcsBeta (ε • σ) t (-tᵀ) default default = ε ^ 3 * beta T (-χ) := by
    rw [ht', hS, ht, bcsBeta_bipartite hρ, hdet, one_smul, hN, adjugate_smul, Fintype.card_fin,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, beta, neg_neg,
      Matrix.mul_assoc]
    rfl
  have h1 := det_pairCov_add (ε • σ) t
  have h5 : (1 + ε • σ * (ε • σ)ᴴ).det = 2 ^ 8 := by
    have h6 : (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) + 1 = (2 : ℂ) • 1 := by module
    rw [conjTranspose_smul, hεs, smul_mul_smul_comm, hε2, one_smul, hσ, bond_mul_conjTranspose, h6,
      det_smul, det_one, mul_one]
    rfl
  have h7 : fiducialBlock T =
      ((pairCov t).submatrix (modeSplit Unit (Fin 4 ⊕ Fin 4))
        (modeSplit Unit (Fin 4 ⊕ Fin 4))).toBlocks₂₂ := by
    rw [fiducialBlock, covSplit, covMajorana_gaussianState, fiducialPairing_sub_transpose]
  have h8 : star (ε ^ 3 * beta T (-χ)) * (ε ^ 3 * beta T (-χ)) =
      star (beta T χ) * beta T χ := by
    rw [beta_neg, star_mul', star_pow, hεs, star_neg]
    linear_combination (star (beta T χ) * beta T χ) * (ε ^ 2 * h4 + hε2)
  have hE : ((bcsEnergy (alpha T) (beta T) χ : ℝ) : ℂ) =
      star (alpha T χ) * alpha T χ + star (beta T χ) * beta T χ := by
    simp only [bcsEnergy, RCLike.star_def, Complex.conj_mul', Complex.ofReal_add,
      Complex.ofReal_pow]
  have hc : (Fintype.card (Fin 4 ⊕ Fin 4)) = 8 := rfl
  rw [← h7, hα, hβ, h8, ← hE, h5, ht, det_one_add_bipartiteSymbol, hc] at h1
  have h10 : 256 * gammaConst T ≠ 0 := mul_ne_zero (by norm_num) (gammaConst_ne_zero T)
  rw [eq_div_iff h10, gammaConst]
  linear_combination (1 / 2 ^ 16 : ℂ) * h1

section

variable {s : ZMod L × ZMod L → ℤˣ} (h₁ : ∀ x, s (x + (1, 0)) = -s x)
  (h₂ : ∀ x, s (x + (0, 1)) = -s x) (T : Matrix (Fin 5) (Fin 4) ℂ)
  (χ : AddChar (ZMod L × ZMod L) ℂ)

include h₁ h₂

/-- **The determinant of the Gaussian map is the dispersion relation**,
`det(D + G_in(k)) = E(k) / (256 γ)`, with the sign of `G_in` for which `D + G_in` is the matrix in
the Gaussian map. Source: arXiv:1507.08837, Statement `th:dispersion`, lines 991–996 and
2400–2445. -/
theorem det_fiducialBlock_add :
    (fiducialBlock T +
        covMomentum (virtualModes s) (gaussianState (torusBondMatrix L)) χ).det =
      bcsEnergy (alpha T) (beta T) χ / (256 * gammaConst T) := by
  have h := det_fiducialBlock_add_pairCov T χ (Or.inl rfl)
  rwa [one_smul, ← covMomentum_torusBondMatrix h₁ h₂] at h

/-- **The dispersion relation as the printed determinant**: `det(D - G_in(k)) = E(k) / (256 γ)`
with `E = |α|² + |β|²` and `γ = (det(1 + T† T) / 2⁸)²`, for every `T` and every momentum. Source:
arXiv:1507.08837, Statement `th:dispersion`, lines 991–996 and 2400–2445. -/
theorem det_fiducialBlock_sub :
    (fiducialBlock T -
        covMomentum (virtualModes s) (gaussianState (torusBondMatrix L)) χ).det =
      bcsEnergy (alpha T) (beta T) χ / (256 * gammaConst T) := by
  have h := det_fiducialBlock_add_pairCov T χ (Or.inr rfl)
  rwa [neg_one_smul, pairCov_neg_of_unitary (bond_mul_conjTranspose χ), ← sub_eq_add_neg,
    ← covMomentum_torusBondMatrix h₁ h₂] at h

/-- **The determinant at an unpaired momentum**: `det(D - G_in(k)) = |α̃(k)|⁴ / (256 γ)` if
`-k = k`. Source: arXiv:1507.08837, lines 2436–2445. -/
theorem det_fiducialBlock_sub_of_neg_eq (hχ : -χ = χ) :
    (fiducialBlock T -
        covMomentum (virtualModes s) (gaussianState (torusBondMatrix L)) χ).det =
      (‖alphaUnpaired T χ‖ ^ 4 : ℝ) / (256 * gammaConst T) := by
  have hβ : beta T χ = 0 := self_eq_neg.mp ((congrArg (beta T) hχ).symm.trans (beta_neg T χ))
  rw [det_fiducialBlock_sub h₁ h₂, bcsEnergy, hβ, norm_zero, ← alphaUnpaired_sq T hχ, norm_pow]
  congr 2
  ring

end

end StaggeredU1

end FermionicPEPS

end LGT
