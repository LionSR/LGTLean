/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.BlockCirculant
import LGTLean.Realization.FermionGaussian.Contraction
import LGTLean.Realization.FermionGaussian.DirectSum

/-!
# The Gaussian map in momentum space

Let `K` be a finite abelian group of translations and let the modes be `e (x, i)`, the mode `i` of
the site `x ∈ K`. For a translation-invariant vector `v` the Majorana covariance matrix is
block-circulant, and its symbol at a momentum `χ`

`G(χ)_{ab} = Σ_x χ(-x) Γ_{(x,a),(0,b)}`

(`LGT.FermionFock.covMomentum`) is the source's `G(k) = (i/2) ⟨[d_{k,a}, d†_{k,b}]⟩`. It satisfies
`G(-χ) = \bar{G(χ)}`, `G(χ)† = -G(χ)`, and for a Gaussian vector `G(χ)² = -1`.

**The Gaussian map in momentum space.** Let `Ψ` be a translation-invariant Gaussian vector of
physical and virtual modes and `ω` one of the virtual modes. With the blocks of the symbol of `Ψ`,

* `⟨ω|Ψ⟩ ≠ 0` if and only if `D(χ) + G_in(χ)` is invertible for every momentum
  (`LGT.FermionFock.IsGaussian.contract_ne_zero_iff_momentum`);
* in that case
  `G_out(χ) = A(χ) - B(χ) (D(χ) + G_in(χ))⁻¹ C(χ)`, `C(χ) = -B(-χ)ᵀ`
  (`LGT.FermionFock.IsGaussian.covMomentum_contract`);
* `‖⟨ω|Ψ⟩‖⁴ = ‖Ψ‖⁴ ‖ω‖⁴ ∏_χ det((1 - G_in(χ) D(χ))/2)`
  (`LGT.FermionFock.IsGaussian.contract_norm_sq_momentum`).

If `Ψ` is a product over the sites of copies of one Gaussian state, with the covariance matrix
`[[A, B], [-Bᵀ, D]]`, the blocks do not depend on the momentum and this is the source's

`G_out(χ) = A + B (D + G_in(χ))⁻¹ Bᵀ`

(`LGT.FermionFock.IsGaussian.covMomentum_contract_of_product`).

**Local fix (sign of `G_in`):** the source prints `D - G_in(k)` in `eq:Gaussian_map` and `ddef`. As
in real space the sign is `+`; see `docs/paper-gaps/zc17_gaussian_map_sign.tex`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the covariance matrices
of fermionic Gaussian states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 663–705
(`FT_Majorana`, `Gamma_k`, `Psym`) and 2197–2298 (`eq:Gaussian_map`, `ddef`). The source treats the
square lattice with one physical mode at a site; here the group of translations and the numbers of
modes are arbitrary.

## Main definitions

* `LGT.FermionFock.siteModes` — the Majorana operators site by site.
* `LGT.FermionFock.IsTranslationInvariant` — vectors with a translation-invariant covariance
  matrix.
* `LGT.FermionFock.covMomentum` — the covariance matrix `G(χ)` at a momentum.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionFock

variable {K p q m k n : Type*}

/-- **The Majorana operators site by site**, for modes `e (x, i)` labelled by a site `x` and an
index `i`. -/
def siteModes (e : K × p ≃ n) : K × (p ⊕ p) ≃ n ⊕ n :=
  (Equiv.prodSumDistrib K p p).trans (e.sumCongr e)

@[simp]
theorem siteModes_inl (e : K × p ≃ n) (x : K) (i : p) :
    siteModes e (x, Sum.inl i) = Sum.inl (e (x, i)) :=
  rfl

@[simp]
theorem siteModes_inr (e : K × p ≃ n) (x : K) (i : p) :
    siteModes e (x, Sum.inr i) = Sum.inr (e (x, i)) :=
  rfl

/-- **The physical and the virtual modes of a site together.** -/
def sumModes (e : K × p ≃ m) (f : K × q ≃ k) : K × (p ⊕ q) ≃ m ⊕ k :=
  (Equiv.prodSumDistrib K p q).trans (e.sumCongr f)

section Permutation

variable [Fintype n] [DecidableEq n]

/-- A permutation of the modes permutes the Majorana covariance matrix. -/
theorem covMajorana_secondQ_perm (σ : Equiv.Perm n) {v : Fock n} (hv : v ≠ 0) :
    (covMajorana (secondQ ((1 : Matrix n n ℂ).submatrix id σ) v)).submatrix (σ.sumCongr σ)
      (σ.sumCongr σ) = covMajorana v := by
  have hU : (1 : Matrix n n ℂ).submatrix id σ * ((1 : Matrix n n ℂ).submatrix id σ)ᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.mul_one,
      submatrix_id_id]
  have hO : majoranaRotation ((1 : Matrix n n ℂ).submatrix id σ) =
      (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ).submatrix id (σ.sumCongr σ) := by
    ext (i | i) (j | j) <;> by_cases h : i = σ j <;>
      simp [majoranaRotation, Matrix.one_apply, h]
  rw [covMajorana_secondQ hU hv, hO, transpose_submatrix, transpose_one]
  ext A B
  rw [submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single B]
  · rw [Matrix.mul_apply, Finset.sum_eq_single A]
    · rw [submatrix_apply, submatrix_apply, id, id, Matrix.one_apply_eq, Matrix.one_apply_eq,
        one_mul, mul_one]
    · intro C _ hC
      rw [submatrix_apply, id, Matrix.one_apply_ne, zero_mul]
      exact fun h ↦ hC ((σ.sumCongr σ).injective h).symm
    · simp
  · intro C _ hC
    rw [submatrix_apply, id, Matrix.one_apply_ne, mul_zero]
    exact fun h ↦ hC ((σ.sumCongr σ).injective h)
  · simp

end Permutation

section Invariance

variable [AddCommGroup K] [Fintype n] [DecidableEq n]

/-- **A vector with a translation-invariant covariance matrix**: the correlations of the Majorana
operators depend on the difference of the sites only. For a Gaussian vector this says that every
translation multiplies it by a number (`LGT.FermionFock.IsGaussian.isTranslationInvariant_iff`). -/
def IsTranslationInvariant (e : K × p ≃ n) (v : Fock n) : Prop :=
  ((covMajorana v).submatrix (siteModes e) (siteModes e)).IsBlockCirculant

omit [Fintype n] [DecidableEq n] in
/-- The translation by `z` as a permutation of the modes. -/
def translateModes (e : K × p ≃ n) (z : K) : Equiv.Perm n :=
  e.symm.trans (((Equiv.addLeft z).prodCongr (Equiv.refl p)).trans e)

/-- **A vector that every translation multiplies by a number has a translation-invariant covariance
matrix.** -/
theorem isTranslationInvariant_of_secondQ (e : K × p ≃ n) {v : Fock n} (hv : v ≠ 0)
    (h : ∀ z, ∃ a : ℂ,
      secondQ ((1 : Matrix n n ℂ).submatrix id (translateModes e z)) v = a • v) :
    IsTranslationInvariant e v := by
  intro z x y A B
  obtain ⟨a, ha⟩ := h z
  have hU : (1 : Matrix n n ℂ).submatrix id (translateModes e z) *
      ((1 : Matrix n n ℂ).submatrix id (translateModes e z))ᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.mul_one,
      submatrix_id_id]
  have ha0 : a ≠ 0 := fun h0 ↦ secondQ_ne_zero hU hv (by rw [ha, h0, zero_smul])
  have h1 := covMajorana_secondQ_perm (translateModes e z) hv
  rw [ha, covMajorana, expect_smul ha0] at h1
  have h2 := congrFun₂ h1 (siteModes e (x, A)) (siteModes e (y, B))
  have h3 : ∀ x A, (translateModes e z).sumCongr (translateModes e z) (siteModes e (x, A)) =
      siteModes e (z + x, A) := by
    rintro x (i | i) <;> simp [translateModes]
  rw [submatrix_apply, h3, h3] at h2
  exact h2

/-- **For a Gaussian vector the covariance matrix is translation-invariant if and only if every
translation multiplies the vector by a number.** -/
theorem IsGaussian.isTranslationInvariant_iff (e : K × p ≃ n) {v : Fock n} (hv : IsGaussian v) :
    IsTranslationInvariant e v ↔ ∀ z, ∃ a : ℂ,
      FermionFock.secondQ ((1 : Matrix n n ℂ).submatrix id (translateModes e z)) v = a • v := by
  refine ⟨fun h z ↦ ?_, isTranslationInvariant_of_secondQ e hv.ne_zero⟩
  have hU : (1 : Matrix n n ℂ).submatrix id (translateModes e z) *
      ((1 : Matrix n n ℂ).submatrix id (translateModes e z))ᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.mul_one,
      submatrix_id_id]
  have hw := secondQ_ne_zero hU hv.ne_zero
  obtain ⟨a, -, ha⟩ := hv.exists_eq_smul hw <| by
    refine (covMajorana_eq_iff hv.ne_zero hw).mp ?_
    have h1 := covMajorana_secondQ_perm (translateModes e z) hv.ne_zero
    refine Matrix.submatrix_injective
      ((translateModes e z).sumCongr (translateModes e z)).surjective
      ((translateModes e z).sumCongr (translateModes e z)).surjective ?_
    beta_reduce
    rw [h1]
    ext A B
    obtain ⟨⟨x, A⟩, rfl⟩ := (siteModes e).surjective A
    obtain ⟨⟨y, B⟩, rfl⟩ := (siteModes e).surjective B
    have h3 : ∀ x A, (translateModes e z).sumCongr (translateModes e z) (siteModes e (x, A)) =
        siteModes e (z + x, A) := by
      rintro x (i | i) <;> simp [translateModes]
    rw [submatrix_apply, h3, h3]
    exact h z x y A B
  exact ⟨a, ha⟩

/-! ### The covariance matrix at a momentum -/

variable [Fintype K]

/-- **The Majorana covariance matrix at a momentum**, `G(χ)_{ab} = Σ_x χ(-x) Γ_{(x,a),(0,b)}`.
Source: arXiv:1507.08837, `Gamma_k`, lines 676–684. -/
def covMomentum (e : K × p ≃ n) (v : Fock n) (χ : AddChar K ℂ) : Matrix (p ⊕ p) (p ⊕ p) ℂ :=
  symbol ((covMajorana v).submatrix (siteModes e) (siteModes e)) χ

/-- `G(-χ)` is the complex conjugate of `G(χ)`. Source: arXiv:1507.08837, `Psym`,
lines 698–705. -/
theorem covMomentum_neg (e : K × p ≃ n) (v : Fock n) (χ : AddChar K ℂ) :
    covMomentum e v (-χ) = (covMomentum e v χ).map star :=
  symbol_neg_of_star_eq (fun _ _ ↦ star_covMajorana_apply _ _ _) χ

namespace IsTranslationInvariant

variable {e : K × p ≃ n} {v : Fock n}

/-- `G(χ)` is antihermitian. -/
theorem conjTranspose_covMomentum (h : IsTranslationInvariant e v) (χ : AddChar K ℂ) :
    (covMomentum e v χ)ᴴ = -covMomentum e v χ := by
  rw [covMomentum, ← h.symbol_conjTranspose, conjTranspose_submatrix, covMajorana_conjTranspose,
    ← symbol_neg]
  rfl

/-- `G(χ)ᵀ = -G(-χ)`. -/
theorem transpose_covMomentum (h : IsTranslationInvariant e v) (χ : AddChar K ℂ) :
    (covMomentum e v χ)ᵀ = -covMomentum e v (-χ) := by
  have h1 := h.symbol_transpose (-χ)
  rw [neg_neg, transpose_submatrix, covMajorana_transpose] at h1
  rw [covMomentum, ← h1, covMomentum, ← symbol_neg]
  rfl

/-- **A vector with a translation-invariant covariance matrix is Gaussian if and only if
`G(χ)² = -1` for every momentum.** Source: arXiv:1507.08837, lines 685–697. -/
theorem isGaussian_iff [Fintype p] [DecidableEq p] (h : IsTranslationInvariant e v) (hv : v ≠ 0) :
    IsGaussian v ↔ ∀ χ, covMomentum e v χ * covMomentum e v χ = -1 := by
  classical
  rw [isGaussian_iff_covMajorana hv]
  constructor
  · intro h1 χ
    rw [covMomentum, ← h.symbol_mul, submatrix_mul_equiv, h1, submatrix_neg,
      Pi.neg_apply, Pi.neg_apply, submatrix_one_equiv, symbol_neg, symbol_one]
  · intro h1
    have h2 : (covMajorana v).submatrix (siteModes e) (siteModes e) *
        (covMajorana v).submatrix (siteModes e) (siteModes e) = -1 := by
      refine (h.mul h).ext_symbol IsBlockCirculant.one.neg fun χ ↦ ?_
      rw [h.symbol_mul, symbol_neg, symbol_one]
      exact h1 χ
    rw [submatrix_mul_equiv, ← submatrix_one_equiv (siteModes e)] at h2
    exact Matrix.submatrix_injective (siteModes e).surjective (siteModes e).surjective h2

end IsTranslationInvariant

end Invariance

/-! ### The Gaussian map -/

section Blocks

variable {e : K × p ≃ m} {f : K × q ≃ k}

/-- The labelling of the Majorana operators with the physical modes first. -/
private theorem modeSplit_siteModes_inl (x : K) (A : p ⊕ p) :
    modeSplit m k (Sum.inl (siteModes e (x, A))) =
      siteModes (sumModes e f) (x, modeSplit p q (Sum.inl A)) := by
  rcases A with i | i <;> rfl

private theorem modeSplit_siteModes_inr (x : K) (B : q ⊕ q) :
    modeSplit m k (Sum.inr (siteModes f (x, B))) =
      siteModes (sumModes e f) (x, modeSplit p q (Sum.inr B)) := by
  rcases B with i | i <;> rfl

variable [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {Ψ : Fock (m ⊕ k)}

private theorem toBlocks₁₁_eq :
    (covSplit Ψ).toBlocks₁₁.submatrix (siteModes e) (siteModes e) =
      ((covMajorana Ψ).submatrix (siteModes (sumModes e f)) (siteModes (sumModes e f))).submatrix
        (Prod.map id (modeSplit p q ∘ Sum.inl)) (Prod.map id (modeSplit p q ∘ Sum.inl)) := by
  ext ⟨x, A⟩ ⟨y, B⟩
  exact congrArg₂ (covMajorana Ψ) (modeSplit_siteModes_inl x A) (modeSplit_siteModes_inl y B)

private theorem toBlocks₁₂_eq :
    (covSplit Ψ).toBlocks₁₂.submatrix (siteModes e) (siteModes f) =
      ((covMajorana Ψ).submatrix (siteModes (sumModes e f)) (siteModes (sumModes e f))).submatrix
        (Prod.map id (modeSplit p q ∘ Sum.inl)) (Prod.map id (modeSplit p q ∘ Sum.inr)) := by
  ext ⟨x, A⟩ ⟨y, B⟩
  exact congrArg₂ (covMajorana Ψ) (modeSplit_siteModes_inl x A) (modeSplit_siteModes_inr y B)

private theorem toBlocks₂₂_eq :
    (covSplit Ψ).toBlocks₂₂.submatrix (siteModes f) (siteModes f) =
      ((covMajorana Ψ).submatrix (siteModes (sumModes e f)) (siteModes (sumModes e f))).submatrix
        (Prod.map id (modeSplit p q ∘ Sum.inr)) (Prod.map id (modeSplit p q ∘ Sum.inr)) := by
  ext ⟨x, A⟩ ⟨y, B⟩
  exact congrArg₂ (covMajorana Ψ) (modeSplit_siteModes_inr x A) (modeSplit_siteModes_inr y B)

end Blocks

section Momentum

variable [AddCommGroup K] [Fintype K] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  [Fintype n] [DecidableEq n]

/-- **The covariance matrix of the physical and virtual modes at a momentum**, with the physical
modes first: `[[A(χ), B(χ)], [C(χ), D(χ)]]`. Source: arXiv:1507.08837, lines 2213–2229. -/
def covMomentumSplit (e : K × p ≃ m) (f : K × q ≃ k) (Ψ : Fock (m ⊕ k)) (χ : AddChar K ℂ) :
    Matrix ((p ⊕ p) ⊕ (q ⊕ q)) ((p ⊕ p) ⊕ (q ⊕ q)) ℂ :=
  (covMomentum (sumModes e f) Ψ χ).submatrix (modeSplit p q) (modeSplit p q)

variable {e : K × p ≃ m} {f : K × q ≃ k} {Ψ : Fock (m ⊕ k)} {ω : Fock k}

/-- The block `C(χ) = -B(-χ)ᵀ`. -/
theorem IsTranslationInvariant.covMomentumSplit_toBlocks₂₁
    (hΨ : IsTranslationInvariant (sumModes e f) Ψ) (χ : AddChar K ℂ) :
    (covMomentumSplit e f Ψ χ).toBlocks₂₁ = -(covMomentumSplit e f Ψ (-χ)).toBlocks₁₂ᵀ := by
  ext B A
  have h := congrFun₂ (hΨ.transpose_covMomentum (-χ)) (modeSplit p q (Sum.inr B))
    (modeSplit p q (Sum.inl A))
  rw [neg_neg, transpose_apply, Matrix.neg_apply] at h
  simp only [covMomentumSplit, toBlocks₂₁, toBlocks₁₂, of_apply, submatrix_apply, Matrix.neg_apply,
    transpose_apply, h, neg_neg]

/-- The matrix `M_D + Γ_in` is block-circulant, with the symbol `D(χ) + G_in(χ)`. -/
private theorem isBlockCirculant_sum (hΨT : IsTranslationInvariant (sumModes e f) Ψ)
    (hωT : IsTranslationInvariant f ω) :
    (((covSplit Ψ).toBlocks₂₂ + covMajorana ω).submatrix (siteModes f)
        (siteModes f)).IsBlockCirculant ∧
      ∀ χ, symbol (((covSplit Ψ).toBlocks₂₂ + covMajorana ω).submatrix (siteModes f)
        (siteModes f)) χ = (covMomentumSplit e f Ψ χ).toBlocks₂₂ + covMomentum f ω χ := by
  have h : ((covSplit Ψ).toBlocks₂₂ + covMajorana ω).submatrix (siteModes f) (siteModes f) =
      (covSplit Ψ).toBlocks₂₂.submatrix (siteModes f) (siteModes f) +
        (covMajorana ω).submatrix (siteModes f) (siteModes f) := rfl
  constructor
  · rw [h, toBlocks₂₂_eq (e := e)]
    exact IsBlockCirculant.add (fun z x y A B ↦ hΨT z x y _ _) hωT
  · intro χ
    rw [h, symbol_add, toBlocks₂₂_eq (e := e)]
    rfl

variable [Fintype q] [DecidableEq q]

namespace IsGaussian

/-- **The contraction is nonzero if and only if `D(χ) + G_in(χ)` is invertible for every momentum.**
Source: arXiv:1507.08837, `ddef`, lines 2290–2298, with the sign corrected. -/
theorem contract_ne_zero_iff_momentum (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (hΨT : IsTranslationInvariant (sumModes e f) Ψ) (hωT : IsTranslationInvariant f ω) :
    FermionFock.contract ω Ψ ≠ 0 ↔
      ∀ χ, IsUnit ((covMomentumSplit e f Ψ χ).toBlocks₂₂ + covMomentum f ω χ).det := by
  classical
  obtain ⟨h1, h2⟩ := isBlockCirculant_sum hΨT hωT
  rw [hΨ.contract_ne_zero_iff hω, ← det_submatrix_equiv_self (siteModes f), h1.isUnit_det_iff]
  simp only [h2]

omit [AddCommGroup K] in
/-- The covariance matrix of the contraction, with the sites as indices. -/
private theorem submatrix_covMajorana_contract [DecidableEq K] (hΨ : IsGaussian Ψ)
    (hω : IsGaussian ω)
    (h : FermionFock.contract ω Ψ ≠ 0) :
    (covMajorana (FermionFock.contract ω Ψ)).submatrix (siteModes e) (siteModes e) =
      (covSplit Ψ).toBlocks₁₁.submatrix (siteModes e) (siteModes e) +
        (covSplit Ψ).toBlocks₁₂.submatrix (siteModes e) (siteModes f) *
          (((covSplit Ψ).toBlocks₂₂ + covMajorana ω).submatrix (siteModes f) (siteModes f))⁻¹ *
          ((covSplit Ψ).toBlocks₁₂.submatrix (siteModes e) (siteModes f))ᵀ := by
  rw [hΨ.covMajorana_contract hω h, inv_submatrix_equiv, transpose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

omit [Fintype K] [Fintype q] [DecidableEq q] in
/-- The contraction of translation-invariant vectors is translation-invariant. -/
theorem isTranslationInvariant_contract [Finite K] [Finite q] (hΨ : IsGaussian Ψ)
    (hω : IsGaussian ω)
    (hΨT : IsTranslationInvariant (sumModes e f) Ψ) (hωT : IsTranslationInvariant f ω)
    (h : FermionFock.contract ω Ψ ≠ 0) :
    IsTranslationInvariant e (FermionFock.contract ω Ψ) := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite q
  rw [IsTranslationInvariant, submatrix_covMajorana_contract (f := f) hΨ hω h,
    toBlocks₁₁_eq (f := f), toBlocks₁₂_eq]
  have hB : (((covMajorana Ψ).submatrix (siteModes (sumModes e f))
      (siteModes (sumModes e f))).submatrix (Prod.map id (modeSplit p q ∘ Sum.inl))
        (Prod.map id (modeSplit p q ∘ Sum.inr))).IsBlockCirculant := fun z x y A B ↦ hΨT z x y _ _
  exact IsBlockCirculant.add (fun z x y A B ↦ hΨT z x y _ _)
    ((hB.mul (isBlockCirculant_sum hΨT hωT).1.inv).mul hB.transpose)

/-- **The Gaussian map in momentum space**:
`G_out(χ) = A(χ) - B(χ) (D(χ) + G_in(χ))⁻¹ C(χ)`, with `C(χ) = -B(-χ)ᵀ`. Source: arXiv:1507.08837,
`eq:Gaussian_map`, lines 2264–2275, for a vector `Ψ` that need not be a product over the sites, and
with the sign of `G_in` corrected. -/
theorem covMomentum_contract (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (hΨT : IsTranslationInvariant (sumModes e f) Ψ) (hωT : IsTranslationInvariant f ω)
    (h : FermionFock.contract ω Ψ ≠ 0) (χ : AddChar K ℂ) :
    covMomentum e (FermionFock.contract ω Ψ) χ = (covMomentumSplit e f Ψ χ).toBlocks₁₁ -
      (covMomentumSplit e f Ψ χ).toBlocks₁₂ *
        ((covMomentumSplit e f Ψ χ).toBlocks₂₂ + covMomentum f ω χ)⁻¹ *
          (covMomentumSplit e f Ψ χ).toBlocks₂₁ := by
  classical
  obtain ⟨h1, h2⟩ := isBlockCirculant_sum hΨT hωT
  have hN : IsUnit (((covSplit Ψ).toBlocks₂₂ + covMajorana ω).submatrix (siteModes f)
      (siteModes f)).det := by
    rw [det_submatrix_equiv_self]
    exact (hΨ.contract_ne_zero_iff hω).mp h
  have hB : ((covSplit Ψ).toBlocks₁₂.submatrix (siteModes e) (siteModes f)).IsBlockCirculant := by
    rw [toBlocks₁₂_eq]
    exact fun z x y A B ↦ hΨT z x y _ _
  rw [covMomentum, submatrix_covMajorana_contract (f := f) hΨ hω h, symbol_add,
    (hB.mul h1.inv).symbol_mul, hB.symbol_mul, h1.symbol_inv hN, h2, hB.symbol_transpose,
    hΨT.covMomentumSplit_toBlocks₂₁, Matrix.mul_neg, sub_neg_eq_add, toBlocks₁₁_eq (f := f),
    toBlocks₁₂_eq]
  rfl

/-- **The norm of the contraction as a product over the momenta**:
`‖⟨ω|Ψ⟩‖⁴ = ‖Ψ‖⁴ ‖ω‖⁴ ∏_χ det((1 - G_in(χ) D(χ))/2)`. -/
theorem contract_norm_sq_momentum (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (hΨT : IsTranslationInvariant (sumModes e f) Ψ) (hωT : IsTranslationInvariant f ω) :
    fockInner m (FermionFock.contract ω Ψ) (FermionFock.contract ω Ψ) ^ 2 =
      (fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω) ^ 2 *
        ∏ χ, ((1 / 2 : ℂ) • (1 - covMomentum f ω χ *
          (covMomentumSplit e f Ψ χ).toBlocks₂₂)).det := by
  classical
  have hD : ((covSplit Ψ).toBlocks₂₂.submatrix (siteModes f) (siteModes f)).IsBlockCirculant := by
    rw [toBlocks₂₂_eq (e := e)]
    exact fun z x y A B ↦ hΨT z x y _ _
  have hM : ((1 / 2 : ℂ) • (1 - covMajorana ω * (covSplit Ψ).toBlocks₂₂)).submatrix (siteModes f)
      (siteModes f) = (1 / 2 : ℂ) • (1 - (covMajorana ω).submatrix (siteModes f) (siteModes f) *
        (covSplit Ψ).toBlocks₂₂.submatrix (siteModes f) (siteModes f)) := by
    rw [submatrix_mul_equiv, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_sub,
      Pi.sub_apply, Pi.sub_apply, submatrix_one_equiv]
  rw [hΨ.contract_norm_sq hω, ← det_submatrix_equiv_self (siteModes f), hM,
    ((IsBlockCirculant.one.sub (IsBlockCirculant.mul hωT hD)).smul _).det_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [symbol_smul, symbol_sub, symbol_one, IsBlockCirculant.symbol_mul hωT, toBlocks₂₂_eq (e := e)]
  rfl

end IsGaussian

/-! ### Products over the sites -/

variable [DecidableEq K]

/-- A covariance matrix that is the same at every site is the covariance matrix at every
momentum. -/
theorem covMomentum_of_eq_kronecker {e : K × p ≃ n} {v : Fock n}
    {M : Matrix (p ⊕ p) (p ⊕ p) ℂ}
    (h : (covMajorana v).submatrix (siteModes e) (siteModes e) = (1 : Matrix K K ℂ) ⊗ₖ M) :
    IsTranslationInvariant e v ∧ ∀ χ, covMomentum e v χ = M := by
  refine ⟨?_, fun χ ↦ ?_⟩
  · rw [IsTranslationInvariant, h]
    exact IsBlockCirculant.one_kronecker M
  · rw [covMomentum, h, symbol_one_kronecker]

omit [AddCommGroup K] [Fintype K] in
/-- **The covariance matrix of a product over the sites of copies of a pairing state** is the same
at every site, `Γ_{(x,a),(y,b)} = δ_{xy} M_{ab}`. Source: arXiv:1507.08837, lines 2213–2229. -/
theorem covMajorana_gaussianState_kronecker [Finite K] [Fintype p] [DecidableEq p] (e : K × p ≃ n)
    (T : Matrix p p ℂ) :
    (covMajorana (gaussianState (((1 : Matrix K K ℂ) ⊗ₖ T).submatrix e.symm e.symm))).submatrix
        (siteModes e) (siteModes e) = (1 : Matrix K K ℂ) ⊗ₖ covMajorana (gaussianState T) := by
  have h := covMajorana_gaussianState_blockDiagonal ((Equiv.sigmaEquivProd K p).trans e)
    fun _ ↦ T
  have h1 : (blockDiagonal' fun _ : K ↦ T).submatrix ((Equiv.sigmaEquivProd K p).trans e).symm
      ((Equiv.sigmaEquivProd K p).trans e).symm =
        ((1 : Matrix K K ℂ) ⊗ₖ T).submatrix e.symm e.symm := by
    ext i j
    obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective j
    by_cases hxy : x = y
    · subst hxy
      simp [blockDiagonal'_apply]
    · simp [blockDiagonal'_apply, hxy]
  rw [h1] at h
  ext ⟨x, A⟩ ⟨y, B⟩
  have h2 := congrFun₂ h ⟨x, A⟩ ⟨y, B⟩
  have h3 : ∀ x A, sigmaModes ((Equiv.sigmaEquivProd K p).trans e) ⟨x, A⟩ =
      siteModes e (x, A) := by
    rintro x (i | i) <;> rfl
  rw [submatrix_apply, h3, h3] at h2
  rw [submatrix_apply, h2]
  by_cases hxy : x = y
  · subst hxy
    simp [blockDiagonal'_apply]
  · simp [blockDiagonal'_apply, hxy]

/-- **The Gaussian map in momentum space for a product over the sites**:
`G_out(χ) = A + B (D + G_in(χ))⁻¹ Bᵀ` for the covariance matrix `M = [[A, B], [-Bᵀ, D]]` of the
modes of one site. Source: arXiv:1507.08837, `eq:Gaussian_map`, lines 2264–2275, with the sign of
`G_in` corrected as described in the module docstring. -/
theorem IsGaussian.covMomentum_contract_of_product (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    {M : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ}
    (hM : (covMajorana Ψ).submatrix (siteModes (sumModes e f)) (siteModes (sumModes e f)) =
      (1 : Matrix K K ℂ) ⊗ₖ M) (hωT : IsTranslationInvariant f ω)
    (h : FermionFock.contract ω Ψ ≠ 0) (χ : AddChar K ℂ) :
    covMomentum e (FermionFock.contract ω Ψ) χ =
      covOut (M.submatrix (modeSplit p q) (modeSplit p q)) (covMomentum f ω χ) := by
  obtain ⟨h1, h2⟩ := covMomentum_of_eq_kronecker hM
  rw [hΨ.covMomentum_contract hω h1 hωT h, h1.covMomentumSplit_toBlocks₂₁, Matrix.mul_neg,
    sub_neg_eq_add]
  simp only [covMomentumSplit, h2]
  rfl

end Momentum

end FermionFock

end LGT
