/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockHilbert
import LGTLean.Realization.FermionGaussian.MomentumBCS
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The BCS form of the Gaussian map without hypotheses on the vacuum amplitude

Let `ω_S` and `ψ_T` be translation-invariant pairing states on a finite abelian group `K` with one
physical mode at every site and any number of virtual modes, and let `σ(χ)` and
`t(χ) = [[a, b], [·, d]]` be the symbols of the antisymmetric matrices `S - Sᵀ` and `T - Tᵀ`. Put

`α(χ) = det(1 + σ(χ)† d(χ))`,
`β(-χ) = α(χ) a(χ) + b(χ) adj(1 + σ(χ)† d(χ)) σ(χ)† b(-χ)ᵀ`,

which are polynomials in the entries of the symbols, hence trigonometric polynomials for pairings of
finite range. This file proves the source's `BCSnnormd` for *all* `S` and `T`:

`⟨ω_S|ψ_T⟩ = z ∏_{χ ∈ Q} (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`, `z² = ∏_{-χ = χ} α(χ)`,

where `Q` contains one momentum of each pair `±χ`
(`LGT.FermionFock.exists_contract_eq_smul_bcsState_symbol`). The square root is fixed by any choice
of square roots `α̃(χ)` of `α(χ)` at the unpaired momenta that depend continuously on a scaling
parameter of `T` and are `1` at `T = 0` (`LGT.FermionFock.contract_eq_prod_smul_bcsState`). Both are
true when `α` vanishes: for `α(χ) ≠ 0` they follow from `LGT.FermionFock.contract_eq_smul_bcsState`,
and the general case is the limit along the matrices `s² T`.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 905–987
(`BCSnnormd`, `BCSfuncs0`) and 2325–2670, for the square lattice.

## Main definitions

* `LGT.FermionFock.bcsAlpha`, `LGT.FermionFock.bcsBeta` — the functions `α` and `β` at one
  momentum, in terms of the symbols.
* `LGT.FermionFock.contractAlpha`, `LGT.FermionFock.contractBeta` — the functions `α` and `β` of the
  contraction.

## Main results

* `LGT.FermionFock.exists_contract_eq_smul_bcsState_symbol`,
  `LGT.FermionFock.contract_eq_prod_smul_bcsState` — the BCS form.
* `LGT.FermionFock.fockInner_contract_self` — the squared norm.
* `LGT.FermionFock.bcsAlpha_bipartite`, `LGT.FermionFock.bcsBeta_bipartite` — `α` and `β` as
  determinants of half the size when the sites pair two kinds of modes, as for a `U(1)` symmetry.
-/

open Matrix Filter Topology

noncomputable section

namespace LGT

namespace FermionFock

variable {K p q m k n κ : Type*}

/-! ### Rescaling and continuity of states of BCS type -/

section BCS

variable [Fintype n] [DecidableEq n]

/-- A factor common to `α(k)` and `β(k)` can be taken out of the state. -/
theorem bcsState_mul (U : Matrix κ n ℂ) (ν : κ → κ) (γ α β : κ → ℂ) (S : Finset κ)
    (x₀ : Fock n) :
    bcsState U ν (fun k ↦ γ k * α k) (fun k ↦ γ k * β k) S x₀ =
      (∏ k ∈ S, γ k) • bcsState U ν α β S x₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bcsState_empty]
  | insert k S hk ih =>
    rw [bcsState_insert hk, bcsState_insert hk, ih, Finset.prod_insert hk, map_smul, mul_comm,
      mul_smul]
    congr 1
    simp only [pairFactor, LinearMap.add_apply, LinearMap.smul_apply, smul_add, mul_smul]

/-- The state depends only on the values of `α` and `β` on the set of momenta. -/
theorem bcsState_congr {U : Matrix κ n ℂ} {ν : κ → κ} {α β α' β' : κ → ℂ} {S : Finset κ}
    (h : ∀ k ∈ S, α k = α' k ∧ β k = β' k) (x₀ : Fock n) :
    bcsState U ν α β S x₀ = bcsState U ν α' β' S x₀ := by
  rw [bcsState, bcsState]
  congr 1
  refine Finset.noncommProd_congr rfl (fun k hk ↦ ?_) _
  rw [pairFactor, pairFactor, (h k hk).1, (h k hk).2]

open scoped Classical in
/-- States of BCS type depend continuously on `α` and `β`. -/
theorem continuous_bcsState {X : Type*} [TopologicalSpace X] (U : Matrix κ n ℂ) (ν : κ → κ)
    {α β : X → κ → ℂ} (S : Finset κ) (hα : ∀ k ∈ S, Continuous fun x ↦ α x k)
    (hβ : ∀ k ∈ S, Continuous fun x ↦ β x k) (x₀ : Fock n) :
    Continuous fun x ↦ bcsState U ν (α x) (β x) S x₀ := by
  induction S using Finset.induction_on with
  | empty => simpa only [bcsState_empty] using continuous_const
  | insert k S hk ih =>
    simp only [bcsState_insert hk, pairFactor, LinearMap.add_apply, LinearMap.smul_apply]
    have h := ih (fun j hj ↦ hα j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hβ j (Finset.mem_insert_of_mem hj)
    exact ((hα k (Finset.mem_insert_self _ _)).smul h).add
      ((hβ k (Finset.mem_insert_self _ _)).smul
        ((LinearMap.continuous_of_finiteDimensional _).comp h))

end BCS

/-! ### The functions `α` and `β` -/

section Symbols

variable [Fintype q] [DecidableEq q]

/-- **The function `α(χ) = det(1 + σ† d)`** in terms of the symbols `σ` of the bonds and
`t = [[a, b], [·, d]]` of the sites. Source: arXiv:1507.08837, lines 962–968 and 2572–2594. -/
def bcsAlpha (σ : Matrix q q ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) : ℂ :=
  (1 + σᴴ * t.toBlocks₂₂).det

/-- **The function `β(-χ) = α a + b adj(1 + σ† d) σ† b'ᵀ`** in terms of the symbols at `χ`, with
`b'` the block of the symbol at `-χ`. Source: arXiv:1507.08837, lines 962–968 and 2596–2615. -/
def bcsBeta (σ : Matrix q q ℂ) (t t' : Matrix (p ⊕ q) (p ⊕ q) ℂ) : Matrix p p ℂ :=
  bcsAlpha σ t • t.toBlocks₁₁ +
    t.toBlocks₁₂ * (1 + σᴴ * t.toBlocks₂₂).adjugate * σᴴ * t'.toBlocks₁₂ᵀ

omit [Fintype q] [DecidableEq q] in
private theorem smul_toBlocks₂₂ (a : ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (a • t).toBlocks₂₂ = a • t.toBlocks₂₂ :=
  rfl

/-- `α` is a polynomial in the scale of the pairing of the sites. -/
theorem exists_polynomial_bcsAlpha (σ : Matrix q q ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    ∃ P : Polynomial ℂ, ∀ s, P.eval s = bcsAlpha σ (s ^ 2 • t) := by
  refine ⟨(1 + (Polynomial.X ^ 2 : Polynomial ℂ) •
    (σᴴ * t.toBlocks₂₂).map Polynomial.C).det, fun s ↦ ?_⟩
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, bcsAlpha, smul_toBlocks₂₂, Matrix.mul_smul]
  congr 1
  generalize σᴴ * t.toBlocks₂₂ = M
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.add_apply, Matrix.smul_apply] <;> ring

/-- `α` and `β` depend continuously on the scale of the pairing of the sites. -/
theorem continuous_bcsBeta (σ : Matrix q q ℂ) (t t' : Matrix (p ⊕ q) (p ⊕ q) ℂ) (i j : p) :
    Continuous fun s : ℂ ↦ bcsBeta σ (s ^ 2 • t) (s ^ 2 • t') i j := by
  have hA : Continuous fun s : ℂ ↦ 1 + σᴴ * (s ^ 2 • t).toBlocks₂₂ := by
    simp only [smul_toBlocks₂₂, Matrix.mul_smul]
    exact continuous_const.add ((continuous_pow 2).smul continuous_const)
  have h1 : Continuous fun s : ℂ ↦ (s ^ 2 • t).toBlocks₁₂ :=
    (continuous_pow 2).smul (continuous_const (y := t.toBlocks₁₂))
  have h2 : Continuous fun s : ℂ ↦ (s ^ 2 • t').toBlocks₁₂ᵀ :=
    ((continuous_pow 2).smul (continuous_const (y := t'.toBlocks₁₂))).matrix_transpose
  have h3 : Continuous fun s : ℂ ↦ (s ^ 2 • t).toBlocks₁₁ :=
    (continuous_pow 2).smul (continuous_const (y := t.toBlocks₁₁))
  exact ((hA.matrix_det.smul h3).add (((h1.matrix_mul hA.matrix_adjugate).matrix_mul
    continuous_const).matrix_mul h2)).matrix_elem i j

theorem bcsAlpha_zero_smul (σ : Matrix q q ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    bcsAlpha σ ((0 : ℂ) ^ 2 • t) = 1 := by
  rw [bcsAlpha, smul_toBlocks₂₂, zero_pow two_ne_zero, zero_smul, Matrix.mul_zero, add_zero,
    det_one]

/-- `β = α g` with the pairing function `g = a + b (1 + σ† d)⁻¹ σ† b'ᵀ`. -/
theorem bcsBeta_eq_smul {σ : Matrix q q ℂ} {t : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (h : bcsAlpha σ t ≠ 0) (t' : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    bcsBeta σ t t' = bcsAlpha σ t •
      (t.toBlocks₁₁ + t.toBlocks₁₂ * (1 + σᴴ * t.toBlocks₂₂)⁻¹ * σᴴ * t'.toBlocks₁₂ᵀ) := by
  have h1 : bcsAlpha σ t • (1 + σᴴ * t.toBlocks₂₂)⁻¹ = (1 + σᴴ * t.toBlocks₂₂).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, ← bcsAlpha, mul_inv_cancel₀ h, one_smul]
  rw [bcsBeta, ← h1, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

/-- `α` takes the same value for the transposed pair of matrices. -/
theorem bcsAlpha_neg_transpose (σ : Matrix q q ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    bcsAlpha (-σᵀ) (-tᵀ) = bcsAlpha σ t := by
  have h1 : (-σᵀ)ᴴ * (-tᵀ).toBlocks₂₂ = (t.toBlocks₂₂ * σᴴ)ᵀ := by
    rw [conjTranspose_neg, show (-tᵀ).toBlocks₂₂ = -t.toBlocks₂₂ᵀ from rfl, neg_mul_neg,
      transpose_mul]
    rfl
  have h2 : 1 + (t.toBlocks₂₂ * σᴴ)ᵀ = (1 + t.toBlocks₂₂ * σᴴ)ᵀ := by
    rw [transpose_add, transpose_one]
  rw [bcsAlpha, h1, h2, det_transpose, det_one_add_mul_comm, bcsAlpha]

end Symbols

/-! ### Pairings between two kinds of virtual modes -/

section Bipartite

variable {q₁ q₂ : Type*} [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]

/-- The symbol of a pairing `Σ T_{ij} a_i† b_j†` on every site, where `a` consists of the physical
modes and the virtual modes `q₁`, and `b` of the virtual modes `q₂`: `u` is the block of `T` for the
physical modes and `τ` the block for `q₁`. -/
def bipartiteSymbol (u : Matrix p q₂ ℂ) (τ : Matrix q₁ q₂ ℂ) :
    Matrix (p ⊕ (q₁ ⊕ q₂)) (p ⊕ (q₁ ⊕ q₂)) ℂ :=
  fromBlocks 0 (fromCols 0 u) (-(fromCols 0 u)ᵀ) (fromBlocks 0 τ (-τᵀ) 0)

private theorem one_add_mul_bipartite (σ₁ : Matrix q₁ q₁ ℂ) (σ₂ : Matrix q₂ q₂ ℂ)
    (u : Matrix p q₂ ℂ) (τ : Matrix q₁ q₂ ℂ) :
    1 + (fromBlocks σ₁ 0 0 σ₂)ᴴ * (bipartiteSymbol u τ).toBlocks₂₂ =
      fromBlocks 1 (σ₁ᴴ * τ) (-(σ₂ᴴ * τᵀ)) 1 := by
  rw [bipartiteSymbol, toBlocks_fromBlocks₂₂, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_add]
  simp

/-- The lower diagonal block of the adjugate of `[[1, A], [B, 1]]` is the adjugate of the Schur
complement `1 - B A`. -/
theorem toBlocks₂₂_adjugate_fromBlocks_one (A : Matrix q₁ q₂ ℂ) (B : Matrix q₂ q₁ ℂ) :
    (fromBlocks 1 A B 1).adjugate.toBlocks₂₂ = (1 - B * A).adjugate := by
  have hU : (fromBlocks (1 : Matrix q₁ q₁ ℂ) A 0 (1 : Matrix q₂ q₂ ℂ)).adjugate =
      fromBlocks 1 (-A) 0 1 := by
    have h : fromBlocks (1 : Matrix q₁ q₁ ℂ) A 0 (1 : Matrix q₂ q₂ ℂ) *
        fromBlocks 1 (-A) 0 1 = 1 := by simp [fromBlocks_multiply]
    have h' := congrArg ((fromBlocks (1 : Matrix q₁ q₁ ℂ) A 0 (1 : Matrix q₂ q₂ ℂ)).adjugate * ·) h
    simpa [← Matrix.mul_assoc, adjugate_mul] using h'.symm
  have hL : (fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 B (1 : Matrix q₂ q₂ ℂ)).adjugate =
      fromBlocks 1 0 (-B) 1 := by
    have h : fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 B (1 : Matrix q₂ q₂ ℂ) *
        fromBlocks 1 0 (-B) 1 = 1 := by simp [fromBlocks_multiply]
    have h' := congrArg ((fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 B (1 : Matrix q₂ q₂ ℂ)).adjugate * ·) h
    simpa [← Matrix.mul_assoc, adjugate_mul] using h'.symm
  have hD : (fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 0 (1 - B * A)).adjugate.toBlocks₂₂ =
      (1 - B * A).adjugate := by
    ext i j
    rw [toBlocks₂₂, of_apply, adjugate_apply, adjugate_apply]
    have h : (fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 0 (1 - B * A)).updateRow (Sum.inr j)
        (Pi.single (Sum.inr i) 1) = fromBlocks 1 0 0 ((1 - B * A).updateRow j (Pi.single i 1)) := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;> simp [updateRow_apply, Pi.single_apply]
    rw [h, det_fromBlocks_zero₂₁, det_one, one_mul]
  have hM : fromBlocks 1 A B 1 = fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 B (1 : Matrix q₂ q₂ ℂ) *
      (fromBlocks 1 0 0 (1 - B * A) * fromBlocks 1 A 0 1) := by
    simp [fromBlocks_multiply]
  rw [hM, adjugate_mul_distrib, adjugate_mul_distrib, hU, hL,
    ← fromBlocks_toBlocks (fromBlocks (1 : Matrix q₁ q₁ ℂ) 0 0 (1 - B * A)).adjugate,
    fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₂, hD]
  simp

/-- **`α` for a pairing between two kinds of modes**: `α = det(σ₂)^* det(σ₂†⁻¹ + τᵀ σ₁† τ)`, a
determinant of half the size. -/
theorem bcsAlpha_bipartite {σ₁ : Matrix q₁ q₁ ℂ} {σ₂ ρ : Matrix q₂ q₂ ℂ} (hρ : σ₂ᴴ * ρ = 1)
    (u : Matrix p q₂ ℂ) (τ : Matrix q₁ q₂ ℂ) :
    bcsAlpha (fromBlocks σ₁ 0 0 σ₂) (bipartiteSymbol u τ) =
      σ₂ᴴ.det * (ρ + τᵀ * σ₁ᴴ * τ).det := by
  rw [bcsAlpha, one_add_mul_bipartite, det_fromBlocks_one₁₁, ← det_mul, Matrix.mul_add, hρ,
    Matrix.neg_mul, sub_neg_eq_add]
  simp only [Matrix.mul_assoc]

/-- **`β` for a pairing between two kinds of modes**:
`β = det(σ₂)^* u adj(σ₂†⁻¹ + τᵀ σ₁† τ) u'ᵀ`. -/
theorem bcsBeta_bipartite {σ₁ : Matrix q₁ q₁ ℂ} {σ₂ ρ : Matrix q₂ q₂ ℂ} (hρ : σ₂ᴴ * ρ = 1)
    (u u' : Matrix p q₂ ℂ) (τ τ' : Matrix q₁ q₂ ℂ) :
    bcsBeta (fromBlocks σ₁ 0 0 σ₂) (bipartiteSymbol u τ) (bipartiteSymbol u' τ') =
      σ₂ᴴ.det • (u * (ρ + τᵀ * σ₁ᴴ * τ).adjugate * u'ᵀ) := by
  have h1 : 1 - -(σ₂ᴴ * τᵀ) * (σ₁ᴴ * τ) = σ₂ᴴ * (ρ + τᵀ * σ₁ᴴ * τ) := by
    rw [Matrix.mul_add, hρ, Matrix.neg_mul, sub_neg_eq_add]
    simp only [Matrix.mul_assoc]
  have h2 := toBlocks₂₂_adjugate_fromBlocks_one (σ₁ᴴ * τ) (-(σ₂ᴴ * τᵀ))
  rw [h1, adjugate_mul_distrib] at h2
  rw [bcsBeta, one_add_mul_bipartite,
    ← fromBlocks_toBlocks (fromBlocks 1 (σ₁ᴴ * τ) (-(σ₂ᴴ * τᵀ)) 1).adjugate, h2]
  simp only [bipartiteSymbol, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, smul_zero, zero_add,
    fromBlocks_conjTranspose, conjTranspose_zero, transpose_fromCols, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_zero]
  rw [Matrix.mul_assoc u, Matrix.mul_assoc _ σ₂ᴴ.adjugate, adjugate_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

end Bipartite

/-! ### The BCS form -/

variable [AddCommGroup K] [Fintype K] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  [Fintype q] [DecidableEq q] {e : K × p ≃ m} {f : K × q ≃ k}
  {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}

/-- The symbol of the antisymmetric part of the pairing of the bonds. -/
abbrev bondSymbol (f : K × q ≃ k) (S : Matrix k k ℂ) (χ : AddChar K ℂ) : Matrix q q ℂ :=
  symbol ((S - Sᵀ).submatrix f f) χ

/-- The symbol of the antisymmetric part of the pairing of the sites. -/
abbrev siteSymbol (e : K × p ≃ m) (f : K × q ≃ k) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ)
    (χ : AddChar K ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ :=
  symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] in
private theorem symbol_neg_eq {l i : Type*} {g : K × i ≃ l} {A : Matrix l l ℂ}
    (hA : ((A - Aᵀ).submatrix g g).IsBlockCirculant) (χ : AddChar K ℂ) :
    symbol ((A - Aᵀ).submatrix g g) (-χ) = -(symbol ((A - Aᵀ).submatrix g g) χ)ᵀ := by
  have h1 := hA.symbol_transpose (-χ)
  rw [neg_neg, transpose_submatrix, show (A - Aᵀ)ᵀ = -(A - Aᵀ) by
    rw [transpose_sub, transpose_transpose, neg_sub], submatrix_neg, Pi.neg_apply, Pi.neg_apply,
    symbol_neg] at h1
  rw [← h1, neg_neg]

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- `α(-χ) = α(χ)`. -/
theorem bcsAlpha_symbol_neg
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant) (χ : AddChar K ℂ) :
    bcsAlpha (bondSymbol f S (-χ)) (siteSymbol e f T (-χ)) =
      bcsAlpha (bondSymbol f S χ) (siteSymbol e f T χ) := by
  rw [bondSymbol, siteSymbol, symbol_neg_eq hS, symbol_neg_eq hT, bcsAlpha_neg_transpose]

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] in
private theorem smul_sub_transpose (a : ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    a • T - (a • T)ᵀ = a • (T - Tᵀ) := by
  rw [transpose_smul, smul_sub]

omit [Fintype K] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype q]
  [DecidableEq q] in
private theorem isBlockCirculant_smul
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant) (a : ℂ) :
    ((a • T - (a • T)ᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant := by
  rw [smul_sub_transpose, submatrix_smul]
  exact hT.smul a

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] in
private theorem siteSymbol_smul (a : ℂ) (χ : AddChar K ℂ) :
    siteSymbol e f (a • T) χ = a • siteSymbol e f T χ := by
  rw [siteSymbol, smul_sub_transpose, submatrix_smul]
  exact symbol_smul _ _ _

/-- The contraction of the pairing state of `s² T` depends continuously on `s`. -/
private theorem continuous_contract_smul (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    Continuous fun s : ℂ ↦ contract (gaussianState S) (gaussianState (s ^ 2 • T)) := by
  have h1 : ∀ s : ℂ, gaussianState (s ^ 2 • T) =
      secondQ (s • (1 : Matrix (m ⊕ k) (m ⊕ k) ℂ)) (gaussianState T) := fun s ↦ by
    rw [secondQ_gaussianState, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, pow_two]
  simp only [h1]
  exact (LinearMap.continuous_of_finiteDimensional _).comp
    ((continuous_secondQ_apply _).comp (continuous_id.smul continuous_const))

variable [Unique p] {Q : Finset (AddChar K ℂ)}

/-- **The function `α(χ) = det(1 + σ(χ)† d(χ))`** of the contraction of the translation-invariant
pairing states with the pairing matrices `S` of the bonds and `T` of the sites, with `σ` the
symbol of `S - Sᵀ` and `d` the block of the symbol of `T - Tᵀ` for the virtual modes. -/
def contractAlpha (e : K × p ≃ m) (f : K × q ≃ k) (S : Matrix k k ℂ)
    (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) (χ : AddChar K ℂ) : ℂ :=
  bcsAlpha (bondSymbol f S χ) (siteSymbol e f T χ)

/-- **The function `β(χ)`** of the contraction of the translation-invariant pairing states: the
value of `bcsBeta` for the symbols at `-χ`, that is `α a + b adj(1 + σ† d) σ† b'ᵀ` with `σ`, `a`,
`b`, `d` taken at `-χ` and `b'` at `χ`. -/
@[inherit_doc contractAlpha]
def contractBeta (e : K × p ≃ m) (f : K × q ≃ k) (S : Matrix k k ℂ)
    (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) (χ : AddChar K ℂ) : ℂ :=
  bcsBeta (bondSymbol f S (-χ)) (siteSymbol e f T (-χ)) (siteSymbol e f T χ) default default

/-- The BCS form when all `α(χ)` are nonzero, with the square of the vacuum amplitude. -/
private theorem contract_of_ne_zero
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q)
    (h : ∀ χ, contractAlpha e f S T χ ≠ 0) :
    ∃ y : ℂ, contract (gaussianState S) (gaussianState T) =
        y • bcsState (momentumModes e) (- ·) (contractAlpha e f S T) (contractBeta e f S T) Q 1 ∧
      y ^ 2 = ∏ χ with -χ = χ, contractAlpha e f S T χ ∧
      y * ∏ χ ∈ Q, contractAlpha e f S T χ =
        fockInner m 1 (contract (gaussianState S) (gaussianState T)) := by
  classical
  have hu : ∀ χ, IsUnit (1 + (symbol ((S - Sᵀ).submatrix f f) χ)ᴴ *
      (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₂₂).det :=
    fun χ ↦ isUnit_iff_ne_zero.mpr (h χ)
  have h1 := contract_eq_smul_bcsState hT hS hu hQ hQ'
  have h2 := fockInner_one_contract_sq_momentum hT hS
  set v := contract (gaussianState S) (gaussianState T)
  have h0 : ∏ χ ∈ Q, contractAlpha e f S T χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ _ ↦ h χ
  have h3 : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det := by
    have h4 : IsUnit (fockInner m 1 (contract (gaussianState S) (gaussianState T)) ^ 2) := by
      rw [fockInner_one_contract_sq_momentum hT hS]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun χ _ ↦ h χ)
    rwa [fockInner_one_contract_gaussianState_sq] at h4
  have h5 : ∀ χ, contractBeta e f S T χ =
      contractAlpha e f S T χ * pairingFunction e (pairingOut (T - Tᵀ) (S - Sᵀ)) χ := fun χ ↦ by
    have h6 := (symbol_pairingOut hT hS h3).2 (-χ)
    rw [neg_neg] at h6
    rw [pairingFunction, h6, contractBeta, bcsBeta_eq_smul (h (-χ)), Matrix.smul_apply,
      smul_eq_mul, contractAlpha, bcsAlpha_symbol_neg hT hS χ]
  refine ⟨fockInner m 1 v / ∏ χ ∈ Q, contractAlpha e f S T χ, ?_, ?_, div_mul_cancel₀ _ h0⟩
  · have h6 := bcsState_mul (momentumModes e) (- ·) (contractAlpha e f S T) (fun _ ↦ 1)
      (pairingFunction e (pairingOut (T - Tᵀ) (S - Sᵀ))) Q 1
    simp only [mul_one, ← h5] at h6
    rw [h6, smul_smul, div_mul_cancel₀ _ h0]
    exact h1
  · have h7 : ∏ χ, contractAlpha e f S T χ =
        (∏ χ ∈ Q, contractAlpha e f S T χ) ^ 2 * ∏ χ with -χ = χ, contractAlpha e f S T χ := by
      rw [← Finset.prod_filter_mul_prod_filter_not _ fun χ : AddChar K ℂ ↦ -χ = χ, mul_comm,
        pow_two]
      congr 1
      have h8 : (Finset.univ.filter fun χ : AddChar K ℂ ↦ ¬ -χ = χ) =
          Q ∪ Q.image fun χ ↦ -χ := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        constructor
        · intro hχ
          exact (hQ' χ hχ).imp_right fun h ↦ ⟨-χ, h, neg_neg χ⟩
        · rintro (h | ⟨χ', h, rfl⟩) h'
          · exact hQ χ h (h'.symm ▸ h)
          · rw [neg_neg] at h'
            exact hQ χ' h (h' ▸ h)
      rw [h8, Finset.prod_union, Finset.prod_image fun a _ b _ h ↦ neg_injective h]
      · exact congrArg _ (Finset.prod_congr rfl fun χ _ ↦ bcsAlpha_symbol_neg hT hS χ)
      · rw [Finset.disjoint_left]
        intro χ h h'
        obtain ⟨χ', h1, rfl⟩ := Finset.mem_image.mp h'
        exact hQ χ' h1 h
    rw [div_pow, h2, div_eq_iff (pow_ne_zero 2 h0), mul_comm]
    exact h7

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Unique p] in
/-- The scales at which some `α(χ)` vanishes are finite in number. -/
private theorem finite_zeros
    (e : K × p ≃ m) (f : K × q ≃ k) (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    {s : ℂ | ∃ χ, contractAlpha e f S (s ^ 2 • T) χ = 0}.Finite := by
  rw [Set.ofPred_exists]
  refine Set.finite_iUnion fun χ ↦ ?_
  obtain ⟨P, hP⟩ := exists_polynomial_bcsAlpha (bondSymbol f S χ) (siteSymbol e f T χ)
  have h0 : P ≠ 0 := by
    rintro rfl
    have h := hP 0
    rw [Polynomial.eval_zero, bcsAlpha_zero_smul] at h
    exact zero_ne_one h
  refine (P.roots.toFinset.finite_toSet).subset fun s hs ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot, hP]
  rw [Set.mem_ofPred_eq, contractAlpha, siteSymbol_smul] at hs
  exact hs

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Unique p] in
private theorem continuous_contractAlpha
    (e : K × p ≃ m) (f : K × q ≃ k) (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ)
    (χ : AddChar K ℂ) : Continuous fun s : ℂ ↦ contractAlpha e f S (s ^ 2 • T) χ := by
  obtain ⟨P, hP⟩ := exists_polynomial_bcsAlpha (bondSymbol f S χ) (siteSymbol e f T χ)
  simp only [contractAlpha, siteSymbol_smul, ← hP]
  exact P.continuous

omit [Fintype k] [DecidableEq k] in
private theorem continuous_state
    (e : K × p ≃ m) (f : K × q ≃ k) (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ)
    (Q : Finset (AddChar K ℂ)) :
    Continuous fun s : ℂ ↦ bcsState (momentumModes e) (- ·) (contractAlpha e f S (s ^ 2 • T))
      (contractBeta e f S (s ^ 2 • T)) Q 1 :=
  continuous_bcsState _ _ _ (fun χ _ ↦ continuous_contractAlpha e f S T χ)
    (fun χ _ ↦ by
      simp only [contractBeta, siteSymbol_smul]
      exact continuous_bcsBeta _ _ _ _ _) _

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Unique p] in
private theorem dense_compl_zeros
    (e : K × p ≃ m) (f : K × q ≃ k) (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    Dense {s : ℂ | ∃ χ, contractAlpha e f S (s ^ 2 • T) χ = 0}ᶜ :=
  (finite_zeros e f S T).countable.dense_compl ℝ

/-- **The BCS form of the Gaussian map** (source `BCSnnormd`): the contraction of any two
translation-invariant pairing states is `z ∏_{χ ∈ Q} (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩` with `z²` the
product of `α` over the unpaired momenta. Nothing is assumed on the vacuum amplitude: the
contraction may have filled pairs, where `α(χ) = 0`, and it may vanish. Source: arXiv:1507.08837,
lines 962–968. -/
theorem exists_contract_eq_smul_bcsState_symbol
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) :
    ∃ z : ℂ, z ^ 2 = ∏ χ with -χ = χ, contractAlpha e f S T χ ∧
      contract (gaussianState S) (gaussianState T) =
        z • bcsState (momentumModes e) (- ·) (contractAlpha e f S T) (contractBeta e f S T) Q
          1 := by
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff_seq_limit.mp (dense_compl_zeros e f S T 1)
  have h1 : ∀ i, ∃ y : ℂ, contract (gaussianState S) (gaussianState (s i ^ 2 • T)) =
        y • bcsState (momentumModes e) (- ·) (contractAlpha e f S (s i ^ 2 • T))
          (contractBeta e f S (s i ^ 2 • T)) Q 1 ∧
      y ^ 2 = ∏ χ with -χ = χ, contractAlpha e f S (s i ^ 2 • T) χ := fun i ↦ by
    obtain ⟨y, h1, h2, -⟩ := contract_of_ne_zero (isBlockCirculant_smul hT (s i ^ 2)) hS hQ hQ'
      fun χ h ↦ hs i ⟨χ, h⟩
    exact ⟨y, h1, h2⟩
  choose y hy hy' using h1
  have h2 : Tendsto (fun i ↦ y i ^ 2) atTop (𝓝 (∏ χ with -χ = χ, contractAlpha e f S T χ)) := by
    have h3 : Continuous fun s : ℂ ↦ ∏ χ with -χ = χ, contractAlpha e f S (s ^ 2 • T) χ :=
      continuous_finsetProd _ fun χ _ ↦ continuous_contractAlpha e f S T χ
    have h4 := (h3.tendsto 1).comp hs'
    rw [one_pow, one_smul] at h4
    exact h4.congr fun i ↦ (hy' i).symm
  obtain ⟨C, hC⟩ := (h2.norm.bddAbove_range)
  have h5 : ∀ i, y i ∈ Metric.closedBall (0 : ℂ) (√C) := fun i ↦ by
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← norm_pow]
    exact hC (Set.mem_range_self i)
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0 : ℂ) (√C)).tendsto_subseq h5
  refine ⟨z, tendsto_nhds_unique (hz.pow 2) (h2.comp hφ.tendsto_atTop), ?_⟩
  have h6 := ((continuous_contract_smul S T).tendsto 1).comp (hs'.comp hφ.tendsto_atTop)
  have h7 := hz.smul (((continuous_state e f S T Q).tendsto 1).comp (hs'.comp hφ.tendsto_atTop))
  rw [one_pow, one_smul] at h6 h7
  exact tendsto_nhds_unique h6 (h7.congr fun i ↦ (hy (φ i)).symm)

omit [Unique p] in
/-- The vacuum amplitude of the contraction at `T = 0`. -/
private theorem fockInner_one_contract_zero (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    fockInner m 1 (contract (gaussianState S) (gaussianState ((0 : ℂ) ^ 2 • T))) = 1 := by
  have h3 : gaussianState ((0 : ℂ) ^ 2 • T) = 1 := by
    rw [zero_pow two_ne_zero, zero_smul, gaussianState, gaussianOp, map_zero,
      IsNilpotent.exp_zero, one_apply_eq_self]
  have h4 : (1 : Fock m) = gaussianState 0 := by
    rw [gaussianState, gaussianOp, map_zero, IsNilpotent.exp_zero, one_apply_eq_self]
  rw [h3, fockInner_contract, ← star_fockInner, h4, prodVec_gaussianState,
    fockInner_one_gaussianState, star_one]

/-- The vacuum amplitude in terms of square roots at the unpaired momenta. -/
private theorem eqOn_amplitude
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) {r : AddChar K ℂ → ℂ → ℂ}
    (hr : ∀ χ, -χ = χ → Continuous (r χ)) (hr0 : ∀ χ, -χ = χ → r χ 0 = 1)
    (hr2 : ∀ χ, -χ = χ → ∀ s, r χ s ^ 2 = contractAlpha e f S (s ^ 2 • T) χ) :
    Set.EqOn (fun s : ℂ ↦ fockInner m 1
      (contract (gaussianState S) (gaussianState (s ^ 2 • T))))
      (fun s ↦ (∏ χ with -χ = χ, r χ s) * ∏ χ ∈ Q, contractAlpha e f S (s ^ 2 • T) χ)
      {s : ℂ | ∃ χ, contractAlpha e f S (s ^ 2 • T) χ = 0}ᶜ := by
  have hc : Continuous fun s : ℂ ↦ ∏ χ with -χ = χ, r χ s :=
    continuous_finsetProd _ fun χ hχ ↦ hr χ (Finset.mem_filter.mp hχ).2
  have hA : Continuous fun s : ℂ ↦ ∏ χ ∈ Q, contractAlpha e f S (s ^ 2 • T) χ :=
    continuous_finsetProd _ fun χ _ ↦ continuous_contractAlpha e f S T χ
  have hR : ∀ s, (∏ χ with -χ = χ, r χ s) ^ 2 =
      ∏ χ with -χ = χ, contractAlpha e f S (s ^ 2 • T) χ := fun s ↦ by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun χ hχ ↦ hr2 χ (Finset.mem_filter.mp hχ).2 s
  have h0 : (0 : ℂ) ∈ {s : ℂ | ∃ χ, contractAlpha e f S (s ^ 2 • T) χ = 0}ᶜ := by
    rintro ⟨χ, h⟩
    rw [contractAlpha, siteSymbol_smul, bcsAlpha_zero_smul] at h
    exact one_ne_zero h
  refine IsPreconnected.eq_of_sq_eq
    ((finite_zeros e f S T).countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
    ((LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_contract_smul S T)).continuousOn (hc.mul hA).continuousOn (fun s hs ↦ ?_)
    (fun {s} hs ↦ ?_) h0 ?_
  · obtain ⟨y, -, h2, h3⟩ := contract_of_ne_zero (isBlockCirculant_smul hT (s ^ 2)) hS hQ hQ'
      fun χ h ↦ hs ⟨χ, h⟩
    simp only [Pi.pow_apply]
    rw [← h3, mul_pow, mul_pow, h2, hR]
  · refine mul_ne_zero (fun h ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun χ _ h ↦ hs ⟨χ, h⟩)
    have h2 := hR s
    rw [h, zero_pow two_ne_zero] at h2
    obtain ⟨χ, -, h3⟩ := Finset.prod_eq_zero_iff.mp h2.symm
    exact hs ⟨χ, h3⟩
  · have h2 : ∀ χ, contractAlpha e f S ((0 : ℂ) ^ 2 • T) χ = 1 := fun χ ↦ by
      rw [contractAlpha, siteSymbol_smul, bcsAlpha_zero_smul]
    simp only [h2, Finset.prod_const_one, mul_one]
    rw [Finset.prod_congr rfl fun χ hχ ↦ hr0 χ (Finset.mem_filter.mp hχ).2,
      Finset.prod_const_one, fockInner_one_contract_zero]

/-- **The BCS form with the factors of the unpaired momenta**: if `α̃_s(χ)` are square roots of
`α(χ)` at the momenta with `-χ = χ` for the matrices `s² T`, continuous in `s` and equal to `1` at
`s = 0`, then the contraction is
`∏_{-χ = χ} α̃(χ) ∏_{χ ∈ Q} (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`. Source: arXiv:1507.08837, `BCSnnormd`
and Statement `th:unpaired`, lines 962–968 and 1031–1036. -/
theorem contract_eq_prod_smul_bcsState
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) {r : AddChar K ℂ → ℂ → ℂ}
    (hr : ∀ χ, -χ = χ → Continuous (r χ)) (hr0 : ∀ χ, -χ = χ → r χ 0 = 1)
    (hr2 : ∀ χ, -χ = χ → ∀ s, r χ s ^ 2 = contractAlpha e f S (s ^ 2 • T) χ) :
    contract (gaussianState S) (gaussianState T) =
      (∏ χ with -χ = χ, r χ 1) • bcsState (momentumModes e) (- ·) (contractAlpha e f S T)
        (contractBeta e f S T) Q 1 := by
  have hc : Continuous fun s : ℂ ↦ ∏ χ with -χ = χ, r χ s :=
    continuous_finsetProd _ fun χ hχ ↦ hr χ (Finset.mem_filter.mp hχ).2
  have h1 := eqOn_amplitude hT hS hQ hQ' hr hr0 hr2
  have h2 : ∀ s ∈ {s : ℂ | ∃ χ, contractAlpha e f S (s ^ 2 • T) χ = 0}ᶜ,
      contract (gaussianState S) (gaussianState (s ^ 2 • T)) =
        (∏ χ with -χ = χ, r χ s) • bcsState (momentumModes e) (- ·)
          (contractAlpha e f S (s ^ 2 • T)) (contractBeta e f S (s ^ 2 • T)) Q 1 := fun s hs ↦ by
    obtain ⟨y, h2, -, h3⟩ := contract_of_ne_zero (isBlockCirculant_smul hT (s ^ 2)) hS hQ hQ'
      fun χ h ↦ hs ⟨χ, h⟩
    have h4 := h3.trans (h1 hs)
    rw [← mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun χ _ h ↦ hs ⟨χ, h⟩) h4]
    exact h2
  have h5 : Continuous fun s : ℂ ↦ (∏ χ with -χ = χ, r χ s) • bcsState (momentumModes e) (- ·)
      (contractAlpha e f S (s ^ 2 • T)) (contractBeta e f S (s ^ 2 • T)) Q 1 :=
    hc.smul (continuous_state e f S T Q)
  have h3 := congrFun ((continuous_contract_smul S T).ext_on (dense_compl_zeros e f S T) h5 h2) 1
  simp only [one_pow, one_smul] at h3
  exact h3

/-- **The squared norm of the contraction**, `∏_{-χ = χ} |α(χ)| ∏_{χ ∈ Q} (|α(χ)|² + |β(χ)|²)`.
Source: arXiv:1507.08837, `BCSnnormd`, lines 962–968. -/
theorem fockInner_contract_self
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) :
    fockInner m (contract (gaussianState S) (gaussianState T))
        (contract (gaussianState S) (gaussianState T)) =
      ((∏ χ with -χ = χ, ‖contractAlpha e f S T χ‖ : ℝ) : ℂ) *
        ∏ χ ∈ Q, (star (contractAlpha e f S T χ) * contractAlpha e f S T χ +
          star (contractBeta e f S T χ) * contractBeta e f S T χ) := by
  classical
  obtain ⟨z, hz, h⟩ := exists_contract_eq_smul_bcsState_symbol hT hS hQ hQ'
  have h1 : star z * z = ((∏ χ with -χ = χ, ‖contractAlpha e f S T χ‖ : ℝ) : ℂ) := by
    rw [← norm_prod, ← hz, norm_pow, mul_comm, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [h, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_smul, smul_eq_mul,
    fockInner_bcsState (momentumModes_mul_conjTranspose e) neg_involutive hQ
      (fun χ _ ↦ modeC_one _ χ), fockInner_one_one, mul_one, ← h1, mul_comm z]
  rfl

end FermionFock

end LGT
