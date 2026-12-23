/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The covariance matrix of a vector of the fermionic Fock space

For fermions with modes `n` and a vector `v ≠ 0` of the Fock space `Λ(ℂⁿ)`, with expectation
values `⟨K⟩ = ⟨v, K v⟩ / ⟨v, v⟩`, this file defines

* the **Dirac covariance matrix** `Γ = [[R̄, Q̄], [Q, R]]` with blocks
  `Q_{kl} = (i/2) ⟨[α_k, α_l]⟩` and `R_{kl} = (i/2) ⟨[α_k, α†_l]⟩`
  (`LGT.FermionFock.covDirac`);
* the **Majorana covariance matrix** `Γ_{ab} = (i/2) ⟨[γ_a, γ_b]⟩` of the operators
  `γ^{(1)}_k = α_k + α†_k`, `γ^{(2)}_k = i (α_k - α†_k)` (`LGT.FermionFock.covMajorana`).

Both are rows and columns of the matrix `C_{AB} = ⟨X_A X_B†⟩` of the `2|n|` operators
`X = (α†, α)` (`LGT.FermionFock.corr`): `Γ = i (C - 1/2)` for the Dirac form, and the Majorana form
is `S Γ S†` with `S = [[1, 1], [-i, i]]`, `S S† = 2`. The matrix `C` is positive semidefinite with
`1 - C` positive semidefinite as well, because `C_{AB} + ⟨X_B† X_A⟩ = δ_{AB}`. This gives
`Γ Γ† ≤ 1/4` and `Γ† Γ ≤ 1` in the two forms, and that equality in either form is equivalent to
`C² = C`.

The kernel of `C` consists of the vectors `w` for which `Σ_B w_B X_B†` annihilates `v`
(`LGT.FermionFock.corr_mulVec_eq_zero_iff`); this is how the covariance matrix determines a
Gaussian vector, in `LGTLean/Realization/FermionGaussian/Gaussian.lean`.

An isometry of the Fock space that transforms the `X_A` linearly transforms the covariance matrix
by conjugation; for the second quantization of a unitary matrix `U` this is `R ↦ U R U†`,
`Q ↦ U Q Uᵀ`.

Sources: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 677–682 (the
Majorana form, a real antisymmetric matrix with `Γ† Γ ≤ 1`), 1884–1900 (the Dirac form, its
symmetries and purity) and 2047–2056 (canonical transformations); Zohar and Cirac,
arXiv:1710.11013, `MC.tex`, lines 421–432 (the Majorana form).

## Main definitions

* `LGT.FermionFock.expect` — the expectation value.
* `LGT.FermionFock.nambu` — the operators `X = (α†, α)`.
* `LGT.FermionFock.corr`, `LGT.FermionFock.covQ`, `LGT.FermionFock.covR`,
  `LGT.FermionFock.covDirac`, `LGT.FermionFock.covMajorana`.

## Main results

* `LGT.FermionFock.covDirac_eq_corr`, `LGT.FermionFock.covMajorana_eq` — the relations of the
  three matrices.
* `LGT.FermionFock.covQ_transpose`, `LGT.FermionFock.covR_conjTranspose`,
  `LGT.FermionFock.covMajorana_transpose`, `LGT.FermionFock.star_covMajorana` — symmetries.
* `LGT.FermionFock.posSemidef_sub_covDirac_mul`,
  `LGT.FermionFock.posSemidef_one_sub_covMajorana_mul` — `Γ Γ† ≤ 1/4`, `Γ† Γ ≤ 1`.
* `LGT.FermionFock.covDirac_mul_conjTranspose_eq_iff`,
  `LGT.FermionFock.covMajorana_mul_self_eq_iff` — purity is `C² = C`.
* `LGT.FermionFock.covR_secondQ`, `LGT.FermionFock.covQ_secondQ` — canonical transformations.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Expectation values and the operators `(α†, α)` -/

omit [DecidableEq n] in
/-- **The expectation value** `⟨K⟩ = ⟨v, K v⟩ / ⟨v, v⟩` of an operator in a vector, linear in the
operator. Source: arXiv:1710.11013, lines 428–432. -/
def expect (v : Fock n) : Module.End ℂ (Fock n) →ₗ[ℂ] ℂ where
  toFun K := fockInner n v (K v) / fockInner n v v
  map_add' K L := by rw [LinearMap.add_apply, map_add, add_div]
  map_smul' z K := by
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_div_assoc, RingHom.id_apply, smul_eq_mul]

omit [DecidableEq n] in
theorem expect_apply (v : Fock n) (K : Module.End ℂ (Fock n)) :
    expect v K = fockInner n v (K v) / fockInner n v v :=
  rfl

omit [DecidableEq n] in
theorem expect_one {v : Fock n} (hv : v ≠ 0) : expect v 1 = 1 := by
  rw [expect_apply, one_apply_eq_self, div_self (fockInner_self_ne_zero hv)]

omit [DecidableEq n] in
/-- `⟨v, v⟩` is real. -/
theorem star_fockInner_self (v : Fock n) : star (fockInner n v v) = fockInner n v v :=
  star_fockInner v v

omit [DecidableEq n] in
/-- Expectation values depend on a vector only up to a scalar. -/
theorem expect_smul {z : ℂ} (hz : z ≠ 0) (v : Fock n) : expect (z • v) = expect v := by
  refine LinearMap.ext fun K ↦ ?_
  have hz' : starRingEnd ℂ z ≠ 0 := by simpa using hz
  simp only [expect_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hz, mul_div_mul_left _ _ hz']

omit [Fintype n] in
/-- **The operators `X = (α†, α)`**: `X_k = α†_k` in the first and `X_k = α_k` in the second
summand of `n ⊕ n`. The adjoint of `X_A` is `X` at the mode of `A` in the other summand,
`A.swap`. -/
def nambu : n ⊕ n → Module.End ℂ (Fock n) :=
  Sum.elim cdag c

omit [Fintype n] in
@[simp]
theorem nambu_inl (a : n) : nambu (Sum.inl a) = cdag a :=
  rfl

omit [Fintype n] in
@[simp]
theorem nambu_inr (a : n) : nambu (Sum.inr a) = c a :=
  rfl

/-- `⟨X_A u, v⟩ = ⟨u, X_A† v⟩`. -/
theorem fockInner_nambu_left (A : n ⊕ n) (u v : Fock n) :
    fockInner n (nambu A u) v = fockInner n u (nambu A.swap v) := by
  rcases A with a | a
  · exact fockInner_cdag_left a u v
  · exact fockInner_c_left a u v

omit [Fintype n] in
/-- **The anticommutation relations** `X_A X_B† + X_B† X_A = δ_{AB}`. -/
theorem nambu_mul_nambu_swap (A B : n ⊕ n) :
    nambu A * nambu B.swap + nambu B.swap * nambu A = if A = B then 1 else 0 := by
  rcases A with a | a <;> rcases B with b | b
  · simp only [Sum.swap_inl, nambu_inl, nambu_inr, Sum.inl.injEq]
    rw [add_comm, c_cdag, eq_comm]
    simp only [eq_comm]
  · simp [cdag_cdag]
  · simp [c_c]
  · simp [c_cdag]

omit [Fintype n] in
/-- `X_A X_B + X_B X_A = δ_{A, B†}`. -/
theorem nambu_mul_nambu (A B : n ⊕ n) :
    nambu A * nambu B + nambu B * nambu A = if A = B.swap then 1 else 0 := by
  simpa using nambu_mul_nambu_swap A B.swap

/-! ### The matrix `⟨X_A X_B†⟩` -/

/-- **The matrix `C_{AB} = ⟨X_A X_B†⟩`** of the operators `X = (α†, α)`. -/
def corr (v : Fock n) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.of fun A B ↦ expect v (nambu A * nambu B.swap)

theorem corr_apply (v : Fock n) (A B : n ⊕ n) :
    corr v A B = expect v (nambu A * nambu B.swap) :=
  rfl

/-- `C_{AB} = ⟨X_A† v, X_B† v⟩ / ⟨v, v⟩`. -/
theorem corr_eq_fockInner (v : Fock n) (A B : n ⊕ n) :
    corr v A B = fockInner n (nambu A.swap v) (nambu B.swap v) / fockInner n v v := by
  rw [corr_apply, expect_apply, fockInner_nambu_left, Sum.swap_swap]
  rfl

theorem corr_smul {z : ℂ} (hz : z ≠ 0) (v : Fock n) : corr (z • v) = corr v := by
  ext A B
  rw [corr_apply, expect_smul hz, corr_apply]

theorem corr_conjTranspose (v : Fock n) : (corr v)ᴴ = corr v := by
  ext A B
  rw [conjTranspose_apply, corr_eq_fockInner, corr_eq_fockInner, star_div₀, star_fockInner,
    star_fockInner]

theorem isHermitian_corr (v : Fock n) : (corr v).IsHermitian :=
  corr_conjTranspose v

/-- **Particle-hole symmetry**: `C_{AB} + C_{B†A†} = δ_{AB}`. -/
theorem corr_add_corr_swap {v : Fock n} (hv : v ≠ 0) (A B : n ⊕ n) :
    corr v A B + corr v B.swap A.swap = (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) A B := by
  rw [corr_apply, corr_apply, Sum.swap_swap, ← map_add, nambu_mul_nambu_swap, Matrix.one_apply]
  split_ifs
  · exact expect_one hv
  · exact map_zero _

/-- `1 - C = ⟨X_B† X_A⟩` is the transpose of `C` with creation and annihilation exchanged. -/
theorem one_sub_corr {v : Fock n} (hv : v ≠ 0) :
    1 - corr v = ((corr v).submatrix Sum.swap Sum.swap)ᵀ := by
  ext A B
  rw [Matrix.sub_apply, ← corr_add_corr_swap hv, add_sub_cancel_left]
  rfl

omit [DecidableEq n] in
/-- `⟨Σ_A z_A y_A, Σ_B w_B y_B⟩`. -/
theorem fockInner_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (z : ι → ℂ) (w : κ → ℂ)
    (y : ι → Fock n) (y' : κ → Fock n) :
    fockInner n (∑ i, z i • y i) (∑ j, w j • y' j) =
      ∑ i, ∑ j, star (z i) * w j * fockInner n (y i) (y' j) := by
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, starRingEnd_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `w† C w = ‖Σ_B w_B X_B† v‖² / ‖v‖²`. -/
theorem star_dotProduct_corr_mulVec (v : Fock n) (w : n ⊕ n → ℂ) :
    star w ⬝ᵥ (corr v *ᵥ w) = fockInner n (∑ B, w B • nambu B.swap v)
      (∑ B, w B • nambu B.swap v) / fockInner n v v := by
  rw [fockInner_sum_smul]
  simp only [dotProduct, mulVec, corr_eq_fockInner, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`C` is positive semidefinite.** -/
theorem posSemidef_corr (v : Fock n) : (corr v).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_corr v) fun w ↦ by
    rw [star_dotProduct_corr_mulVec]
    exact div_nonneg (fockInner_self_nonneg _) (fockInner_self_nonneg _)

/-- **`1 - C` is positive semidefinite.** -/
theorem posSemidef_one_sub_corr {v : Fock n} (hv : v ≠ 0) : (1 - corr v).PosSemidef := by
  rw [one_sub_corr hv]
  exact ((posSemidef_corr v).submatrix _).transpose

/-- `C - C²` is positive semidefinite. -/
theorem posSemidef_corr_sub_mul_self {v : Fock n} (hv : v ≠ 0) :
    (corr v - corr v * corr v).PosSemidef := by
  have h1 := (posSemidef_one_sub_corr hv).mul_mul_conjTranspose_same (corr v)
  have h2 := (posSemidef_corr v).mul_mul_conjTranspose_same (1 - corr v)
  rw [conjTranspose_sub, conjTranspose_one] at h2
  rw [corr_conjTranspose] at h1 h2
  convert h1.add h2 using 1
  noncomm_ring

/-- **The kernel of `C`**: `C w = 0` if and only if `Σ_B w_B X_B†` annihilates `v`. -/
theorem corr_mulVec_eq_zero_iff {v : Fock n} (hv : v ≠ 0) (w : n ⊕ n → ℂ) :
    corr v *ᵥ w = 0 ↔ ∑ B, w B • nambu B.swap v = 0 := by
  rw [← (posSemidef_corr v).dotProduct_mulVec_zero_iff, star_dotProduct_corr_mulVec,
    div_eq_zero_iff, or_iff_left (fockInner_self_ne_zero hv), fockInner_self_eq_zero_iff]

/-- **The kernel of `1 - C`**: `(1 - C) w = 0` if and only if `Σ_A w̄_A X_A` annihilates `v`. -/
theorem one_sub_corr_mulVec_eq_zero_iff {v : Fock n} (hv : v ≠ 0) (w : n ⊕ n → ℂ) :
    (1 - corr v) *ᵥ w = 0 ↔ ∑ A, star (w A) • nambu A v = 0 := by
  have h : star w ⬝ᵥ ((1 - corr v) *ᵥ w) = fockInner n (∑ A, star (w A) • nambu A v)
      (∑ A, star (w A) • nambu A v) / fockInner n v v := by
    rw [fockInner_sum_smul, Finset.sum_comm, one_sub_corr hv]
    simp only [dotProduct, mulVec, corr_eq_fockInner, Pi.star_apply, Finset.mul_sum,
      Finset.sum_div, transpose_apply, submatrix_apply, Sum.swap_swap, star_star]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← (posSemidef_one_sub_corr hv).dotProduct_mulVec_zero_iff, h, div_eq_zero_iff,
    or_iff_left (fockInner_self_ne_zero hv), fockInner_self_eq_zero_iff]

/-! ### The Dirac form -/

/-- **The block `Q_{kl} = (i/2) ⟨[α_k, α_l]⟩`** of the covariance matrix. Source:
arXiv:1507.08837, line 1894. -/
def covQ (v : Fock n) : Matrix n n ℂ :=
  Matrix.of fun k l ↦ Complex.I / 2 * expect v (c k * c l - c l * c k)

/-- **The block `R_{kl} = (i/2) ⟨[α_k, α†_l]⟩`** of the covariance matrix. Source:
arXiv:1507.08837, line 1895. -/
def covR (v : Fock n) : Matrix n n ℂ :=
  Matrix.of fun k l ↦ Complex.I / 2 * expect v (c k * cdag l - cdag l * c k)

/-- **The covariance matrix in the Dirac form** `Γ = [[R̄, Q̄], [Q, R]]`. Source:
arXiv:1507.08837, lines 1886–1891. -/
def covDirac (v : Fock n) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks ((covR v).map star) ((covQ v).map star) (covQ v) (covR v)

omit [Fintype n] in
/-- `[X_A, X_B†] = 2 X_A X_B† - δ_{AB}`. -/
theorem nambu_commutator (A B : n ⊕ n) :
    nambu A * nambu B.swap - nambu B.swap * nambu A =
      (2 : ℂ) • (nambu A * nambu B.swap) - if A = B then 1 else 0 := by
  rw [← nambu_mul_nambu_swap A B, two_smul]
  abel

/-- `(i/2) ⟨[X_A, X_B†]⟩ = i (C_{AB} - δ_{AB}/2)`. -/
theorem expect_nambu_commutator {v : Fock n} (hv : v ≠ 0) (A B : n ⊕ n) :
    Complex.I / 2 * expect v (nambu A * nambu B.swap - nambu B.swap * nambu A) =
      (Complex.I • (corr v - (1 / 2 : ℂ) • 1)) A B := by
  rw [nambu_commutator, map_sub, map_smul, ← corr_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply]
  split_ifs
  · rw [expect_one hv]
    simp only [smul_eq_mul]
    ring
  · rw [map_zero]
    simp only [smul_eq_mul]
    ring

/-- `R̄` and `Q̄` are the commutators of the adjoint operators. -/
theorem star_expect_commutator (v : Fock n) (A B : n ⊕ n) :
    star (Complex.I / 2 * expect v (nambu A * nambu B.swap - nambu B.swap * nambu A)) =
      Complex.I / 2 *
        expect v (nambu A.swap * nambu B - nambu B * nambu A.swap) := by
  have h : ∀ A B : n ⊕ n, star (expect v (nambu A * nambu B)) =
      expect v (nambu B.swap * nambu A.swap) := fun A B ↦ by
    rw [expect_apply, expect_apply, star_div₀, star_fockInner, star_fockInner,
      mul_apply_eq_comp, fockInner_nambu_left, fockInner_nambu_left]
    rfl
  rw [star_mul', map_sub, star_sub, h, h, Sum.swap_swap, map_sub, star_div₀]
  simp only [RCLike.star_def, Complex.conj_I, map_ofNat]
  ring

/-- **The entries of the Dirac form**: `Γ_{AB} = (i/2) ⟨[X_A, X_B†]⟩` for `X = (α†, α)`. -/
theorem covDirac_apply (v : Fock n) (A B : n ⊕ n) :
    covDirac v A B =
      Complex.I / 2 * expect v (nambu A * nambu B.swap - nambu B.swap * nambu A) := by
  rcases A with a | a <;> rcases B with b | b
  · exact star_expect_commutator v (Sum.inr a) (Sum.inr b)
  · exact star_expect_commutator v (Sum.inr a) (Sum.inl b)
  · rfl
  · rfl

/-- **The covariance matrix is `Γ = i (C - 1/2)`.** -/
theorem covDirac_eq_corr {v : Fock n} (hv : v ≠ 0) :
    covDirac v = Complex.I • (corr v - (1 / 2 : ℂ) • 1) := by
  ext A B
  rw [covDirac_apply, expect_nambu_commutator hv]

/-- `C = 1/2 - i Γ`. -/
theorem corr_eq_covDirac {v : Fock n} (hv : v ≠ 0) :
    corr v = (1 / 2 : ℂ) • 1 - Complex.I • covDirac v := by
  rw [covDirac_eq_corr hv, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Vectors with the same covariance matrix have the same matrix `C`. -/
theorem corr_eq_of_covDirac_eq {v w : Fock n} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : covDirac v = covDirac w) : corr v = corr w := by
  rw [corr_eq_covDirac hv, corr_eq_covDirac hw, h]

omit [DecidableEq n] in
/-- **`Q` is antisymmetric.** Source: arXiv:1507.08837, lines 1898–1899. -/
theorem covQ_transpose (v : Fock n) : (covQ v)ᵀ = -covQ v := by
  ext k l
  rw [transpose_apply, Matrix.neg_apply, covQ, of_apply, of_apply, ← mul_neg, ← map_neg, neg_sub]

/-- **`R` is anti-Hermitian.** Source: arXiv:1507.08837, lines 1898–1899. -/
theorem covR_conjTranspose (v : Fock n) : (covR v)ᴴ = -covR v := by
  ext k l
  rw [conjTranspose_apply, Matrix.neg_apply]
  refine (star_expect_commutator v (Sum.inr l) (Sum.inr k)).trans ?_
  rw [covR, of_apply, ← mul_neg, ← map_neg, neg_sub]
  rfl

/-- The covariance matrix is anti-Hermitian. -/
theorem covDirac_conjTranspose (v : Fock n) : (covDirac v)ᴴ = -covDirac v := by
  ext A B
  rw [conjTranspose_apply, Matrix.neg_apply, covDirac_apply, star_expect_commutator,
    covDirac_apply, ← mul_neg, ← map_neg, neg_sub]

/-- `Γ Γ† = 1/4 - (C - C²)`. -/
theorem covDirac_mul_conjTranspose {v : Fock n} (hv : v ≠ 0) :
    covDirac v * (covDirac v)ᴴ = (1 / 4 : ℂ) • 1 - (corr v - corr v * corr v) := by
  rw [covDirac_conjTranspose, covDirac_eq_corr hv, mul_neg, smul_mul_smul_comm, Complex.I_mul_I,
    neg_one_smul, neg_neg, sub_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  module

/-- **`Γ Γ† ≤ 1/4`** in the Dirac form. -/
theorem posSemidef_sub_covDirac_mul {v : Fock n} (hv : v ≠ 0) :
    ((1 / 4 : ℂ) • 1 - covDirac v * (covDirac v)ᴴ).PosSemidef := by
  rw [covDirac_mul_conjTranspose hv, sub_sub_cancel]
  exact posSemidef_corr_sub_mul_self hv

/-- **Purity in the Dirac form**: `Γ Γ† = 1/4` if and only if `C² = C`. Source:
arXiv:1507.08837, lines 1899–1900. -/
theorem covDirac_mul_conjTranspose_eq_iff {v : Fock n} (hv : v ≠ 0) :
    covDirac v * (covDirac v)ᴴ = (1 / 4 : ℂ) • 1 ↔ corr v * corr v = corr v := by
  rw [covDirac_mul_conjTranspose hv, sub_eq_self, sub_eq_zero, eq_comm]

/-! ### The Majorana form -/

omit [Fintype n] in
/-- **The Majorana operators** `γ^{(1)}_k = α_k + α†_k` (the first summand of `n ⊕ n`; it is
`LGT.FermionFock.majorana`) and `γ^{(2)}_k = i (α_k - α†_k)` (the second). Source:
arXiv:1710.11013, line 422; arXiv:1507.08837, lines 2202–2204. -/
def majoranaMode : n ⊕ n → Module.End ℂ (Fock n) :=
  Sum.elim majorana fun a ↦ Complex.I • (c a - cdag a)

omit [Fintype n] in
/-- **The Majorana algebra** `{γ_a, γ_b} = 2 δ_{ab}`. Source: arXiv:1710.11013, line 426. -/
theorem majoranaMode_mul_majoranaMode (A B : n ⊕ n) :
    majoranaMode A * majoranaMode B + majoranaMode B * majoranaMode A =
      if A = B then 2 else 0 := by
  have h : ∀ (a b : n) (z w : ℂ), (c a + z • cdag a) * (c b + w • cdag b) +
      (c b + w • cdag b) * (c a + z • cdag a) =
      if a = b then (z + w) • (1 : Module.End ℂ (Fock n)) else 0 := fun a b z w ↦ by
    have e : (c a + z • cdag a) * (c b + w • cdag b) + (c b + w • cdag b) * (c a + z • cdag a) =
        (c a * c b + c b * c a) + w • (c a * cdag b + cdag b * c a) +
          z • (c b * cdag a + cdag a * c b) + (z * w) • (cdag a * cdag b + cdag b * cdag a) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [e, c_c, cdag_cdag, c_cdag, c_cdag]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      module
    · simp [hab, Ne.symm hab]
  have h1 : ∀ a : n, majoranaMode (Sum.inl a) = c a + (1 : ℂ) • cdag a := fun a ↦ by
    rw [one_smul]; rfl
  have h2 : ∀ a : n, majoranaMode (Sum.inr a) = Complex.I • (c a + (-1 : ℂ) • cdag a) := fun a ↦ by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rcases A with a | a <;> rcases B with b | b
  · rw [h1, h1, h]
    simp only [Sum.inl.injEq]
    split_ifs
    · rw [one_add_one_eq_two, ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one]; rfl
    · rfl
  · rw [h1, h2, mul_smul_comm, smul_mul_assoc, ← smul_add, h]
    simp
  · rw [h1, h2, mul_smul_comm, smul_mul_assoc, ← smul_add, h]
    simp
  · rw [h2, h2, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, h]
    simp only [Sum.inr.injEq]
    split_ifs
    · rw [smul_smul, Complex.I_mul_I, show (-1 : ℂ) * (-1 + -1) = 2 by norm_num,
        ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one]; rfl
    · rw [smul_zero]

/-- **The covariance matrix in the Majorana form** `Γ_{ab} = (i/2) ⟨[γ_a, γ_b]⟩`. Source:
arXiv:1710.11013, lines 428–432; arXiv:1507.08837, label `Gamma`, lines 678–680. -/
def covMajorana (v : Fock n) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.of fun A B ↦ Complex.I / 2 *
    expect v (majoranaMode A * majoranaMode B - majoranaMode B * majoranaMode A)

variable (n) in
omit [Fintype n] in
/-- The matrix `S = [[1, 1], [-i, i]]` with `γ_A = Σ_B S_{AB} X_B`. -/
def majoranaChange : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 1 (-Complex.I • 1) (Complex.I • 1)

theorem majoranaChange_mul_conjTranspose :
    majoranaChange n * (majoranaChange n)ᴴ = (2 : ℂ) • 1 := by
  rw [majoranaChange, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_smul]
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one,
    star_neg, RCLike.star_def, Complex.conj_I, neg_neg]
  congr 1 <;> simp [two_smul]

theorem majoranaChange_conjTranspose_mul :
    (majoranaChange n)ᴴ * majoranaChange n = (2 : ℂ) • 1 := by
  rw [majoranaChange, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_smul]
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one,
    star_neg, RCLike.star_def, Complex.conj_I, neg_neg]
  congr 1 <;> simp [two_smul]

/-- `γ_A = Σ_B S_{AB} X_B`. -/
theorem majoranaMode_eq_sum_nambu (A : n ⊕ n) :
    majoranaMode A = ∑ B, majoranaChange n A B • nambu B := by
  rcases A with a | a
  · simp only [majoranaMode, Sum.elim_inl, majorana, Fintype.sum_sum_type, majoranaChange,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, nambu_inl, nambu_inr]
    exact add_comm _ _
  · simp only [majoranaMode, Sum.elim_inr, Fintype.sum_sum_type, majoranaChange,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, neg_smul, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      nambu_inl, nambu_inr, smul_sub, Finset.sum_neg_distrib]
    abel

/-- `γ_A = Σ_B S̄_{AB} X_B†`: the Majorana operators are self-adjoint. -/
theorem majoranaMode_eq_sum_nambu_swap (A : n ⊕ n) :
    majoranaMode A = ∑ B, star (majoranaChange n A B) • nambu B.swap := by
  rw [majoranaMode_eq_sum_nambu, ← (Equiv.sumComm n n).sum_comp]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  congr 1
  rcases A with a | a <;> rcases B with b | b <;>
    simp only [majoranaChange, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr] <;>
    split_ifs <;> simp

/-- The Majorana operators are self-adjoint. -/
theorem fockInner_majoranaMode_left (A : n ⊕ n) (u v : Fock n) :
    fockInner n (majoranaMode A u) v = fockInner n u (majoranaMode A v) := by
  conv_lhs => rw [majoranaMode_eq_sum_nambu]
  conv_rhs => rw [majoranaMode_eq_sum_nambu_swap]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, fockInner_nambu_left,
    starRingEnd_apply, RingHom.id_apply]

/-- **The Majorana form is `S Γ S†`** for the Dirac form `Γ`. -/
theorem covMajorana_eq {v : Fock n} (hv : v ≠ 0) :
    covMajorana v = majoranaChange n * covDirac v * (majoranaChange n)ᴴ := by
  ext A B
  have h : majoranaMode A * majoranaMode B - majoranaMode B * majoranaMode A =
      ∑ D, ∑ E, (majoranaChange n A D * star (majoranaChange n B E)) •
        (nambu D * nambu E.swap - nambu E.swap * nambu D) := by
    rw [majoranaMode_eq_sum_nambu A, majoranaMode_eq_sum_nambu_swap B]
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [covMajorana, of_apply, h, covDirac_eq_corr hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul,
    ← expect_nambu_commutator hv, conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun E _ ↦ by ring

/-- `Γ_D = S† Γ_M S / 4`. -/
theorem covDirac_eq_covMajorana {v : Fock n} (hv : v ≠ 0) :
    covDirac v = (1 / 4 : ℂ) • ((majoranaChange n)ᴴ * covMajorana v * majoranaChange n) := by
  have h : (majoranaChange n)ᴴ * covMajorana v * majoranaChange n =
      ((majoranaChange n)ᴴ * majoranaChange n) * covDirac v *
        ((majoranaChange n)ᴴ * majoranaChange n) := by
    rw [covMajorana_eq hv]
    simp only [Matrix.mul_assoc]
  rw [h, majoranaChange_conjTranspose_mul]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
  norm_num

/-- **The Majorana form is antisymmetric.** Source: arXiv:1507.08837, line 682. -/
theorem covMajorana_transpose (v : Fock n) : (covMajorana v)ᵀ = -covMajorana v := by
  ext k l
  rw [transpose_apply, Matrix.neg_apply, covMajorana, of_apply, of_apply, ← mul_neg, ← map_neg,
    neg_sub]

/-- **The Majorana form is real.** Source: arXiv:1507.08837, line 682. -/
theorem star_covMajorana_apply (v : Fock n) (A B : n ⊕ n) :
    star (covMajorana v A B) = covMajorana v A B := by
  have h : ∀ A B : n ⊕ n, star (expect v (majoranaMode A * majoranaMode B)) =
      expect v (majoranaMode B * majoranaMode A) := fun A B ↦ by
    rw [expect_apply, expect_apply, star_div₀, star_fockInner, star_fockInner,
      mul_apply_eq_comp, fockInner_majoranaMode_left, fockInner_majoranaMode_left]
    rfl
  rw [covMajorana, of_apply, star_mul', map_sub, star_sub, h, h, star_div₀]
  simp only [RCLike.star_def, Complex.conj_I, map_ofNat]
  ring

/-- The Majorana form is anti-Hermitian. -/
theorem covMajorana_conjTranspose (v : Fock n) : (covMajorana v)ᴴ = -covMajorana v := by
  rw [← covMajorana_transpose]
  ext A B
  rw [conjTranspose_apply, star_covMajorana_apply, transpose_apply]

/-- `1 - Γ† Γ = 2 S (C - C²) S†` in the Majorana form. -/
theorem one_sub_covMajorana_mul {v : Fock n} (hv : v ≠ 0) :
    1 - (covMajorana v)ᴴ * covMajorana v =
      majoranaChange n * ((2 : ℂ) • (corr v - corr v * corr v)) * (majoranaChange n)ᴴ := by
  have h1 : (covMajorana v)ᴴ * covMajorana v =
      (2 : ℂ) • (majoranaChange n * (covDirac v * (covDirac v)ᴴ) * (majoranaChange n)ᴴ) := by
    have h2 : (covMajorana v)ᴴ * covMajorana v = -(majoranaChange n * covDirac v *
        ((majoranaChange n)ᴴ * majoranaChange n) * covDirac v * (majoranaChange n)ᴴ) := by
      rw [covMajorana_conjTranspose, neg_mul, covMajorana_eq hv]
      simp only [Matrix.mul_assoc]
    rw [h2, majoranaChange_conjTranspose_mul, covDirac_conjTranspose]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, smul_neg]
  rw [h1, covDirac_mul_conjTranspose hv, Matrix.mul_sub, Matrix.sub_mul]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, majoranaChange_mul_conjTranspose]
  module

/-- **`Γ† Γ ≤ 1`** in the Majorana form. Source: arXiv:1507.08837, line 682. -/
theorem posSemidef_one_sub_covMajorana_mul {v : Fock n} (hv : v ≠ 0) :
    (1 - (covMajorana v)ᴴ * covMajorana v).PosSemidef := by
  rw [one_sub_covMajorana_mul hv]
  exact ((posSemidef_corr_sub_mul_self hv).smul
    (by norm_num : (0 : ℂ) ≤ 2)).mul_mul_conjTranspose_same _

/-- **Purity in the Majorana form**: `Γ² = -1` if and only if `C² = C`. Source:
arXiv:1507.08837, lines 682 and 690. -/
theorem covMajorana_mul_self_eq_iff {v : Fock n} (hv : v ≠ 0) :
    covMajorana v * covMajorana v = -1 ↔ corr v * corr v = corr v := by
  have h := one_sub_covMajorana_mul hv
  rw [covMajorana_conjTranspose, Matrix.neg_mul, sub_neg_eq_add] at h
  constructor
  · intro h0
    rw [h0, add_neg_cancel] at h
    have h' : (majoranaChange n)ᴴ * (majoranaChange n * ((2 : ℂ) • (corr v - corr v * corr v)) *
        (majoranaChange n)ᴴ) * majoranaChange n = 0 := by
      rw [← h, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : (majoranaChange n)ᴴ * (majoranaChange n * ((2 : ℂ) • (corr v - corr v * corr v)) *
        (majoranaChange n)ᴴ) * majoranaChange n = ((majoranaChange n)ᴴ * majoranaChange n) *
          ((2 : ℂ) • (corr v - corr v * corr v)) * ((majoranaChange n)ᴴ * majoranaChange n) := by
      simp only [Matrix.mul_assoc]
    rw [h2, majoranaChange_conjTranspose_mul] at h'
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul,
      smul_eq_zero] at h'
    exact (sub_eq_zero.mp (h'.resolve_left (by norm_num))).symm
  · intro h0
    rw [h0, sub_self, smul_zero, Matrix.mul_zero, Matrix.zero_mul] at h
    exact eq_neg_of_add_eq_zero_right h

/-- Vectors with the same Majorana covariance matrix have the same Dirac covariance matrix. -/
theorem covMajorana_eq_iff {v w : Fock n} (hv : v ≠ 0) (hw : w ≠ 0) :
    covMajorana v = covMajorana w ↔ covDirac v = covDirac w :=
  ⟨fun h ↦ by rw [covDirac_eq_covMajorana hv, covDirac_eq_covMajorana hw, h],
    fun h ↦ by rw [covMajorana_eq hv, covMajorana_eq hw, h]⟩

/-! ### Canonical transformations -/

/-- **An isometry that transforms the operators `X_A` linearly conjugates `C`**: if
`X_A† B = B Σ_D W̄_{AD} X_D†` for an isometry `B`, then `C(B v) = W C(v) W†`. -/
theorem corr_map {B : Module.End ℂ (Fock n)} (W : Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (hB : ∀ u v, fockInner n (B u) (B v) = fockInner n u v)
    (hW : ∀ A v, nambu A.swap (B v) = B (∑ D, star (W A D) • nambu D.swap v)) (v : Fock n) :
    corr (B v) = W * corr v * Wᴴ := by
  ext A D
  rw [corr_eq_fockInner, hW, hW, hB, hB, fockInner_sum_smul]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div, corr_eq_fockInner, star_star,
    conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun E _ ↦ by ring

/-- `c†_a Λ(U) = Λ(U) Σ_b Ū_{ab} c†_b` for a unitary matrix `U`. -/
theorem cdag_secondQ_apply {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (a : n) (y : Fock n) :
    cdag a (secondQ U y) = ∑ b, star (U a b) • secondQ U (cdag b y) := by
  simp only [secondQ_cdag_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ d, ∑ b, star (U a b) * U d b = if a = d then 1 else 0 := fun d ↦ by
    have h := congrFun (congrFun hU d) a
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [conjTranspose_apply] at h
    simp only [mul_comm (star _), h, eq_comm]
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The covariance matrix under a canonical transformation**: `C ↦ W C W†` with
`W = Ū ⊕ U`, for the second quantization of a unitary matrix `U`. -/
theorem corr_secondQ {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (v : Fock n) :
    corr (secondQ U v) =
      fromBlocks (U.map star) 0 0 U * corr v * (fromBlocks (U.map star) 0 0 U)ᴴ := by
  refine corr_map _ (fockInner_secondQ_secondQ (mul_eq_one_comm.mp hU)) (fun A y ↦ ?_) v
  rcases A with a | a
  · simp [c_secondQ_apply, Fintype.sum_sum_type]
  · simp [cdag_secondQ_apply hU, Fintype.sum_sum_type]

omit [DecidableEq n] in
theorem map_ne_zero_of_isometry {B : Module.End ℂ (Fock n)}
    (hB : ∀ u v, fockInner n (B u) (B v) = fockInner n u v) {v : Fock n} (hv : v ≠ 0) :
    B v ≠ 0 := fun h ↦ hv <| fockInner_self_eq_zero_iff.mp <| by
  rw [← hB, h, map_zero]

theorem secondQ_ne_zero {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) {v : Fock n} (hv : v ≠ 0) :
    secondQ U v ≠ 0 :=
  map_ne_zero_of_isometry (fockInner_secondQ_secondQ (mul_eq_one_comm.mp hU)) hv

/-- **The Dirac form under a canonical transformation**: `Γ ↦ W Γ W†` with `W = Ū ⊕ U`. Source:
arXiv:1507.08837, lines 1934–1937 (the gauge transformation) and 2164–2171. -/
theorem covDirac_secondQ {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) {v : Fock n} (hv : v ≠ 0) :
    covDirac (secondQ U v) =
      fromBlocks (U.map star) 0 0 U * covDirac v * (fromBlocks (U.map star) 0 0 U)ᴴ := by
  have hW : fromBlocks (U.map star) 0 0 U * (fromBlocks (U.map star) 0 0 U)ᴴ = 1 := by
    have h : U.map star * (U.map star)ᴴ = 1 := by
      have h := congrArg (fun M : Matrix n n ℂ ↦ M.map (starRingEnd ℂ)) hU
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
      exact h
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, h, hU]
    simp
  rw [covDirac_eq_corr (secondQ_ne_zero hU hv), corr_secondQ hU, covDirac_eq_corr hv,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hW]

/-- **`R ↦ U R U†`** under a canonical transformation. Source: arXiv:1507.08837, line 2046. -/
theorem covR_secondQ {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) {v : Fock n} (hv : v ≠ 0) :
    covR (secondQ U v) = U * covR v * Uᴴ := by
  have h := congrArg toBlocks₂₂ (covDirac_secondQ hU hv)
  rw [covDirac, covDirac, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at h
  simpa using h

/-- **`Q ↦ U Q Uᵀ`** under a canonical transformation. Source: arXiv:1507.08837, line 2046. -/
theorem covQ_secondQ {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) {v : Fock n} (hv : v ≠ 0) :
    covQ (secondQ U v) = U * covQ v * Uᵀ := by
  have h := congrArg toBlocks₂₁ (covDirac_secondQ hU hv)
  have hs : (U.map star)ᴴ = Uᵀ := by ext; simp
  rw [covDirac, covDirac, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    hs] at h
  simpa using h

end FermionFock

end LGT
