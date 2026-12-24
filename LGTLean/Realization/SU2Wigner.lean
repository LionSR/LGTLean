/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2ClebschGordan
import LGTLean.Realization.SU2FischerInvariance
import LGTLean.TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import LGTLean.TauCeti.RepresentationTheory.SU2.ClebschGordan.Symmetry
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The Wigner matrices of `SU(2)` and the intertwining property of the Clebsch–Gordan coefficients

The representation of spin `j = k / 2` acts on the homogeneous polynomials of degree `k` by
`p(x) ↦ p(Mᵀ x)`, with matrices `LGT.SU2Irreps.rep k M` in the monomial basis
(`LGTLean/Realization/SU2Irreps.lean`). Its **Wigner matrices** `D^j(M)` are the matrices of the
same operators in the bases `e_a = x₀^{k-a} x₁^a / √((k - a)! a!)`, which are orthonormal for the
Fischer inner product: `D^j(M) = S rep_k(M) S⁻¹` with `S = diag √((k - a)! a!)`
(`LGT.SU2Irreps.wigner`). This file proves the following.

* They form a representation of the monoid of `2 × 2` matrices (`LGT.SU2Irreps.wigner_mul`,
  `LGT.SU2Irreps.wigner_one`), unitary on the unitary matrices
  (`LGT.SU2Irreps.wigner_mem_unitaryGroup`, from the invariance of the Fischer inner product),
  with `D^j(Mᵀ) = D^j(M)ᵀ` (`LGT.SU2Irreps.wigner_transpose`).
* `D^{1/2}(M) = M` exactly (`LGT.SU2Irreps.wigner_spinHalf`), and `D^0(M) = 1`.
* **The Clebsch–Gordan coefficients of Racah's formula** (`TauCeti.SU2.clebschGordan`, Edmonds'
  conventions, Condon–Shortley phases) **are intertwiners**: for every `M` of determinant one,
  in particular every `M ∈ SU(2)`,
  `Σ_{m₁ m₂} ⟨j₁ m₁ j₂ m₂ | j m⟩ D^{j₁}_{m₁ m₁'}(M) D^{j₂}_{m₂ m₂'}(M) =
  Σ_{m'} D^j_{m m'}(M) ⟨j₁ m₁' j₂ m₂' | j m'⟩`
  (`LGT.SU2Irreps.sum_clebschGordan_mul_wigner_mul_wigner`); that is, the matrix of the
  coefficients maps `V_{j₁} ⊗ V_{j₂}` onto `V_j` equivariantly. The case `j₂ = ½`, the one the
  link operators use, is `LGT.SU2Irreps.sum_clebschGordan_one_mul_wigner_mul`.

## Convention

The labelling is that of `LGTLean/Realization/SU2ClebschGordan.lean`: spin `j = J / 2` lives in
degree `J`, and the basis vector `|j μ⟩` is `e_a` with `a = j + μ`, the index of the doubled-spin
encoding of `TauCeti.SU2.clebschGordan`. In particular the spin-`½` label `0` is `μ = -½` (the
variable `x₀`) and `1` is `μ = +½` (the variable `x₁`), and in this labelling
`D^{1/2}(M) = M`, with no transpose and no conjugation. The entries are
`D^j_{a b}(M) = ⟨e_a, ρ(M) e_b⟩`, and `M ↦ D^j(M)` is multiplicative. The lowering operator
`J₋ e_{a+1} = √((a + 1)(k - a)) e_a` (`LGT.SU2Irreps.lowering`) has the positive matrix elements
`√((j + μ)(j - μ + 1))` of the Condon–Shortley convention; it is the generator of the upper
unipotent matrices, `D^j([[1, t], [0, 1]]) = exp(t J₋)` (`LGT.SU2Irreps.wigner_upper_eq_sum`).

The blocks of the link space transform by transposes: the coefficient matrix
`LGT.SU2Irreps.toOrthonormal` of `rep_k(M)ᵀ` is `D^j(M)ᵀ`
(`LGT.SU2Irreps.toOrthonormal_transpose_rep`), so a block `Ψ_J ↦ rep_J(g⁻¹)ᵀ Ψ_J` has the
coefficients `⟨J M M'|Ψ⟩ ↦ (D^J(g⁻¹)ᵀ Ψ̃)_{M M'}`, which is the left regular action on the matrix
elements `D^J_{M M'}` of the representation basis (arXiv:1409.3085v2, lines 440–493;
arXiv:1503.02312v2, lines 2190–2251).

## Proof of the intertwining property

The intertwining property is closed under products (`LGT.SU2Irreps.IntertwinesCG.mul`), and every
matrix of determinant one is a product of upper unipotent matrices `u(t)`, diagonal matrices
`diag(α, α⁻¹)` and the Weyl element `w = [[0, -1], [1, 0]]`, by the Bruhat decomposition
(`LGT.SU2Irreps.eq_upper_mul_weyl_mul_diagonal_mul_upper`). For each generator the property is a
statement about the coefficients alone.

* `diag(α, α⁻¹)`: the selection rule `m = m₁ + m₂` (`LGT.SU2Irreps.intertwinesCG_diagonal`).
* `w`: the symmetry `⟨j₁ m₁ j₂ m₂ | j m⟩ = (-1)^{j₁ + j₂ - j} ⟨j₁ -m₁ j₂ -m₂ | j -m⟩`
  [Edmonds, (3.5.17)] (`LGT.SU2Irreps.intertwinesCG_weyl`).
* `u(t)`: the raising recursion [Edmonds, (3.5.10)], which says that the coupling map intertwines
  the lowering operators (`LGT.SU2Irreps.pairLowering_comp_cgCoupling`); exponentiating the
  nilpotent operators gives the property (`LGT.SU2Irreps.intertwinesCG_upper`).

No transvectants and no Peter–Weyl theorem are needed. Like the rest of `LGT.SU2Irreps` this file
mentions no gauge theory and moves to QICLean with it, once QICLean can use the Clebsch–Gordan
coefficients of Tau Ceti (`docs/paper-gaps/su2_monomial_coupling.tex`).

## Main definitions

* `LGT.SU2Irreps.wigner` — the Wigner matrix `D^j(M)`.
* `LGT.SU2Irreps.wignerIrrep` — the Wigner representation `g ↦ D^j(D g)` of a group.
* `LGT.SU2Irreps.cgMatrix` — the coefficients `⟨j₁ m₁ j₂ m₂ | j m⟩` at fixed `m`, as a matrix.
* `LGT.SU2Irreps.IntertwinesCG` — the intertwining property at one matrix.
* `LGT.SU2Irreps.lowering` — the lowering operator `J₋`.

## Main results

* `LGT.SU2Irreps.wigner_mul`, `LGT.SU2Irreps.wigner_one`, `LGT.SU2Irreps.wigner_mem_unitaryGroup`,
  `LGT.SU2Irreps.wigner_spinHalf`.
* `LGT.SU2Irreps.intertwinesCG_of_det_eq_one`,
  `LGT.SU2Irreps.sum_clebschGordan_mul_wigner_mul_wigner` — the intertwining property.
* `LGT.SU2Irreps.rep_neg_one` — `-1` acts as `(-1)^{2J}` on spin `J`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §§3.5, 4.1.
* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 440–493.
* E. Zohar, J. I. Cirac, B. Reznik, arXiv:1503.02312v2, lines 2190–2251.
* E. Zohar, J. I. Cirac, arXiv:1511.08426 (the Clebsch–Gordan coefficients of tensor products).
-/

open MvPolynomial TauCeti.SU2
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The Wigner matrices -/

/-- **The Wigner matrix** `D^j(M)`, `j = k / 2`: the matrix of `p(x) ↦ p(Mᵀ x)` on degree `k`
in the orthonormal bases `e_a = x₀^{k-a} x₁^a / √((k - a)! a!)`, that is
`D^j_{a b}(M) = (‖e_a‖ / ‖e_b‖) rep_k(M)_{a b}` in terms of the Fischer norms of the monomials. -/
def wigner (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b ↦ ((monoNorm k a / monoNorm k b : ℝ) : ℂ) * rep k M a b

theorem wigner_apply (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin (k + 1)) :
    wigner k M a b = ((monoNorm k a / monoNorm k b : ℝ) : ℂ) * rep k M a b :=
  rfl

/-- The Wigner matrix in terms of the orthonormal form of `LGT.SU2Irreps.toOrthonormal`, which
conjugates the other way. -/
theorem wigner_eq_transpose_toOrthonormal (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wigner k M = (toOrthonormal k k (rep k M)ᵀ)ᵀ := by
  ext a b
  rfl

/-- The blocks of the link space transform by `rep_k(M)ᵀ`, whose orthonormal form is
`D^j(M)ᵀ`. -/
theorem toOrthonormal_transpose_rep (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    toOrthonormal k k (rep k M)ᵀ = (wigner k M)ᵀ := by
  rw [wigner_eq_transpose_toOrthonormal, Matrix.transpose_transpose]

/-- **The Wigner matrices form a representation.** -/
theorem wigner_mul (k : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    wigner k (M * N) = wigner k M * wigner k N := by
  rw [wigner_eq_transpose_toOrthonormal, wigner_eq_transpose_toOrthonormal,
    wigner_eq_transpose_toOrthonormal, rep_mul, Matrix.transpose_mul, toOrthonormal_mul,
    Matrix.transpose_mul]

/-- The Wigner matrices of the identity are the identity. -/
theorem wigner_one (k : ℕ) : wigner k 1 = 1 := by
  ext a b
  rw [wigner_apply, rep_one, Matrix.one_apply]
  split_ifs with h
  · subst h
    have := (monoNorm_pos k a).ne'
    simp [this]
  · simp

theorem monoNorm_spinHalf (a : Fin 2) : monoNorm 1 a = 1 := by
  fin_cases a <;> simp [monoNorm]

theorem mono_spinHalf (a : Fin 2) : mono 1 a = X a := by
  fin_cases a <;> simp [mono, expo, X]

theorem rep_spinHalf (M : Matrix (Fin 2) (Fin 2) ℂ) : rep 1 M = M := by
  ext a b
  rw [rep, mat_apply, mono_spinHalf, AlgHom.toLinearMap_apply, subst_X]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, expo, X, coeff_monomial, Finsupp.single_eq_single_iff]

/-- **The Wigner matrices of spin one half are the matrices themselves**, in the labelling
`0 ↔ μ = -½`, `1 ↔ μ = +½` of the module docstring. -/
theorem wigner_spinHalf (M : Matrix (Fin 2) (Fin 2) ℂ) : wigner 1 M = M := by
  ext a b
  simp [wigner_apply, monoNorm_spinHalf, rep_spinHalf]

/-- The representation of spin zero is trivial. -/
theorem wigner_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : wigner 0 M = 1 := by
  ext a b
  fin_cases a; fin_cases b
  simp [wigner_apply, rep_zero, (monoNorm_pos 0 0).ne']

theorem monoNorm_sq (k : ℕ) (a : Fin (k + 1)) :
    ((monoNorm k a : ℝ) : ℂ) ^ 2 = fischerWeight (expo k a) := by
  rw [fischerWeight_expo, Complex.ofReal_pow]

/-- **The Wigner matrices of a unitary matrix are unitary.** -/
theorem conjTranspose_wigner_mul_wigner (k : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ * M = 1) : (wigner k M)ᴴ * wigner k M = 1 := by
  have h := conjTranspose_rep_mul_gram_mul_rep k hM
  ext a b
  have hab := congrFun (congrFun h a) b
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← monoNorm_sq] at hab
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wigner_apply, Matrix.one_apply]
  have ha : ((monoNorm k a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos k a).ne'
  have hb : ((monoNorm k b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos k b).ne'
  calc _ = (∑ j, star (rep k M j a) * ((monoNorm k j : ℝ) : ℂ) ^ 2 * rep k M j b) *
        (((monoNorm k a : ℝ) : ℂ)⁻¹ * ((monoNorm k b : ℝ) : ℂ)⁻¹) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        field_simp
    _ = _ := by
        rw [hab]
        split_ifs with h
        · subst h
          field_simp
        · simp

/-- **The Wigner matrices of a unitary matrix are unitary**, in the form of membership in the
unitary group. -/
theorem wigner_mem_unitaryGroup (k : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    wigner k M ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  exact conjTranspose_wigner_mul_wigner k hM

section WignerIrrep

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- **The Wigner representations of a group mapped into the `2 × 2` matrices**:
`g ↦ D^{k/2}(D g)`, the representation `LGT.SU2Irreps.irrep D k` written in the orthonormal bases
`x^α / √α!` (`LGT.SU2Irreps.wignerIrrep_apply`); for `SU(2)` itself this is
`LGT.SU2Irreps.wignerHom k`. -/
def wignerIrrep (k : ℕ) : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ where
  toFun g := wigner k (D g)
  map_one' := by rw [map_one, wigner_one]
  map_mul' g h := by rw [map_mul, wigner_mul]

/-- The Wigner representation is the representation of the monomial bases rescaled by the
Fischer norms: `D^{k/2}(D g)_{ab} = (‖x^a‖ / ‖x^b‖) rep_k(D g)_{ab}`. -/
theorem wignerIrrep_apply (k : ℕ) (g : G) (a b : Fin (k + 1)) :
    wignerIrrep D k g a b =
      ((monoNorm k a : ℝ) : ℂ) / ((monoNorm k b : ℝ) : ℂ) * irrep D k g a b := by
  rw [← Complex.ofReal_div]
  rfl

/-- **The Wigner representation of a unitary group is unitary.** -/
theorem wignerIrrep_mem_unitaryGroup (hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℕ)
    (g : G) : wignerIrrep D k g ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ :=
  wigner_mem_unitaryGroup k (hU g)

end WignerIrrep

/-- **The Wigner matrices of the transpose are the transposes**: `D^j(Mᵀ) = D^j(M)ᵀ`, from the
Fischer adjointness of the substitutions by `M` and `Mᵀ`. -/
theorem wigner_transpose (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wigner k Mᵀ = (wigner k M)ᵀ := by
  ext a b
  have h := congrFun (congrFun (gram_mul_rep k M) b) a
  simp only [gram, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    ← monoNorm_sq] at h
  rw [Matrix.transpose_apply, wigner_apply, wigner_apply]
  have ha : ((monoNorm k a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos k a).ne'
  have hb : ((monoNorm k b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos k b).ne'
  have h' : rep k Mᵀ a b =
      ((monoNorm k b : ℝ) : ℂ) ^ 2 * rep k M b a / ((monoNorm k a : ℝ) : ℂ) ^ 2 := by
    rw [h]
    field_simp
  rw [h']
  push_cast
  field_simp

/-! ### The representation matrices of the generators of `SL(2, ℂ)` -/

/-- The monomial `x₀^{k-i} x₁^i` as a product of powers of the variables. -/
theorem mono_eq (k : ℕ) (i : Fin (k + 1)) : mono k i = X 0 ^ (k - i) * X 1 ^ (i : ℕ) := by
  simp [mono, expo, X_pow_eq_monomial, monomial_mul_monomial]

theorem coeff_X_pow_mul_X_pow (m n k : ℕ) (a : Fin (k + 1)) :
    (X 0 ^ m * X 1 ^ n : Poly).coeff (expo k a) = if m = k - a ∧ n = a then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
  refine if_congr ?_ rfl rfl
  rw [expo_eq_iff]
  simp

/-- An entry of a representation matrix is a coefficient of the substituted monomial. -/
theorem rep_apply_eq_coeff (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin (k + 1)) :
    rep k M a b = (subst Mᵀ (X 0 ^ (k - b) * X 1 ^ (b : ℕ))).coeff (expo k a) := by
  rw [rep, mat_apply, mono_eq]
  rfl

theorem subst_transpose_X_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    subst Mᵀ (X 0) = M 0 0 • X 0 + M 1 0 • X 1 := by
  simp [subst_X, Fin.sum_univ_two]

theorem subst_transpose_X_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    subst Mᵀ (X 1) = M 0 1 • X 0 + M 1 1 • X 1 := by
  simp [subst_X, Fin.sum_univ_two]

/-- The representation matrices of a diagonal matrix are diagonal. -/
theorem rep_diagonal (k : ℕ) (v : Fin 2 → ℂ) (a b : Fin (k + 1)) :
    rep k (Matrix.diagonal v) a b = if a = b then v 0 ^ (k - a) * v 1 ^ (a : ℕ) else 0 := by
  rw [rep_apply_eq_coeff, map_mul, map_pow, map_pow, subst_transpose_X_zero,
    subst_transpose_X_one]
  simp only [Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.diagonal_apply_ne, one_ne_zero, zero_smul, add_zero, zero_add, smul_pow,
    smul_mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow_mul_X_pow, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right_iff.2 fun h' ↦ absurd (Fin.ext h'.2.symm) h,
      ite_eq_right_iff.2 fun h' ↦ absurd h' h]

/-- **The central element `-1` acts as `(-1)^k` on the representation of degree `k`**, that is as
`(-1)^{2J}` on spin `J = k/2`: `-1` on half-integer and `1` on integer spins. Source:
arXiv:1805.05347, lines 154–169 and 497–499. -/
theorem rep_neg_one (k : ℕ) :
    rep k (-1) = (-1 : ℂ) ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal fun _ ↦ -1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_neg]
  ext a b
  rw [h, rep_diagonal]
  by_cases hab : a = b
  · subst hab
    simp [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)]
  · simp [hab]

/-- The Weyl element `[[0, -1], [1, 0]]` of `SL(2, ℂ)`. -/
def weyl : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The upper unipotent matrix `[[1, t], [0, 1]]`. -/
def upper (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, t; 0, 1]

/-- The Weyl element sends `x₀^{k-b} x₁^b` to `(-1)^b x₀^b x₁^{k-b}`. -/
theorem rep_weyl (k : ℕ) (a b : Fin (k + 1)) :
    rep k weyl a b = if a = Fin.rev b then (-1) ^ (b : ℕ) else 0 := by
  rw [rep_apply_eq_coeff, map_mul, map_pow, map_pow, subst_transpose_X_zero,
    subst_transpose_X_one]
  simp only [weyl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    zero_smul, one_smul, zero_add, add_zero, neg_smul]
  have h : X 1 ^ (k - b) * (-X 0) ^ (b : ℕ) =
      ((-1 : ℂ) ^ (b : ℕ)) • (X 0 ^ (b : ℕ) * X 1 ^ (k - b) : Poly) := by
    rw [smul_eq_C_mul, map_pow, map_neg, map_one]
    ring
  rw [h, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow_mul_X_pow, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.val_rev]
  omega

/-- The upper unipotent matrix sends `x₀^{k-b} x₁^b` to `x₀^{k-b} (x₁ + t x₀)^b`. -/
theorem rep_upper (k : ℕ) (t : ℂ) (a b : Fin (k + 1)) :
    rep k (upper t) a b = if (a : ℕ) ≤ b then t ^ (b - a : ℕ) * (b : ℕ).choose (b - a) else 0 := by
  rw [rep_apply_eq_coeff, map_mul, map_pow, map_pow, subst_transpose_X_zero,
    subst_transpose_X_one]
  simp only [upper, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    zero_smul, one_smul, add_zero]
  have hterm : ∀ m, X 0 ^ (k - b) * ((t • X 0) ^ m * X 1 ^ ((b : ℕ) - m) *
      (((b : ℕ).choose m : ℕ) : Poly)) =
      (t ^ m * (b : ℕ).choose m) • (X 0 ^ (k - b + m) * X 1 ^ ((b : ℕ) - m) : Poly) := by
    intro m
    rw [smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, map_pow, map_natCast, mul_pow, pow_add]
    ring
  rw [add_pow, Finset.mul_sum, coeff_sum]
  simp only [hterm, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow_mul_X_pow, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  have hb := b.isLt
  have ha := a.isLt
  rw [Finset.sum_congr rfl fun m hm ↦ (show (if k - b + m = k - a ∧ (b : ℕ) - m = a then
      t ^ m * ((b : ℕ).choose m : ℂ) else 0) = if m = b - a then
      (if (a : ℕ) ≤ b then t ^ m * ((b : ℕ).choose m : ℂ) else 0) else 0 by
    have := Finset.mem_range.1 hm
    split_ifs <;> first | rfl | omega), Finset.sum_ite_eq']
  simp only [Finset.mem_range, show (b : ℕ) - a < b + 1 by omega, ↓reduceIte]

/-- The monomials `x₀^{k-b} x₁^b` and `x₀^b x₁^{k-b}` have the same Fischer norm. -/
theorem monoNorm_rev (k : ℕ) (b : Fin (k + 1)) : monoNorm k (Fin.rev b) = monoNorm k b := by
  simp only [monoNorm, Fin.val_rev]
  rw [show k - (k + 1 - (b + 1)) = b by omega, show k + 1 - (b + 1) = k - b by omega, mul_comm]

/-- `D^j(diag(v₀, v₁))` is diagonal with entries `v₀^{k-a} v₁^a`. -/
theorem wigner_diagonal (k : ℕ) (v : Fin 2 → ℂ) (a b : Fin (k + 1)) :
    wigner k (Matrix.diagonal v) a b = if a = b then v 0 ^ (k - a) * v 1 ^ (a : ℕ) else 0 := by
  rw [wigner_apply, rep_diagonal]
  split_ifs with h
  · subst h
    simp [(monoNorm_pos k a).ne']
  · simp

/-- `D^j(w)` sends `e_b` to `(-1)^b e_{k-b}`. -/
theorem wigner_weyl (k : ℕ) (a b : Fin (k + 1)) :
    wigner k weyl a b = if a = Fin.rev b then (-1) ^ (b : ℕ) else 0 := by
  rw [wigner_apply, rep_weyl]
  split_ifs with h
  · subst h
    simp [monoNorm_rev, (monoNorm_pos k b).ne']
  · simp

/-- The entries of `D^j([[1, t], [0, 1]])`. -/
theorem wigner_upper (k : ℕ) (t : ℂ) (a b : Fin (k + 1)) :
    wigner k (upper t) a b = if (a : ℕ) ≤ b then
      ((monoNorm k a / monoNorm k b : ℝ) : ℂ) * (t ^ (b - a : ℕ) * (b : ℕ).choose (b - a))
      else 0 := by
  rw [wigner_apply, rep_upper, mul_ite, mul_zero]

/-! ### The Clebsch–Gordan coefficients as intertwiners -/

/-- The Clebsch–Gordan coefficients `⟨j₁ m₁ j₂ m₂ | j m⟩` at a fixed coupled index `b = j + m`,
as a matrix indexed by `a₁ = j₁ + m₁` and `a₂ = j₂ + m₂`, in doubled spins `J₁ = 2j₁`,
`J₂ = 2j₂`, `K = 2j`. -/
def cgMatrix (J₁ J₂ K b : ℕ) : Matrix (Fin (J₁ + 1)) (Fin (J₂ + 1)) ℂ :=
  Matrix.of fun a₁ a₂ ↦ (clebschGordan J₁ J₂ K a₁ a₂ b : ℂ)

theorem cgMatrix_apply (J₁ J₂ K b : ℕ) (a₁ : Fin (J₁ + 1)) (a₂ : Fin (J₂ + 1)) :
    cgMatrix J₁ J₂ K b a₁ a₂ = (clebschGordan J₁ J₂ K a₁ a₂ b : ℂ) :=
  rfl

/-- The Clebsch–Gordan matrix intertwines `D^{j₁}(M) ⊗ D^{j₂}(M)` with `D^j(M)`:
`Σ_{a₁ a₂} ⟨a₁ a₂ | b⟩ D^{j₁}_{a₁ a₁'} D^{j₂}_{a₂ a₂'} = Σ_{b'} D^j_{b b'} ⟨a₁' a₂' | b'⟩`, written
`D^{j₁}(M)ᵀ C_b D^{j₂}(M) = Σ_{b'} D^j_{b b'}(M) C_{b'}`. -/
def IntertwinesCG (J₁ J₂ K : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ b : Fin (K + 1), (wigner J₁ M)ᵀ * cgMatrix J₁ J₂ K b * wigner J₂ M =
    ∑ b' : Fin (K + 1), wigner K M b b' • cgMatrix J₁ J₂ K b'

/-- The intertwining property is closed under products. -/
theorem IntertwinesCG.mul {J₁ J₂ K : ℕ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IntertwinesCG J₁ J₂ K M) (hN : IntertwinesCG J₁ J₂ K N) :
    IntertwinesCG J₁ J₂ K (M * N) := fun b ↦ by
  rw [wigner_mul, wigner_mul, Matrix.transpose_mul]
  calc (wigner J₁ N)ᵀ * (wigner J₁ M)ᵀ * cgMatrix J₁ J₂ K b * (wigner J₂ M * wigner J₂ N)
      = (wigner J₁ N)ᵀ * ((wigner J₁ M)ᵀ * cgMatrix J₁ J₂ K b * wigner J₂ M) *
          wigner J₂ N := by simp only [Matrix.mul_assoc]
    _ = ∑ b', wigner K M b b' • ∑ b'', wigner K N b' b'' • cgMatrix J₁ J₂ K b'' := by
        simp only [hM b, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        exact Finset.sum_congr rfl fun b' _ ↦ by rw [hN b']
    _ = _ := by
        simp only [Finset.smul_sum, smul_smul, wigner_mul, Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_comm

/-- The support of the Clebsch–Gordan coefficients, with the triangle and parity conditions
unfolded. -/
theorem clebschGordan_support {d₁ d₂ d i₁ i₂ i : ℕ} (h : clebschGordan d₁ d₂ d i₁ i₂ i ≠ 0) :
    d ≤ d₁ + d₂ ∧ (d₁ + d₂ + d) % 2 = 0 ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i ≤ d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d := by
  by_contra h'
  refine h (clebschGordan_eq_zero_of_notMem_support fun hs ↦ h' ?_)
  obtain ⟨ht, h₁, h₂, hi, hm⟩ := hs
  obtain ⟨hle, -, -, hev⟩ := isTriad_iff.1 ht
  exact ⟨hle, Nat.even_iff.1 hev, h₁, h₂, hi, hm⟩

/-- **Equivariance under the diagonal matrices of determinant one**, from the selection rule
`m = m₁ + m₂`. -/
theorem intertwinesCG_diagonal (J₁ J₂ K : ℕ) {v : Fin 2 → ℂ} (hv : v 0 * v 1 = 1) :
    IntertwinesCG J₁ J₂ K (Matrix.diagonal v) := fun b ↦ by
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wigner_diagonal, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, cgMatrix_apply]
  by_cases h : clebschGordan J₁ J₂ K a₁ a₂ b = 0
  · simp [h]
  obtain ⟨hle, hev, h₁, h₂, hb, hm⟩ := clebschGordan_support h
  obtain ⟨L, e₀, e₁⟩ : ∃ L, (J₁ - a₁) + (J₂ - a₂) = (K - b) + L ∧ (a₁ : ℕ) + a₂ = b + L :=
    ⟨(J₁ + J₂ - K) / 2, by omega, by omega⟩
  calc v 0 ^ (J₁ - a₁) * v 1 ^ (a₁ : ℕ) * (clebschGordan J₁ J₂ K a₁ a₂ b : ℂ) *
        (v 0 ^ (J₂ - a₂) * v 1 ^ (a₂ : ℕ))
      = v 0 ^ ((J₁ - a₁) + (J₂ - a₂)) * v 1 ^ ((a₁ : ℕ) + a₂) *
          (clebschGordan J₁ J₂ K a₁ a₂ b : ℂ) := by ring
    _ = v 0 ^ (K - b) * v 1 ^ (b : ℕ) * (v 0 * v 1) ^ L *
          (clebschGordan J₁ J₂ K a₁ a₂ b : ℂ) := by rw [e₀, e₁]; ring
    _ = _ := by rw [hv, one_pow, mul_one]

/-- **Equivariance under the Weyl element**, from the symmetry `m ↦ -m` of the coefficients. -/
theorem intertwinesCG_weyl (J₁ J₂ K : ℕ) : IntertwinesCG J₁ J₂ K weyl := fun b ↦ by
  have hrev : ∀ x y : Fin (K + 1), x = Fin.rev y ↔ y = Fin.rev x := fun x y ↦
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wigner_weyl, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, cgMatrix_apply, hrev b]
  simp only [Fin.val_rev, show J₁ + 1 - (a₁ + 1) = J₁ - a₁ by omega,
    show J₂ + 1 - (a₂ + 1) = J₂ - a₂ by omega, show K + 1 - (b + 1) = K - b by omega]
  rw [clebschGordan_reflect (Nat.lt_succ_iff.1 a₁.isLt) (Nat.lt_succ_iff.1 a₂.isLt)
    (Nat.sub_le K b), show K - (K - b) = (b : ℕ) by omega]
  by_cases h : clebschGordan J₁ J₂ K (J₁ - a₁) (J₂ - a₂) b = 0
  · simp [h]
  obtain ⟨hle, hev, h₁, h₂, hb, hm⟩ := clebschGordan_support h
  obtain ⟨L, hL, e⟩ : ∃ L, L = (J₁ + J₂ - K) / 2 ∧ (a₁ : ℕ) + a₂ = K - b + L :=
    ⟨_, rfl, by omega⟩
  rw [← hL]
  push_cast
  calc (-1 : ℂ) ^ (a₁ : ℕ) * (clebschGordan J₁ J₂ K (J₁ - a₁) (J₂ - a₂) b : ℂ) *
        (-1) ^ (a₂ : ℕ)
      = (-1) ^ ((a₁ : ℕ) + a₂) * (clebschGordan J₁ J₂ K (J₁ - a₁) (J₂ - a₂) b : ℂ) := by
        ring
    _ = _ := by rw [e]; ring

/-! ### The lowering operator -/

/-- The lowering operator `J₋` of spin `k / 2` in the orthonormal basis:
`J₋ e_{a+1} = √((a + 1)(k - a)) e_a`, that is `√((j + μ)(j - μ + 1))` for `a + 1 = j + μ`. -/
def lowering (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b ↦ if (b : ℕ) = a + 1 then ((√(((a + 1) * (k - a) : ℕ) : ℝ) : ℝ) : ℂ) else 0

theorem lowering_apply (k : ℕ) (a b : Fin (k + 1)) :
    lowering k a b =
      if (b : ℕ) = a + 1 then ((√(((a + 1) * (k - a) : ℕ) : ℝ) : ℝ) : ℂ) else 0 :=
  rfl

/-- `√((a + 1)(k - a)) ‖x^{a+1}‖ = (a + 1) ‖x^a‖` for the Fischer norms of the monomials. -/
theorem sqrt_mul_monoNorm_succ {k : ℕ} (a : Fin (k + 1)) (h : (a : ℕ) + 1 ≤ k) :
    √((((a : ℕ) + 1) * (k - a) : ℕ) : ℝ) * monoNorm k ⟨a + 1, by omega⟩ =
      ((a : ℕ) + 1) * monoNorm k a := by
  simp only [monoNorm]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
    show (a : ℝ) + 1 = √(((a + 1) ^ 2 : ℕ) : ℝ) by
      rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]; push_cast; ring,
    ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
  congr 2
  obtain ⟨m, hm⟩ : ∃ m, k - a = m + 1 := ⟨k - a - 1, by omega⟩
  rw [hm, show k - (a + 1) = m by omega, Nat.factorial_succ, Nat.factorial_succ]
  ring

/-- The powers of the lowering operator: `(J₋ⁿ)_{a b} = (b! / a!) ‖x^a‖ / ‖x^b‖` for
`b = a + n`. -/
theorem lowering_pow_apply (k n : ℕ) (a b : Fin (k + 1)) :
    (lowering k ^ n) a b = if (b : ℕ) = a + n then
      ((((b : ℕ).factorial / (a : ℕ).factorial : ℝ) * (monoNorm k a / monoNorm k b) : ℝ) : ℂ)
      else 0 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : a = b
    · subst h
      simp [(monoNorm_pos k a).ne', (Nat.factorial_pos _).ne']
    · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h,
        ite_eq_right_iff.2 fun h' ↦ absurd (Fin.ext h'.symm) h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases ha : (a : ℕ) + 1 ≤ k
    · rw [Finset.sum_eq_single ⟨a + 1, by omega⟩ (fun c _ hc ↦ by
          rw [lowering_apply, ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext h) hc, zero_mul])
          (by simp), lowering_apply, ite_eq_left rfl, ih]
      simp only
      by_cases hb : (b : ℕ) = a + 1 + n
      · rw [ite_eq_left hb, ite_eq_left (by omega), ← Complex.ofReal_mul]
        congr 1
        have hs := sqrt_mul_monoNorm_succ a ha
        have hsb := (monoNorm_pos k b).ne'
        have hsa := (monoNorm_pos k a).ne'
        generalize √((((a : ℕ) + 1) * (k - a) : ℕ) : ℝ) = r at hs ⊢
        generalize monoNorm k ⟨a + 1, by omega⟩ = s₁ at hs ⊢
        generalize monoNorm k a = s₀ at hs hsa ⊢
        rw [Nat.factorial_succ (a : ℕ)]
        push_cast
        field_simp
        linear_combination hs
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hb, mul_zero,
          ite_eq_right_iff.2 fun h ↦ absurd (by omega) hb]
    · rw [Finset.sum_eq_zero fun c _ ↦ by
          rw [lowering_apply, ite_eq_right_iff.2 fun h ↦ absurd (h ▸ c.isLt) (by omega),
            zero_mul],
        ite_eq_right_iff.2 fun h ↦ absurd (h ▸ b.isLt) (by omega)]

/-- The lowering operator is nilpotent. -/
theorem lowering_pow_succ (k : ℕ) : lowering k ^ (k + 1) = 0 := by
  ext a b
  rw [lowering_pow_apply, ite_eq_right_iff.2 fun h ↦ absurd (h ▸ b.isLt) (by omega)]
  rfl

/-- A sum over `n < N` of terms supported on `b = a + n`. -/
theorem sum_range_ite_eq_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b N : ℕ}
    (h : b < a + N) :
    ∑ n ∈ Finset.range N, (if b = a + n then f n else 0) = if a ≤ b then f (b - a) else 0 := by
  rw [Finset.sum_congr rfl fun n _ ↦ (show (if b = a + n then f n else 0) =
      if n = b - a then (if a ≤ b then f n else 0) else 0 by
    split_ifs <;> first | rfl | omega), Finset.sum_ite_eq']
  split_ifs with h₁ h₂ <;> first | rfl | (exfalso; simp at h₁; omega)

/-- **The Wigner matrices of the upper unipotent matrices are the exponentials of the lowering
operator**: `D^j([[1, t], [0, 1]]) = exp(t J₋)`, the exponential being the finite sum. -/
theorem wigner_upper_eq_sum (k : ℕ) (t : ℂ) :
    wigner k (upper t) =
      ∑ n ∈ Finset.range (k + 1), (t ^ n / (n.factorial : ℂ)) • lowering k ^ n := by
  ext a b
  rw [wigner_upper, Matrix.sum_apply]
  simp only [Matrix.smul_apply, lowering_pow_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [sum_range_ite_eq_add _ (by omega)]
  split_ifs with hab
  · rw [Nat.cast_choose ℂ (Nat.sub_le (b : ℕ) a), show (b : ℕ) - (b - a) = a by omega]
    have := (monoNorm_pos k b).ne'
    push_cast
    field_simp
  · rfl

theorem sum_lowering_zero_mul (J : ℕ) (g : ℕ → ℂ) :
    ∑ c : Fin (J + 1), lowering J c ⟨0, by omega⟩ * g c = 0 :=
  Finset.sum_eq_zero fun c _ ↦ by simp [lowering_apply]

theorem sum_lowering_succ_mul (J i : ℕ) (hi : i + 1 < J + 1) (g : ℕ → ℂ) :
    ∑ c : Fin (J + 1), lowering J c ⟨i + 1, hi⟩ * g c =
      ((√(((i + 1) * (J - i) : ℕ) : ℝ) : ℝ) : ℂ) * g i := by
  rw [Finset.sum_eq_single ⟨i, by omega⟩ (fun c _ hc ↦ by
      rw [lowering_apply, ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext (by
        simp only at h ⊢; omega)) hc, zero_mul]) (by simp), lowering_apply,
    ite_eq_left rfl]

/-- The row sums of the lowering operator: `Σ_{b'} (J₋)_{b b'} F_{b'} = √((b + 1)(K - b)) F_{b+1}`;
at `b = K` both sides vanish. -/
theorem sum_lowering_smul {V : Type*} [AddCommMonoid V] [Module ℂ V] (K : ℕ) (b : Fin (K + 1))
    (F : ℕ → V) :
    ∑ b' : Fin (K + 1), lowering K b b' • F b' =
      ((√((((b : ℕ) + 1) * (K - b) : ℕ) : ℝ) : ℝ) : ℂ) • F (b + 1) := by
  by_cases hb : (b : ℕ) + 1 ≤ K
  · rw [Finset.sum_eq_single ⟨b + 1, by omega⟩ (fun c _ hc ↦ by
        rw [lowering_apply, ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext h) hc, zero_smul])
        (by simp), lowering_apply, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun c _ ↦ by
        rw [lowering_apply, ite_eq_right_iff.2 fun h ↦ absurd (h ▸ c.isLt) (by omega),
          zero_smul], show K - b = 0 by omega]
    simp

/-- **The raising recursion of the Clebsch–Gordan coefficients as an intertwining relation**
[Edmonds, (3.5.10)]: `J₋^{(1)ᵀ} C_b + C_b J₋^{(2)} = √((b + 1)(K - b)) C_{b+1}`, which says that
the lowering operator of `V_{j₁} ⊗ V_{j₂}` acts on the coupled vectors as on `V_j`. -/
theorem transpose_lowering_mul_cgMatrix_add (J₁ J₂ K b : ℕ) :
    (lowering J₁)ᵀ * cgMatrix J₁ J₂ K b + cgMatrix J₁ J₂ K b * lowering J₂ =
      ((√(((b + 1) * (K - b) : ℕ) : ℝ) : ℝ) : ℂ) • cgMatrix J₁ J₂ K (b + 1) := by
  ext ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    cgMatrix_apply, smul_eq_mul]
  simp only [mul_comm (clebschGordan J₁ J₂ K a₁ _ b : ℂ)]
  rcases a₁ with _ | i₁ <;> rcases a₂ with _ | i₂
  · rw [sum_lowering_zero_mul J₁ fun c ↦ (clebschGordan J₁ J₂ K c 0 b : ℂ),
      sum_lowering_zero_mul J₂ fun c ↦ (clebschGordan J₁ J₂ K 0 c b : ℂ), add_zero]
    have : clebschGordan J₁ J₂ K 0 0 (b + 1) = 0 := by
      by_contra h
      obtain ⟨hle, -, -, -, -, hm⟩ := clebschGordan_support h
      omega
    simp [this]
  · rw [sum_lowering_zero_mul J₁ fun c ↦ (clebschGordan J₁ J₂ K c (i₂ + 1) b : ℂ),
      sum_lowering_succ_mul J₂ i₂ ha₂ fun c ↦ (clebschGordan J₁ J₂ K 0 c b : ℂ), zero_add]
    have := clebschGordan_raising_zero_left J₁ J₂ K i₂ b
    exact_mod_cast this.symm
  · rw [sum_lowering_succ_mul J₁ i₁ ha₁ fun c ↦ (clebschGordan J₁ J₂ K c 0 b : ℂ),
      sum_lowering_zero_mul J₂ fun c ↦ (clebschGordan J₁ J₂ K (i₁ + 1) c b : ℂ), add_zero]
    have := clebschGordan_raising_zero_right J₁ J₂ K i₁ b
    exact_mod_cast this.symm
  · rw [sum_lowering_succ_mul J₁ i₁ ha₁ fun c ↦ (clebschGordan J₁ J₂ K c (i₂ + 1) b : ℂ),
      sum_lowering_succ_mul J₂ i₂ ha₂ fun c ↦ (clebschGordan J₁ J₂ K (i₁ + 1) c b : ℂ)]
    have := clebschGordan_raising J₁ J₂ K i₁ i₂ b
    exact_mod_cast this.symm

/-! ### Exponentiation -/

/-- The exponential of `t f` for a nilpotent endomorphism `f`, as the finite sum
`Σ_{n < N} tⁿ / n! fⁿ` for any `N` with `f^N = 0`. -/
theorem exp_smul_apply_eq_sum {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℚ E]
    [SMulCommClass ℂ ℚ E] [IsScalarTower ℚ ℂ E] (f : Module.End ℂ E) {N : ℕ} (hf : f ^ N = 0)
    (t : ℂ) (x : E) :
    IsNilpotent.exp (t • f) x =
      ∑ n ∈ Finset.range N, (t ^ n / (n.factorial : ℂ)) • (f ^ n) x := by
  rw [IsNilpotent.exp_eq_sum (k := N) (by rw [smul_pow, hf, smul_zero]), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.smul_apply, smul_pow, LinearMap.smul_apply, ← Rat.cast_smul_eq_qsmul ℂ,
    smul_smul]
  congr 1
  push_cast
  ring

theorem mulLeftLinearMap_pow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ)
    (Γ : Matrix (Fin m) (Fin n) ℂ) : (mulLeftLinearMap (Fin n) ℂ A ^ k) Γ = A ^ k * Γ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mulLeftLinearMap_apply, pow_succ',
      Matrix.mul_assoc]

theorem mulRightLinearMap_pow_apply {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (Γ : Matrix (Fin m) (Fin n) ℂ) : (mulRightLinearMap (Fin m) ℂ B ^ k) Γ = Γ * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mulRightLinearMap_apply, pow_succ,
      Matrix.mul_assoc]

theorem toLin'_pow_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (v : Fin n → ℂ) :
    (Matrix.toLin' A ^ k) v = (A ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, pow_succ']

/-- The coupling map `v ↦ Σ_b v_b C_b`, which sends the basis vector `e_b` of `V_j` to the
coupled vector of index `b` in `V_{j₁} ⊗ V_{j₂}`, written as a matrix. -/
def cgCoupling (J₁ J₂ K : ℕ) : (Fin (K + 1) → ℂ) →ₗ[ℂ] Matrix (Fin (J₁ + 1)) (Fin (J₂ + 1)) ℂ :=
  ∑ b : Fin (K + 1), (LinearMap.proj b).smulRight (cgMatrix J₁ J₂ K b)

theorem cgCoupling_apply (J₁ J₂ K : ℕ) (v : Fin (K + 1) → ℂ) :
    cgCoupling J₁ J₂ K v = ∑ b, v b • cgMatrix J₁ J₂ K b := by
  simp [cgCoupling]

/-- The lowering operator of `V_{j₁} ⊗ V_{j₂}`, on matrices: `Γ ↦ J₋ᵀ Γ + Γ J₋`. -/
def pairLowering (J₁ J₂ : ℕ) : Module.End ℂ (Matrix (Fin (J₁ + 1)) (Fin (J₂ + 1)) ℂ) :=
  mulLeftLinearMap (Fin (J₂ + 1)) ℂ (lowering J₁)ᵀ +
    mulRightLinearMap (Fin (J₁ + 1)) ℂ (lowering J₂)

/-- The coupling map intertwines the lowering operators. -/
theorem pairLowering_comp_cgCoupling (J₁ J₂ K : ℕ) :
    pairLowering J₁ J₂ ∘ₗ cgCoupling J₁ J₂ K =
      cgCoupling J₁ J₂ K ∘ₗ Matrix.toLin' (lowering K)ᵀ := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, cgCoupling_apply, pairLowering, LinearMap.add_apply,
    mulLeftLinearMap_apply, mulRightLinearMap_apply, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_add_distrib, ← smul_add,
    transpose_lowering_mul_cgMatrix_add, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [smul_comm (lowering K _ _) (v b), ← Finset.smul_sum]
  rw [sum_lowering_smul K b (fun n ↦ cgMatrix J₁ J₂ K n)]

/-- **Equivariance under the upper unipotent matrices**, from the raising recursion: both
`D^{j₁}(u)ᵀ C_b D^{j₂}(u)` and `Σ_{b'} D^j_{b b'}(u) C_{b'}` are exponentials of the lowering
operators, which the coupling map intertwines. -/
theorem intertwinesCG_upper (J₁ J₂ K : ℕ) (t : ℂ) : IntertwinesCG J₁ J₂ K (upper t) := fun b ↦ by
  set ℓ := mulLeftLinearMap (Fin (J₂ + 1)) ℂ (lowering J₁)ᵀ
  set r := mulRightLinearMap (Fin (J₁ + 1)) ℂ (lowering J₂)
  set f := Matrix.toLin' (lowering K)ᵀ
  have hℓ : ℓ ^ (J₁ + 1) = 0 := LinearMap.ext fun Γ ↦ by
    rw [mulLeftLinearMap_pow_apply, ← Matrix.transpose_pow, lowering_pow_succ,
      Matrix.transpose_zero, Matrix.zero_mul]
    rfl
  have hr : r ^ (J₂ + 1) = 0 := LinearMap.ext fun Γ ↦ by
    rw [mulRightLinearMap_pow_apply, lowering_pow_succ, Matrix.mul_zero]
    rfl
  have hf : f ^ (K + 1) = 0 := LinearMap.ext fun v ↦ by
    rw [toLin'_pow_apply, ← Matrix.transpose_pow, lowering_pow_succ, Matrix.transpose_zero,
      Matrix.zero_mulVec]
    rfl
  have hℓ' : IsNilpotent (t • ℓ) := ⟨J₁ + 1, by rw [smul_pow, hℓ, smul_zero]⟩
  have hr' : IsNilpotent (t • r) := ⟨J₂ + 1, by rw [smul_pow, hr, smul_zero]⟩
  have hf' : IsNilpotent (t • f) := ⟨K + 1, by rw [smul_pow, hf, smul_zero]⟩
  have hlr : Commute ℓ r := LinearMap.ext fun Γ ↦ (Matrix.mul_assoc _ Γ _).symm
  have hcomm : Commute (t • ℓ) (t • r) := (hlr.smul_left t).smul_right t
  have hsemi : (t • ℓ + t • r) ∘ₗ cgCoupling J₁ J₂ K = cgCoupling J₁ J₂ K ∘ₗ (t • f) :=
    LinearMap.ext fun v ↦ by
      have := LinearMap.congr_fun (pairLowering_comp_cgCoupling J₁ J₂ K) v
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
        pairLowering] at this ⊢
      rw [← smul_add, this]
  have key := Module.End.commute_exp_left_of_commute hf' (hcomm.isNilpotent_add hℓ' hr') hsemi
  have h := LinearMap.congr_fun key (Pi.single b 1)
  rw [IsNilpotent.exp_add_of_commute hcomm hℓ' hr', LinearMap.comp_apply,
    LinearMap.comp_apply, mul_apply_eq_comp, exp_smul_apply_eq_sum ℓ hℓ,
    exp_smul_apply_eq_sum r hr, exp_smul_apply_eq_sum f hf] at h
  simp only [ℓ, r, f, mulLeftLinearMap_pow_apply, mulRightLinearMap_pow_apply, toLin'_pow_apply,
    cgCoupling_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [wigner_upper_eq_sum, wigner_upper_eq_sum]
  convert h using 1
  · simp only [Matrix.transpose_sum, Matrix.transpose_smul, ← Matrix.transpose_pow,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  · refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp only [wigner_upper_eq_sum, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
      Pi.smul_apply, Matrix.mulVec_single_one, ← Matrix.transpose_pow, Matrix.col_apply,
      Matrix.transpose_apply, smul_eq_mul]

/-! ### The intertwining property on `SL(2, ℂ)` -/

theorem diagonal_fin_two (α β : ℂ) : Matrix.diagonal ![α, β] = !![α, 0; 0, β] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Bruhat decomposition of a matrix of determinant one with `M₁₀ ≠ 0`:
`M = u(M₀₀ / M₁₀) w diag(M₁₀, M₁₀⁻¹) u(M₁₁ / M₁₀)`. -/
theorem eq_upper_mul_weyl_mul_diagonal_mul_upper {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    (h : M 1 0 ≠ 0) :
    M = upper (M 0 0 / M 1 0) * weyl * Matrix.diagonal ![M 1 0, (M 1 0)⁻¹] *
      upper (M 1 1 / M 1 0) := by
  rw [Matrix.det_fin_two] at hM
  rw [diagonal_fin_two, upper, upper, weyl, Matrix.mul_fin_two, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  linear_combination -hM

/-- An upper triangular matrix of determinant one is `diag(M₀₀, M₀₀⁻¹) u(M₀₁ / M₀₀)`. -/
theorem eq_diagonal_mul_upper {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1) (h : M 1 0 = 0) :
    M = Matrix.diagonal ![M 0 0, (M 0 0)⁻¹] * upper (M 0 1 / M 0 0) := by
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hM
  have h₀ : M 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hM
  rw [diagonal_fin_two, upper, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h] <;> field_simp
  linear_combination hM

/-- Equivariance under `diag(α, α⁻¹)`. -/
theorem intertwinesCG_diagonal_inv (J₁ J₂ K : ℕ) {α : ℂ} (h : α ≠ 0) :
    IntertwinesCG J₁ J₂ K (Matrix.diagonal ![α, α⁻¹]) :=
  intertwinesCG_diagonal J₁ J₂ K (by simp [h])

/-- **The Clebsch–Gordan coefficients intertwine the Wigner matrices** of every matrix of
determinant one: `D^{j₁}(M)ᵀ C_b D^{j₂}(M) = Σ_{b'} D^j_{b b'}(M) C_{b'}`. -/
theorem intertwinesCG_of_det_eq_one (J₁ J₂ K : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) : IntertwinesCG J₁ J₂ K M := by
  by_cases h : M 1 0 = 0
  · rw [eq_diagonal_mul_upper hM h]
    have h₀ : M 0 0 ≠ 0 := by
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hM
      exact left_ne_zero_of_mul_eq_one hM
    exact (intertwinesCG_diagonal_inv J₁ J₂ K h₀).mul (intertwinesCG_upper J₁ J₂ K _)
  · rw [eq_upper_mul_weyl_mul_diagonal_mul_upper hM h]
    exact (((intertwinesCG_upper J₁ J₂ K _).mul (intertwinesCG_weyl J₁ J₂ K)).mul
      (intertwinesCG_diagonal_inv J₁ J₂ K h)).mul (intertwinesCG_upper J₁ J₂ K _)

/-- **The Clebsch–Gordan coefficients are intertwiners for the Wigner matrices**: for every
`2 × 2` matrix `g` of determinant one, in particular every `g ∈ SU(2)`,
`Σ_{m₁ m₂} ⟨j₁ m₁ j₂ m₂ | j m⟩ D^{j₁}_{m₁ m₁'}(g) D^{j₂}_{m₂ m₂'}(g) =
Σ_{m'} D^j_{m m'}(g) ⟨j₁ m₁' j₂ m₂' | j m'⟩`, in the doubled-spin indices `a = j + m` of
`TauCeti.SU2.clebschGordan`. -/
theorem sum_clebschGordan_mul_wigner_mul_wigner (J₁ J₂ K : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) (b : Fin (K + 1)) (a₁' : Fin (J₁ + 1)) (a₂' : Fin (J₂ + 1)) :
    ∑ a₁ : Fin (J₁ + 1), ∑ a₂ : Fin (J₂ + 1),
        (clebschGordan J₁ J₂ K a₁ a₂ b : ℂ) * wigner J₁ M a₁ a₁' * wigner J₂ M a₂ a₂' =
      ∑ b' : Fin (K + 1), wigner K M b b' * clebschGordan J₁ J₂ K a₁' a₂' b' := by
  have h := congrFun (congrFun (intertwinesCG_of_det_eq_one J₁ J₂ K hM b) a₁') a₂'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cgMatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul] at h
  rw [← h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Coupling with spin one half**: for every `2 × 2` matrix `g` of determinant one,
`Σ_{m₁ m} ⟨j m₁ ½ m | k n⟩ D^j_{m₁ m₁'}(g) g_{m m'} = Σ_{n'} D^k_{n n'}(g) ⟨j m₁' ½ m' | k n'⟩`;
the Wigner matrix of spin one half is `g` itself (`LGT.SU2Irreps.wigner_spinHalf`). -/
theorem sum_clebschGordan_one_mul_wigner_mul (J K : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) (b : Fin (K + 1)) (a' : Fin (J + 1)) (m' : Fin 2) :
    ∑ a : Fin (J + 1), ∑ m : Fin 2,
        (clebschGordan J 1 K a m b : ℂ) * wigner J M a a' * M m m' =
      ∑ b' : Fin (K + 1), wigner K M b b' * clebschGordan J 1 K a' m' b' := by
  simpa only [wigner_spinHalf] using sum_clebschGordan_mul_wigner_mul_wigner J 1 K hM b a' m'

end SU2Irreps

end LGT
