/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionBilinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Pairing states of fermions and the groups that fix them

For fermions with modes `n` and a matrix `T`, the quadratic exponent `Σ_{ij} T_{ij} c†_i c†_j`
is nilpotent, so its exponential is a finite sum, and
`exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩` is the general Gaussian state with nonzero vacuum amplitude,
the vertex state of the fermionic projected entangled pair states of Zohar, Burrello, Wahl and
Cirac. This file computes how it transforms and which transformations fix it.

* A change of modes `c†_i ↦ Σ_k M_{ki} c†_k` acts by `T ↦ M T Mᵀ`
  (`LGT.FermionFock.secondQ_gaussianState`).
* The state determines the antisymmetric part `A = T - Tᵀ` and nothing else, and two such states
  are proportional only if they are equal (`LGT.FermionFock.gaussianState_eq_smul_iff`). Hence for
  a group acting on the modes by a representation `D`, the state is multiplied by a function `χ`
  of the group if and only if `χ = 1` and `D(g) A D(g)ᵀ = A` for all `g`
  (`LGT.FermionFock.charge_gaussianState_eq_smul_iff`).
* The state is an eigenvector of the charge `Σ_i w_i n_i` if and only if the eigenvalue is zero and
  `T` couples modes of opposite weights only
  (`LGT.FermionFock.chargeOp_gaussianState_eq_smul_iff`, and for the group `U(1)`
  `LGT.FermionFock.secondQ_phase_gaussianState_iff`). When the modes are the negative modes `a_i`
  and the positive modes `b_j`, these states are the pairing states
  `exp(Σ_{ij} T_{ij} a_i† b_j†) |Ω⟩` (`LGT.FermionFock.gaussian_and_charge_iff`).

The matrix `T` of the sources is not assumed antisymmetric, while the operator depends only on
`T - Tᵀ`; the conditions of the sources on `T` hold for `T - Tᵀ`, and for `T` itself when `T` is
antisymmetric (`LGT.FermionFock.charge_gaussianState_eq_iff`) or pairs two disjoint families of
modes (`LGT.FermionFock.secondQ_fromBlocks_pairingState_eq_smul_iff`).

The lemmas on exponentials of nilpotent elements mention no fermions and belong in QICLean or
Mathlib.

Sources: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 129–137 (the
fiducial state `fst`) and 301–337 (Statement `th:gauss`); Zohar, Wahl, Burrello and Cirac,
arXiv:1607.08115, `SU2PEPS.tex`, lines 412–490.

## Main definitions

* `LGT.FermionFock.pairingOf` — `Σ_{ij} T_{ij} a_i† b_j†` for two families of modes;
  `LGT.FermionFock.quadratic` and `LGT.FermionFock.pairing` are the cases of all modes, and of the
  two halves of `m ⊕ n`.
* `LGT.FermionFock.gaussianOp`, `LGT.FermionFock.gaussianState`,
  `LGT.FermionFock.pairingState` — the exponentials and the states they create.
* `LGT.FermionFock.chargeOp` — the charge `Σ_i w_i n_i`.

## Main results

* `LGT.FermionFock.secondQ_mul_gaussianOp`, `LGT.FermionFock.secondQ_gaussianState` — covariance.
* `LGT.FermionFock.gaussianState_eq_smul_iff`, `LGT.FermionFock.pairingState_eq_smul_iff`.
* `LGT.FermionFock.charge_gaussianState_eq_smul_iff`,
  `LGT.FermionFock.commute_secondQ_gaussianOp_iff` — invariance under a group, for the state and
  for the operator.
* `LGT.FermionFock.oneBody_gaussianState_eq_smul_iff`,
  `LGT.FermionFock.chargeOp_gaussianState_eq_smul_iff`,
  `LGT.FermionFock.gaussian_and_charge_iff`.
* `LGT.FermionFock.parity_gaussianState` — even parity.
-/

open Matrix CliffordAlgebra

noncomputable section

namespace LGT

/-! ### Exponentials of nilpotent elements -/

section Nilpotent

variable {A : Type*} [Ring A] [Module ℚ A]

/-- If `X a = b X` for nilpotent `a` and `b`, then `X e^a = e^b X`. -/
theorem mul_exp_eq_exp_mul_of_isNilpotent {X a b : A} [SMulCommClass ℚ A A] [IsScalarTower ℚ A A]
    (ha : IsNilpotent a) (hb : IsNilpotent b)
    (h : X * a = b * X) : X * IsNilpotent.exp a = IsNilpotent.exp b * X := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  have hp : ∀ i : ℕ, X * a ^ i = b ^ i * X := fun i ↦ (SemiconjBy.pow_right (a := X) h i)
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl), Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, hp]

/-- If `[X, a] = b` commutes with the nilpotent element `a`, then `X e^a = e^a (X + b)`. -/
theorem mul_exp_eq_exp_mul_add_of_isNilpotent {X a b : A} [SMulCommClass ℚ A A]
    [IsScalarTower ℚ A A] (ha : IsNilpotent a) (h : X * a = a * X + b) (hab : Commute a b) :
    X * IsNilpotent.exp a = IsNilpotent.exp a * (X + b) := by
  obtain ⟨k, hk⟩ := ha
  have hp : ∀ i : ℕ, X * a ^ (i + 1) = a ^ (i + 1) * X + (i + 1) • (a ^ i * b) := fun i ↦ by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc (a ^ (i + 1)) X a, h, mul_add,
        smul_mul_assoc, mul_assoc (a ^ i) b a, ← hab.eq, ← mul_assoc (a ^ i) a b, ← pow_succ,
        ← mul_assoc, ← pow_succ, add_assoc, ← succ_nsmul']
  have hk' : a ^ (k + 1) = 0 := pow_eq_zero_of_le k.le_succ hk
  rw [mul_add]
  conv_rhs => arg 2; rw [IsNilpotent.exp_eq_sum hk]
  rw [IsNilpotent.exp_eq_sum hk', Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_range_succ', Finset.sum_range_succ', add_right_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, hp, smul_add, smul_mul_assoc, smul_mul_assoc]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
  · simp

/-- **The exponential is injective at `0`**: a nilpotent `a` with `e^a = 1` is zero. -/
theorem eq_zero_of_isNilpotent_exp_eq_one {a : A} [SMulCommClass ℚ A A] [IsScalarTower ℚ A A]
    (ha : IsNilpotent a) (h : IsNilpotent.exp a = 1) : a = 0 := by
  obtain ⟨k, hk⟩ := ha
  have hk' : a ^ (k + 2) = 0 := pow_eq_zero_of_le (by lia) hk
  set r : A := ∑ i ∈ Finset.range k, ((i + 2).factorial : ℚ)⁻¹ • a ^ i with hr
  have har : Commute a r := Commute.sum_right _ _ _ fun i _ ↦
    ((Commute.refl a).pow_right i).smul_right _
  have h1 : IsNilpotent.exp a = 1 + a * (1 + a * r) := by
    rw [IsNilpotent.exp_eq_sum hk', Finset.sum_range_succ', Finset.sum_range_succ', mul_add,
      mul_one, hr, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_smul_comm, ← pow_succ']
    simp [add_comm, add_left_comm]
  have hu : IsUnit (1 + a * r) := (har.isNilpotent_mul_right ⟨k, hk⟩).isUnit_one_add
  rw [h, left_eq_add] at h1
  exact hu.mul_left_eq_zero.mp h1

end Nilpotent

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Quadratic exponents -/

/-- **The pairing operator of two families of modes** `a_i = c_{a(i)}` and `b_j = c_{b(j)}`:
`Σ_{ij} T_{ij} a_i† b_j†`, linear in the matrix `T`. Source: arXiv:1507.08837, `eqA`
(lines 307–317). -/
def pairingOf {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n) :
    Matrix ι κ ℂ →ₗ[ℂ] Module.End ℂ (Fock n) where
  toFun T := ∑ i, ∑ j, T i j • (cdag (a i) * cdag (b j))
  map_add' T T' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z T := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- **The general quadratic exponent** `Σ_{ij} T_{ij} c†_i c†_j`. Source: arXiv:1507.08837,
the exponent of `fst` (lines 129–137). -/
abbrev quadratic : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ (Fock n) :=
  pairingOf id id

/-- **The pairing operator** `Σ_{ij} T_{ij} a_i† b_j†` of the modes `a_i` (`Sum.inl i`) with the
modes `b_j` (`Sum.inr j`). Source: arXiv:1507.08837, `eqA` (lines 307–317). -/
def pairing {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Matrix m n ℂ →ₗ[ℂ] Module.End ℂ (Fock (m ⊕ n)) :=
  pairingOf Sum.inl Sum.inr

section PairingOf

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)

omit [Fintype n] in
theorem pairingOf_apply (T : Matrix ι κ ℂ) :
    pairingOf a b T = ∑ i, ∑ j, T i j • (cdag (a i) * cdag (b j)) :=
  rfl

omit [Fintype n] in
theorem commute_cdag_mul_cdag (i j k : n) : Commute (cdag i * cdag j) (cdag k) := by
  have h : ∀ i j : n, cdag i * cdag j = -(cdag j * cdag i) := fun i j ↦
    eq_neg_of_add_eq_zero_left (cdag_cdag i j)
  change cdag i * cdag j * cdag k = cdag k * (cdag i * cdag j)
  rw [mul_assoc, h j k, mul_neg, ← mul_assoc, h i k, neg_mul, neg_neg, mul_assoc]

omit [Fintype n] in
theorem isNilpotent_cdag_mul_cdag (i j : n) : IsNilpotent (cdag i * cdag j) := by
  refine ⟨2, ?_⟩
  rw [sq, ← mul_assoc, (commute_cdag_mul_cdag i j i).eq, ← mul_assoc, cdag_mul_self, zero_mul,
    zero_mul]

omit [Fintype n] in
/-- A pair of creation operators commutes with every pairing operator. -/
theorem commute_pairingOf {X : Module.End ℂ (Fock n)} (h : ∀ i j, Commute X (cdag i * cdag j))
    (T : Matrix ι κ ℂ) : Commute X (pairingOf a b T) :=
  Commute.sum_right _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun _ _ ↦ (h _ _).smul_right _

omit [Fintype n] in
/-- **Pairing operators commute.** -/
theorem commute_pairingOf_pairingOf {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] (a' : ι' → n)
    (b' : κ' → n) (T : Matrix ι κ ℂ) (S : Matrix ι' κ' ℂ) :
    Commute (pairingOf a b T) (pairingOf a' b' S) :=
  commute_pairingOf _ _ (fun i j ↦ (commute_pairingOf a b (fun k l ↦
    (commute_cdag_mul_cdag i j k).mul_right (commute_cdag_mul_cdag i j l)) T).symm) S

omit [Fintype n] in
/-- **The pairing operator is nilpotent**, so its exponential is a finite sum. -/
theorem isNilpotent_pairingOf (T : Matrix ι κ ℂ) : IsNilpotent (pairingOf a b T) := by
  have hc : ∀ i j k l : n, Commute (cdag i * cdag j) (cdag k * cdag l) := fun i j k l ↦
    (commute_cdag_mul_cdag i j k).mul_right (commute_cdag_mul_cdag i j l)
  refine Commute.isNilpotent_sum (fun i _ ↦ Commute.isNilpotent_sum (fun j _ ↦
    (isNilpotent_cdag_mul_cdag _ _).smul _) fun j j' _ _ ↦
      ((hc _ _ _ _).smul_left _).smul_right _) fun i i' _ _ ↦ ?_
  exact Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_right _ _ _ fun j' _ ↦
    ((hc _ _ _ _).smul_left _).smul_right _

end PairingOf

/-- A bilinear expression in linear combinations of two families: with
`x'_p = Σ_k M_{kp} x_k` and `y'_q = Σ_l N_{lq} y_l`,
`Σ_{pq} T_{pq} x'_p y'_q = Σ_{kl} (M T Nᵀ)_{kl} x_k y_l`. -/
theorem sum_smul_sum_mul_sum {A ι κ k m : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [Fintype κ]
    [Fintype k] [Fintype m] (M : Matrix k ι ℂ) (N : Matrix m κ ℂ) (T : Matrix ι κ ℂ) (x : k → A)
    (y : m → A) :
    ∑ p, ∑ q, T p q • ((∑ k, M k p • x k) * ∑ l, N l q • y l) =
      ∑ k, ∑ l, (M * T * Nᵀ) k l • (x k * y l) := by
  have h : ∀ p q, T p q • ((∑ k, M k p • x k) * ∑ l, N l q • y l) =
      ∑ k, ∑ l, (M k p * T p q * N l q) • (x k * y l) := fun p q ↦ by
    rw [Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    ring
  simp only [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, Finset.sum_mul]
  calc _ = ∑ k, ∑ p, ∑ q, ∑ l, (M k p * T p q * N l q) • (x k * y l) := by
        rw [Finset.sum_comm (γ := k)]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc _ = ∑ p, ∑ l, ∑ q, (M k p * T p q * N l q) • (x k * y l) :=
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
          _ = ∑ l, ∑ p, ∑ q, (M k p * T p q * N l q) • (x k * y l) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm

/-- The pairing operator of two families of modes is the quadratic exponent of the matrix
`T` extended by zero to all modes. -/
theorem pairingOf_eq_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)
    (T : Matrix ι κ ℂ) :
    pairingOf a b T = quadratic ((1 : Matrix n n ℂ).submatrix id a * T *
      ((1 : Matrix n n ℂ).submatrix id b)ᵀ) := by
  rw [quadratic, pairingOf_apply id id]
  rw [← sum_smul_sum_mul_sum _ _ _ (fun k ↦ cdag (id k)) fun l ↦ cdag (id l)]
  simp [Matrix.one_apply, pairingOf_apply]

/-- **Change of modes in the quadratic exponent**: `Λ(M)` moves past `Σ_{ij} T_{ij} c†_i c†_j` as
`T ↦ M T Mᵀ`. -/
theorem secondQ_mul_quadratic (M T : Matrix n n ℂ) :
    secondQ M * quadratic T = quadratic (M * T * Mᵀ) * secondQ M := by
  have h : ∀ i j, secondQ M * (cdag i * cdag j) =
      ((∑ k, M k i • cdag k) * ∑ l, M l j • cdag l) * secondQ M := fun i j ↦ by
    rw [← mul_assoc, secondQ_mul_cdag, mul_assoc, secondQ_mul_cdag, mul_assoc]
  rw [pairingOf_apply, pairingOf_apply]
  simp only [id]
  rw [← sum_smul_sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul _ _ (secondQ M), mul_smul_comm, h, smul_mul_assoc]

/-! ### Gaussian states -/

/-- **The Gaussian operator** `exp(Σ_{ij} T_{ij} c†_i c†_j)`, a finite sum because the exponent is
nilpotent. Source: arXiv:1507.08837, lines 129–137. -/
def gaussianOp (T : Matrix n n ℂ) : Module.End ℂ (Fock n) :=
  IsNilpotent.exp (quadratic T)

/-- **The Gaussian state** `exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩`. Source: arXiv:1507.08837, `fst`
(lines 129–137). -/
def gaussianState (T : Matrix n n ℂ) : Fock n :=
  gaussianOp T 1

theorem gaussianOp_add (T S : Matrix n n ℂ) : gaussianOp (T + S) = gaussianOp T * gaussianOp S := by
  rw [gaussianOp, map_add, IsNilpotent.exp_add_of_commute (commute_pairingOf_pairingOf _ _ _ _ _ _)
    (isNilpotent_pairingOf _ _ _) (isNilpotent_pairingOf _ _ _)]
  rfl

theorem gaussianOp_zero : gaussianOp (0 : Matrix n n ℂ) = 1 := by
  rw [gaussianOp, map_zero, IsNilpotent.exp_zero]

theorem isUnit_gaussianOp (T : Matrix n n ℂ) : IsUnit (gaussianOp T) :=
  IsNilpotent.isUnit_exp (isNilpotent_pairingOf _ _ _)

/-- **Covariance of the Gaussian operator**:
`Λ(M) exp(Σ T_{ij} c†_i c†_j) = exp(Σ (M T Mᵀ)_{ij} c†_i c†_j) Λ(M)`. -/
theorem secondQ_mul_gaussianOp (M T : Matrix n n ℂ) :
    secondQ M * gaussianOp T = gaussianOp (M * T * Mᵀ) * secondQ M :=
  mul_exp_eq_exp_mul_of_isNilpotent (isNilpotent_pairingOf _ _ _) (isNilpotent_pairingOf _ _ _)
    (secondQ_mul_quadratic M T)

/-- **Covariance of the Gaussian state**:
`Λ(M) exp(Σ T_{ij} c†_i c†_j) |Ω⟩ = exp(Σ (M T Mᵀ)_{ij} c†_i c†_j) |Ω⟩`. -/
theorem secondQ_gaussianState (M T : Matrix n n ℂ) :
    secondQ M (gaussianState T) = gaussianState (M * T * Mᵀ) := by
  have h := LinearMap.congr_fun (secondQ_mul_gaussianOp M T) 1
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, secondQ_apply_one] at h

/-! ### The amplitudes of the vacuum and of the pairs -/

omit [Fintype n] in
/-- The amplitude of the vacuum vanishes on every state with a creation operator in front. -/
theorem algebraMapInv_cdag (i : n) (x : Fock n) :
    ExteriorAlgebra.algebraMapInv (cdag i x) = (0 : ℂ) := by
  rw [cdag_apply, map_mul]
  simp [ExteriorAlgebra.algebraMapInv]

omit [Fintype n] in
theorem algebraMapInv_pairingOf {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)
    (T : Matrix ι κ ℂ) (x : Fock n) :
    ExteriorAlgebra.algebraMapInv (pairingOf a b T x) = (0 : ℂ) := by
  simp only [pairingOf_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    mul_apply_eq_comp, algebraMapInv_cdag, smul_zero, Finset.sum_const_zero]

/-- **The amplitude of the pair `k, l`**:
`c_l c_k Σ_{ij} T_{ij} c†_i c†_j |Ω⟩ = (T_{kl} - T_{lk}) |Ω⟩`. -/
theorem c_c_quadratic_one (T : Matrix n n ℂ) (k l : n) :
    c l (c k (quadratic T 1)) = (T k l - T l k) • 1 := by
  have hc : ∀ (a i : n) (x : Fock n), c a (cdag i x) =
      (if a = i then x else 0) - cdag i (c a x) := fun a i x ↦ by
    have h := LinearMap.congr_fun (c_cdag a i) x
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at h
    rw [eq_sub_iff_add_eq, h]
    split_ifs <;> simp
  have h0 : ∀ a : n, c a (1 : Fock n) = 0 := fun a ↦ contractLeft_one (Q := 0) _
  have h : ∀ i j : n, c l (c k (cdag i (cdag j 1))) =
      ((if k = i ∧ l = j then 1 else 0) - if l = i ∧ k = j then 1 else 0 : ℂ) • 1 := fun i j ↦ by
    rw [hc k i, hc k j, h0, map_zero, sub_zero, map_sub, hc l i]
    split_ifs <;> simp_all
  simp only [pairingOf_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    mul_apply_eq_comp, id, h, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [mul_sub, Finset.sum_sub_distrib, ite_and]

/-- **A quadratic exponent changes sign with the transpose of its matrix**: the creation operators
anticommute. -/
theorem quadratic_transpose (T : Matrix n n ℂ) : quadratic Tᵀ = -quadratic T := by
  simp only [pairingOf_apply, ← Finset.sum_neg_distrib, id, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (cdag_cdag j i), smul_neg]

theorem quadratic_eq_zero_of_transpose_eq {T : Matrix n n ℂ} (h : Tᵀ = T) : quadratic T = 0 := by
  have h' := quadratic_transpose T
  rw [h, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h'
  exact (smul_eq_zero_iff_right two_ne_zero).mp h'

/-- A quadratic exponent creates a multiple of the vacuum from the vacuum if and only if the
multiple is zero and its matrix is symmetric. -/
theorem quadratic_one_eq_smul_iff (T : Matrix n n ℂ) (z : ℂ) :
    quadratic T 1 = z • 1 ↔ z = 0 ∧ Tᵀ = T := by
  constructor
  · intro h
    have hz : z = 0 := by
      have := congrArg ExteriorAlgebra.algebraMapInv h
      rw [algebraMapInv_pairingOf, map_smul, map_one, smul_eq_mul, mul_one] at this
      exact this.symm
    refine ⟨hz, Matrix.ext fun k l ↦ ?_⟩
    have h' := c_c_quadratic_one T l k
    rw [h, hz, zero_smul, map_zero, map_zero, eq_comm,
      smul_eq_zero_iff_left (one_ne_zero (α := Fock n)), sub_eq_zero] at h'
    exact h'
  · rintro ⟨rfl, hT⟩
    rw [quadratic_eq_zero_of_transpose_eq hT, zero_smul, LinearMap.zero_apply]

/-- **A quadratic exponent vanishes if and only if its matrix is symmetric.** -/
theorem quadratic_eq_zero_iff (T : Matrix n n ℂ) : quadratic T = 0 ↔ Tᵀ = T := by
  refine ⟨fun h ↦ ((quadratic_one_eq_smul_iff T 0).mp ?_).2, quadratic_eq_zero_of_transpose_eq⟩
  rw [h, zero_smul, LinearMap.zero_apply]

/-- **Two quadratic exponents agree if and only if the antisymmetric parts of their matrices
do.** -/
theorem quadratic_eq_iff (T S : Matrix n n ℂ) : quadratic T = quadratic S ↔ T - Tᵀ = S - Sᵀ := by
  rw [← sub_eq_zero, ← map_sub, quadratic_eq_zero_iff, Matrix.transpose_sub,
    sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, eq_comm (a := Tᵀ + S), add_comm Tᵀ S]

/-- **The amplitude of the vacuum in a Gaussian state is one.** -/
theorem algebraMapInv_gaussianState (T : Matrix n n ℂ) :
    ExteriorAlgebra.algebraMapInv (gaussianState T) = (1 : ℂ) := by
  obtain ⟨k, hk⟩ := isNilpotent_pairingOf id id T
  rw [gaussianState, gaussianOp, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le k.le_succ hk),
    Finset.sum_range_succ', LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_zero fun i _ ↦ ?_]
  · simp
  · rw [LinearMap.smul_apply, map_rat_smul, pow_succ', mul_apply_eq_comp,
      algebraMapInv_pairingOf, smul_zero]

/-- A Gaussian operator that fixes the vacuum has a vanishing exponent. -/
theorem quadratic_eq_zero_of_gaussianState_eq_one {T : Matrix n n ℂ} (h : gaussianState T = 1) :
    quadratic T = 0 := by
  refine eq_zero_of_isNilpotent_exp_eq_one (isNilpotent_pairingOf _ _ _) ?_
  have hc : ∀ a : n, Commute (gaussianOp T) (cdag a) := fun a ↦ by
    have h1 : cdag a * gaussianOp T = gaussianOp T * cdag a :=
      mul_exp_eq_exp_mul_of_isNilpotent (isNilpotent_pairingOf _ _ _) (isNilpotent_pairingOf _ _ _)
        (commute_pairingOf _ _ (fun i j ↦ (commute_cdag_mul_cdag i j a).symm) T).eq
    exact h1.symm
  rw [← secondQ_one]
  refine eq_secondQ_of_mul_cdag h fun a ↦ ?_
  refine (hc a).eq.trans ?_
  simp [Matrix.one_apply, gaussianOp]

/-- **When two Gaussian states are proportional**: the factor is one and the antisymmetric parts
of the matrices agree. The amplitude of the vacuum is one in both states. -/
theorem gaussianState_eq_smul_iff (T S : Matrix n n ℂ) (z : ℂ) :
    gaussianState T = z • gaussianState S ↔ z = 1 ∧ T - Tᵀ = S - Sᵀ := by
  constructor
  · intro h
    have hz : z = 1 := by
      have h' := congrArg ExteriorAlgebra.algebraMapInv h
      rw [map_smul, algebraMapInv_gaussianState, algebraMapInv_gaussianState, smul_eq_mul,
        mul_one] at h'
      exact h'.symm
    refine ⟨hz, ?_⟩
    rw [hz, one_smul] at h
    rw [← quadratic_eq_iff, ← sub_eq_zero, ← map_sub]
    refine quadratic_eq_zero_of_gaussianState_eq_one ?_
    have h1 : gaussianOp (-S) (gaussianState T) = gaussianState (T - S) := by
      rw [sub_eq_neg_add, gaussianState, gaussianState, gaussianOp_add]
      rfl
    rw [← h1, h, gaussianState, ← mul_apply_eq_comp, ← gaussianOp_add, neg_add_cancel,
      gaussianOp_zero, one_apply_eq_self]
  · rintro ⟨rfl, h⟩
    rw [one_smul, gaussianState, gaussianState, gaussianOp, gaussianOp,
      (quadratic_eq_iff T S).mpr h]

/-- **A Gaussian state determines the antisymmetric part of its matrix.** -/
theorem gaussianState_eq_iff (T S : Matrix n n ℂ) :
    gaussianState T = gaussianState S ↔ T - Tᵀ = S - Sᵀ := by
  simpa using gaussianState_eq_smul_iff T S 1

/-! ### The groups that fix a Gaussian state -/

/-- **When a change of modes fixes a Gaussian state up to a factor**: the factor is one and the
antisymmetric matrix `A = T - Tᵀ` satisfies `M A Mᵀ = A`. -/
theorem secondQ_gaussianState_eq_smul_iff (M T : Matrix n n ℂ) (z : ℂ) :
    secondQ M (gaussianState T) = z • gaussianState T ↔
      z = 1 ∧ M * (T - Tᵀ) * Mᵀ = T - Tᵀ := by
  rw [secondQ_gaussianState, gaussianState_eq_smul_iff]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]

theorem secondQ_gaussianState_eq_iff (M T : Matrix n n ℂ) :
    secondQ M (gaussianState T) = gaussianState T ↔ M * (T - Tᵀ) * Mᵀ = T - Tᵀ := by
  simpa using secondQ_gaussianState_eq_smul_iff M T 1

/-- **The Gaussian operator commutes with a change of modes if and only if the Gaussian state is
fixed by it.** The sources impose the symmetry on the operator (arXiv:1507.08837, lines 325–328;
arXiv:1607.08115, `gausslaw`). -/
theorem commute_secondQ_gaussianOp_iff (M T : Matrix n n ℂ) :
    Commute (secondQ M) (gaussianOp T) ↔ secondQ M (gaussianState T) = gaussianState T := by
  constructor
  · intro h
    have h' := LinearMap.congr_fun h.eq 1
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, secondQ_apply_one] at h'
  · intro h
    rw [secondQ_gaussianState, gaussianState_eq_iff, ← quadratic_eq_iff] at h
    change secondQ M * gaussianOp T = gaussianOp T * secondQ M
    rw [secondQ_mul_gaussianOp, gaussianOp, h]
    rfl

section Group

variable {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

/-- **Invariance of a Gaussian state under a group, up to a character**: when `G` acts on the modes
by the representation `D`, the state `exp(Σ T_{ij} c†_i c†_j) |Ω⟩` transforms by the factor `χ(g)`
if and only if `χ = 1` and `D(g) A D(g)ᵀ = A` for all `g`, with `A = T - Tᵀ`. A static charge is
therefore impossible. -/
theorem charge_gaussianState_eq_smul_iff (T : Matrix n n ℂ) (χ : G → ℂ) :
    (∀ g, ((matter D).charge g : Module.End ℂ (Fock n)) (gaussianState T) =
        χ g • gaussianState T) ↔
      (∀ g, χ g = 1) ∧ ∀ g, D g * (T - Tᵀ) * (D g)ᵀ = T - Tᵀ := by
  rw [← forall_and]
  exact forall_congr' fun g ↦ secondQ_gaussianState_eq_smul_iff (D g) T (χ g)

/-- **Invariance of a Gaussian state under a group**: for an antisymmetric matrix `T`,
`exp(Σ T_{ij} c†_i c†_j) |Ω⟩` is fixed by the action of `G` on the modes if and only if
`D(g) T D(g)ᵀ = T` for all `g`. -/
theorem charge_gaussianState_eq_iff {T : Matrix n n ℂ} (hT : Tᵀ = -T) :
    (∀ g, ((matter D).charge g : Module.End ℂ (Fock n)) (gaussianState T) = gaussianState T) ↔
      ∀ g, D g * T * (D g)ᵀ = T := by
  refine forall_congr' fun g ↦ (secondQ_gaussianState_eq_iff (D g) T).trans ?_
  rw [hT, sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, ← two_smul ℂ, ← two_smul ℂ,
    (smul_right_injective _ (two_ne_zero (α := ℂ))).eq_iff]

end Group

/-! ### One-body operators and charges -/

/-- **The commutator of a one-body operator with a quadratic exponent**:
`[ψ†hψ, Σ T_{ij} c†_i c†_j] = Σ (hT + Thᵀ)_{ij} c†_i c†_j`. -/
theorem oneBody_mul_quadratic (h T : Matrix n n ℂ) :
    oneBody h * quadratic T = quadratic T * oneBody h + quadratic (h * T + T * hᵀ) := by
  have h1 : ∀ i j, oneBody h * (cdag i * cdag j) = cdag i * cdag j * oneBody h +
      ((∑ k, h k i • cdag k) * cdag j + cdag i * ∑ k, h k j • cdag k) := fun i j ↦ by
    rw [← mul_assoc, oneBody_mul_cdag, add_mul, mul_assoc, oneBody_mul_cdag, mul_add, mul_assoc]
    abel
  have h2 := sum_smul_sum_mul_sum h 1 T cdag cdag
  have h3 := sum_smul_sum_mul_sum 1 h T cdag cdag
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at h2 h3
  rw [map_add, pairingOf_apply, pairingOf_apply, pairingOf_apply]
  simp only [id]
  rw [← h2, ← h3]
  simp only [Finset.mul_sum, Finset.sum_mul _ _ (oneBody h), mul_smul_comm, h1, smul_mul_assoc,
    smul_add, Finset.sum_add_distrib]

/-- **When a Gaussian state is an eigenvector of a one-body operator** `ψ†hψ`: the eigenvalue is
zero and `h A + A hᵀ = 0` with `A = T - Tᵀ`. -/
theorem oneBody_gaussianState_eq_smul_iff (h T : Matrix n n ℂ) (q : ℂ) :
    oneBody h (gaussianState T) = q • gaussianState T ↔
      q = 0 ∧ h * (T - Tᵀ) + (T - Tᵀ) * hᵀ = 0 := by
  have h1 : oneBody h (gaussianState T) = gaussianOp T (quadratic (h * T + T * hᵀ) 1) := by
    have := LinearMap.congr_fun (mul_exp_eq_exp_mul_add_of_isNilpotent
      (isNilpotent_pairingOf id id T) (oneBody_mul_quadratic h T)
      (commute_pairingOf_pairingOf _ _ _ _ _ _)) 1
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, oneBody_apply_one,
      zero_add] at this
    exact this
  have hinj : Function.Injective (gaussianOp T) :=
    ((Module.End.isUnit_iff _).mp (isUnit_gaussianOp T)).1
  rw [h1, gaussianState, ← map_smul, hinj.eq_iff, quadratic_one_eq_smul_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [eq_comm, ← sub_eq_zero]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul]
  rw [show h * T + T * hᵀ - (Tᵀ * hᵀ + h * Tᵀ) = h * T - h * Tᵀ + (T * hᵀ - Tᵀ * hᵀ) by abel]

/-- **The charge** `Σ_i w_i n_i` of the modes with weights `w`. Source: arXiv:1507.08837,
`fiducialG` (lines 273–284), the difference of the numbers of positive and of negative modes. -/
def chargeOp (w : n → ℂ) : Module.End ℂ (Fock n) :=
  ∑ i, w i • number i

theorem chargeOp_eq_oneBody (w : n → ℂ) : chargeOp w = oneBody (diagonal w) := by
  simp [chargeOp, oneBody_apply, Matrix.diagonal_apply, number]

/-- **When a Gaussian state has a definite charge**: the charge is zero, and the exponent couples
two modes only if their weights are opposite, that is `T_{ij} = T_{ji}` unless `w_i + w_j = 0`.
Source: arXiv:1507.08837, the proof of Statement `th:gauss` (lines 320–337). -/
theorem chargeOp_gaussianState_eq_smul_iff (w : n → ℂ) (T : Matrix n n ℂ) (q : ℂ) :
    chargeOp w (gaussianState T) = q • gaussianState T ↔
      q = 0 ∧ ∀ i j, w i + w j ≠ 0 → T i j = T j i := by
  rw [chargeOp_eq_oneBody, oneBody_gaussianState_eq_smul_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    mul_comm _ (w j), ← add_mul, Matrix.zero_apply, mul_eq_zero, Matrix.sub_apply,
    Matrix.transpose_apply, sub_eq_zero, or_iff_not_imp_left]

/-- **The same for the group `U(1)`**: with real weights `w`, the state is multiplied by
`e^{iφq}` under `c†_i ↦ e^{iφw_i} c†_i` for every angle `φ` if and only if `q = 0` and the exponent
couples only modes of opposite weights. Source: arXiv:1507.08837, lines 325–328. -/
theorem secondQ_phase_gaussianState_iff (w : n → ℝ) (T : Matrix n n ℂ) (q : ℝ) :
    (∀ φ : ℝ, secondQ (diagonal fun i ↦ Complex.exp (φ * w i * Complex.I)) (gaussianState T) =
        Complex.exp (φ * q * Complex.I) • gaussianState T) ↔
      q = 0 ∧ ∀ i j, w i + w j ≠ 0 → T i j = T j i := by
  have key : ∀ x : ℝ, (∀ φ : ℝ, Complex.exp (φ * x * Complex.I) = 1) → x = 0 := fun x h ↦ by
    by_contra hx
    have h' := h (Real.pi / x)
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hx, Complex.exp_pi_mul_I] at h'
    norm_num at h'
  simp only [secondQ_gaussianState_eq_smul_iff, forall_and]
  refine and_congr ⟨key q, fun h φ ↦ by simp [h]⟩ ?_
  have hent : ∀ (φ : ℝ) (i j : n), ((diagonal fun i ↦ Complex.exp (φ * w i * Complex.I)) *
      (T - Tᵀ) * (diagonal fun i ↦ Complex.exp (φ * w i * Complex.I))ᵀ) i j =
      Complex.exp (φ * (w i + w j : ℝ) * Complex.I) * (T - Tᵀ) i j := fun φ i j ↦ by
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  constructor
  · intro h i j hij
    by_contra hT
    refine hij (key _ fun φ ↦ ?_)
    have h' := congrFun (congrFun (h φ) i) j
    rw [hent] at h'
    exact (mul_eq_right₀ (by rwa [Matrix.sub_apply, Matrix.transpose_apply, sub_ne_zero])).mp h'
  · intro h φ
    ext i j
    rw [hent]
    by_cases hij : w i + w j = 0
    · simp [hij]
    · simp [h i j hij]

/-! ### Pairings between two families of modes -/

section Pairing

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → n} {b : κ → n}

/-- The exponential of the pairing operator of two families is a Gaussian operator. -/
theorem exp_pairingOf (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) :
    IsNilpotent.exp (pairingOf a b T) = gaussianOp ((1 : Matrix n n ℂ).submatrix id a * T *
      ((1 : Matrix n n ℂ).submatrix id b)ᵀ) := by
  rw [pairingOf_eq_quadratic, gaussianOp]

omit [Fintype n] in
/-- The matrix `T` extended by zero to all modes. -/
theorem extend_apply (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) (i j : n) :
    ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ) i j =
      ∑ p, ∑ q, if i = a p ∧ j = b q then T p q else 0 := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
    id, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> simp_all

omit [Fintype n] in
/-- The antisymmetric matrix of a pairing, between a mode of the first and a mode of the second
family, when the two families are disjoint and each consists of distinct modes. -/
theorem extend_sub_transpose_apply_inl_inr (hab : Function.Injective (Sum.elim a b))
    (T : Matrix ι κ ℂ) (p : ι) (q : κ) :
    ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ -
      ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ)ᵀ)
        (a p) (b q) = T p q := by
  have ha : ∀ p p', a p = a p' ↔ p = p' := fun p p' ↦ by
    simpa using hab.eq_iff (a := Sum.inl p) (b := Sum.inl p')
  have hb : ∀ q q', b q = b q' ↔ q = q' := fun q q' ↦ by
    simpa using hab.eq_iff (a := Sum.inr q) (b := Sum.inr q')
  have hba : ∀ p q, b q ≠ a p := fun p q h ↦ by
    simpa using hab (a₁ := Sum.inr q) (a₂ := Sum.inl p) h
  rw [Matrix.sub_apply, Matrix.transpose_apply, extend_apply, extend_apply,
    Fintype.sum_eq_single p fun p' hp ↦ Finset.sum_eq_zero fun q' _ ↦ by simp [ha, hp.symm],
    Fintype.sum_eq_single q fun q' hq ↦ by simp [hb, hq.symm]]
  simp [hba]

omit [Fintype n] in
/-- A pairing does not couple two modes of the first family. -/
theorem extend_apply_inl_inl (hab : Function.Injective (Sum.elim a b))
    (T : Matrix ι κ ℂ) (p : ι) (j : n) :
    ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ) j (a p) =
      0 := by
  have hab' : ∀ p q, a p ≠ b q := fun p q h ↦ by
    simpa using hab (a₁ := Sum.inl p) (a₂ := Sum.inr q) h
  rw [extend_apply]
  simp [hab']

omit [Fintype n] in
/-- A pairing does not couple two modes of the second family. -/
theorem extend_apply_inr_inr (hab : Function.Injective (Sum.elim a b))
    (T : Matrix ι κ ℂ) (q : κ) (j : n) :
    ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ) (b q) j =
      0 := by
  have hba : ∀ p q, b q ≠ a p := fun p q h ↦ by
    simpa using hab (a₁ := Sum.inr q) (a₂ := Sum.inl p) h
  rw [extend_apply]
  simp [hba]

omit [Fintype n] in
/-- **A pairing state determines its matrix**, for two disjoint families of distinct modes. -/
theorem exp_pairingOf_one_injective [Finite n] (hab : Function.Injective (Sum.elim a b)) :
    Function.Injective fun T : Matrix ι κ ℂ ↦ IsNilpotent.exp (pairingOf a b T) (1 : Fock n) := by
  cases nonempty_fintype n
  intro T S h
  simp only [exp_pairingOf] at h
  have h' := (gaussianState_eq_iff _ _).mp h
  ext p q
  rw [← extend_sub_transpose_apply_inl_inr hab T, h', extend_sub_transpose_apply_inl_inr hab S]

/-- **A Gaussian state that couples only modes of different families is a pairing state**, with
matrix `T_{pq} = T̂_{a(p) b(q)} - T̂_{b(q) a(p)}`. -/
theorem gaussianState_eq_exp_pairingOf (hab : Function.Bijective (Sum.elim a b))
    (T : Matrix n n ℂ) (ha : ∀ p p', T (a p) (a p') = T (a p') (a p))
    (hb : ∀ q q', T (b q) (b q') = T (b q') (b q)) :
    gaussianState T =
      IsNilpotent.exp (pairingOf a b (Matrix.of fun p q ↦ T (a p) (b q) - T (b q) (a p))) 1 := by
  rw [exp_pairingOf]
  refine (gaussianState_eq_iff _ _).mpr ?_
  have hodd : ∀ (M : Matrix n n ℂ) (i j : n), (M - Mᵀ) i j = -(M - Mᵀ) j i := fun M i j ↦ by
    simp
  ext i j
  obtain ⟨x, rfl⟩ := hab.2 i
  obtain ⟨y, rfl⟩ := hab.2 j
  rcases x with p | q <;> rcases y with p' | q' <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.transpose_apply,
      extend_apply_inl_inl hab.1, extend_apply_inl_inl hab.1, ha, sub_self, sub_zero]
  · rw [extend_sub_transpose_apply_inl_inr hab.1]
    rfl
  · rw [hodd, hodd (_ * _ * _), extend_sub_transpose_apply_inl_inr hab.1]
    rfl
  · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.transpose_apply,
      extend_apply_inr_inr hab.1, extend_apply_inr_inr hab.1, hb, sub_self, sub_zero]

/-- **The Gaussian states with a definite charge are the pairing states of negative with positive
modes**, and their charge is zero: let the modes consist of modes `a_p` of weight `-e` and modes
`b_q` of weight `e ≠ 0`. A state is of the form `exp(Σ T_{ij} c†_i c†_j) |Ω⟩` and has charge `z` if
and only if `z = 0` and it is `exp(Σ_{pq} T_{pq} a_p† b_q†) |Ω⟩` for a matrix `T`, which is unique.
Source: arXiv:1507.08837, Statement `th:gauss` (lines 301–337). -/
theorem gaussian_and_charge_iff (hab : Function.Bijective (Sum.elim a b)) {w : n → ℂ} {e : ℂ}
    (he : e ≠ 0) (ha : ∀ p, w (a p) = -e) (hb : ∀ q, w (b q) = e) (F : Fock n) (z : ℂ) :
    ((∃ T, F = gaussianState T) ∧ chargeOp w F = z • F) ↔
      z = 0 ∧ ∃! T : Matrix ι κ ℂ, F = IsNilpotent.exp (pairingOf a b T) 1 := by
  constructor
  · rintro ⟨⟨T, rfl⟩, h⟩
    obtain ⟨hz, hT⟩ := (chargeOp_gaussianState_eq_smul_iff w T z).mp h
    have h1 := gaussianState_eq_exp_pairingOf hab T
      (fun p p' ↦ hT _ _ (by rw [ha, ha, ← neg_add, neg_ne_zero, ← two_mul]; simpa))
      (fun q q' ↦ hT _ _ (by rw [hb, hb, ← two_mul]; simpa))
    exact ⟨hz, _, h1, fun S hS ↦ exp_pairingOf_one_injective hab.1 (hS.symm.trans h1)⟩
  · rintro ⟨rfl, T, rfl, -⟩
    refine ⟨⟨_, congrArg (fun K : Module.End ℂ (Fock n) ↦ K 1) (exp_pairingOf a b T)⟩, ?_⟩
    simp only [exp_pairingOf]
    refine (chargeOp_gaussianState_eq_smul_iff w _ 0).mpr ⟨rfl, fun i j hij ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hab.2 i
    obtain ⟨y, rfl⟩ := hab.2 j
    rcases x with p | q <;> rcases y with p' | q' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hij ⊢
    · rw [extend_apply_inl_inl hab.1, extend_apply_inl_inl hab.1]
    · simp [ha, hb] at hij
    · simp [ha, hb] at hij
    · rw [extend_apply_inr_inr hab.1, extend_apply_inr_inr hab.1]

end Pairing

section Bipartite

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The pairing state** `exp(Σ_{ij} T_{ij} a_i† b_j†) |Ω⟩`. Source: arXiv:1507.08837, `fiducial1`
and `eqA` (lines 301–317). -/
def pairingState (T : Matrix m n ℂ) : Fock (m ⊕ n) :=
  IsNilpotent.exp (pairing T) 1

theorem isNilpotent_pairing (T : Matrix m n ℂ) : IsNilpotent (pairing T) :=
  isNilpotent_pairingOf _ _ _

/-- The pairing operator is the quadratic exponent of the block matrix `[[0, T], [0, 0]]`. -/
theorem pairing_eq_quadratic (T : Matrix m n ℂ) :
    pairing T = quadratic (fromBlocks 0 T 0 0) := by
  simp [pairing, pairingOf_apply, Fintype.sum_sum_type]

theorem pairingState_eq_gaussianState (T : Matrix m n ℂ) :
    pairingState T = gaussianState (fromBlocks 0 T 0 0) := by
  rw [pairingState, pairing_eq_quadratic, gaussianState, gaussianOp]

/-- **When two pairing states are proportional**: they are equal, and so are their matrices. -/
theorem pairingState_eq_smul_iff (T S : Matrix m n ℂ) (z : ℂ) :
    pairingState T = z • pairingState S ↔ z = 1 ∧ T = S := by
  rw [pairingState_eq_gaussianState, pairingState_eq_gaussianState, gaussianState_eq_smul_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa [Matrix.fromBlocks_transpose, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add] using congrArg Matrix.toBlocks₁₂ h

/-- **Covariance of the pairing state**: if the modes `a` transform by `M` and the modes `b` by
`N`, then `T ↦ M T Nᵀ`. Source: arXiv:1507.08837, the condition `rotcond` (lines 564–571);
arXiv:1607.08115, `R_A^⊺ T R_B = T` (lines 522–536). -/
theorem secondQ_fromBlocks_pairingState (M : Matrix m m ℂ) (N : Matrix n n ℂ)
    (T : Matrix m n ℂ) :
    secondQ (fromBlocks M 0 0 N) (pairingState T) = pairingState (M * T * Nᵀ) := by
  rw [pairingState_eq_gaussianState, pairingState_eq_gaussianState, secondQ_gaussianState]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- **When a change of modes fixes a pairing state up to a factor**: the factor is one and
`M T Nᵀ = T`. -/
theorem secondQ_fromBlocks_pairingState_eq_smul_iff (M : Matrix m m ℂ) (N : Matrix n n ℂ)
    (T : Matrix m n ℂ) (z : ℂ) :
    secondQ (fromBlocks M 0 0 N) (pairingState T) = z • pairingState T ↔
      z = 1 ∧ M * T * Nᵀ = T := by
  rw [secondQ_fromBlocks_pairingState, pairingState_eq_smul_iff]

/-- `Λ(M ⊕ N) exp(K(W)) = exp(K(M W Nᵀ)) Λ(M ⊕ N)`. -/
theorem secondQ_mul_exp_pairing (M : Matrix m m ℂ) (N : Matrix n n ℂ) (W : Matrix m n ℂ) :
    secondQ (fromBlocks M 0 0 N) * IsNilpotent.exp (pairing W) =
      IsNilpotent.exp (pairing (M * W * Nᵀ)) * secondQ (fromBlocks M 0 0 N) := by
  have h := secondQ_mul_gaussianOp (fromBlocks M 0 0 N) (fromBlocks 0 W 0 0)
  simpa [gaussianOp, pairing_eq_quadratic, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply] using h

/-- **The pairing state `exp(K(W)) |Ω⟩` is invariant under `(M, N)` if and only if
`M W Nᵀ = W`**: `secondQ_gaussianState_eq_iff` for a block matrix. -/
theorem secondQ_exp_pairing_eq_self_iff (M : Matrix m m ℂ) (N : Matrix n n ℂ)
    (W : Matrix m n ℂ) :
    secondQ (fromBlocks M 0 0 N) (IsNilpotent.exp (pairing W) 1) =
        IsNilpotent.exp (pairing W) 1 ↔
      M * W * Nᵀ = W := by
  simpa [pairingState] using secondQ_fromBlocks_pairingState_eq_smul_iff M N W 1

/-- The state `exp(K(W)) |Ω⟩` is invariant under the phases `e^{iα w}` of the charges `w` if and
only if `e^{iα(w_i + w'_j)} = 1` for all pairs of modes coupled by `W`. -/
theorem phase_exp_pairing_eq_self_iff (w : m → ℝ) (w' : n → ℝ) (W : Matrix m n ℂ) (α : ℝ) :
    secondQ (fromBlocks (diagonal fun i ↦ Complex.exp ((α * w i : ℝ) * Complex.I))
        0 0 (diagonal fun j ↦ Complex.exp ((α * w' j : ℝ) * Complex.I)))
          (IsNilpotent.exp (pairing W) 1) = IsNilpotent.exp (pairing W) 1 ↔
      ∀ i j, W i j ≠ 0 → Complex.exp ((α * (w i + w' j) : ℝ) * Complex.I) = 1 := by
  rw [secondQ_exp_pairing_eq_self_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
    ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add, mul_left_eq_self₀, or_comm,
    or_iff_not_imp_left]

/-- **The state `exp(K(W)) |Ω⟩` is invariant under the phases `e^{iα w}` for all `α` if and only if
`W` couples only modes of opposite charges.** In arXiv:1507.08837, lines 325–337, the condition is
that the commutators of the charge with the pairs are c-numbers; they vanish. -/
theorem forall_phase_exp_pairing_eq_self_iff (w : m → ℝ) (w' : n → ℝ) (W : Matrix m n ℂ) :
    (∀ α : ℝ, secondQ (fromBlocks
        (diagonal fun i ↦ Complex.exp ((α * w i : ℝ) * Complex.I)) 0 0
        (diagonal fun j ↦ Complex.exp ((α * w' j : ℝ) * Complex.I)))
          (IsNilpotent.exp (pairing W) 1) = IsNilpotent.exp (pairing W) 1) ↔
      ∀ i j, W i j ≠ 0 → w i + w' j = 0 := by
  simp only [phase_exp_pairing_eq_self_iff]
  constructor
  · intro hα i j hW
    by_contra hw
    have h1 := hα (Real.pi / (w i + w' j)) i j hW
    rw [div_mul_cancel₀ _ hw, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · intro hW α i j h0
    rw [hW i j h0, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

end Bipartite

/-! ### The fermionic parity -/

/-- **The parity is the second quantization of `-1`.** -/
theorem secondQ_neg_one : secondQ (-1 : Matrix n n ℂ) = parity := by
  have h : (ExteriorAlgebra.map (Matrix.toLin' (-1 : Matrix n n ℂ))) =
      (involute : Fock n →ₐ[ℂ] Fock n) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.map_apply_ι]
    exact (by simp : _ = -ExteriorAlgebra.ι ℂ m).trans (involute_ι m).symm
  rw [secondQ, h]
  rfl

/-- **Gaussian states have even parity.** Source: arXiv:1511.08426, lines 593 and 681–683 (the
fiducial operators have even fermionic parity). -/
theorem parity_gaussianState (T : Matrix n n ℂ) : parity (gaussianState T) = gaussianState T := by
  rw [← secondQ_neg_one, secondQ_gaussianState]
  simp

end FermionFock

end LGT
