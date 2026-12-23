/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionBilinear
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Pairing states of fermions

The quadratic exponent `Σ_{ij} T_{ij} c†_i c†_j` of a matrix `T`, its exponential, the Gaussian
state `exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩`, and the pairing state `exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩`
of two sets of modes. The exponent is nilpotent, so the exponential is a finite sum.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, `fst` (lines 142–150) and
`eqA` (lines 307–315).

## Main definitions

* `LGT.FermionFock.quadratic`, `LGT.FermionFock.gaussianOp`, `LGT.FermionFock.gaussianState`.
* `LGT.FermionFock.pairing`, `LGT.FermionFock.pairingState`.
* `LGT.FermionFock.chargeOp` — the charge `Σ_i w_i n_i`.

## Main results

* `LGT.FermionFock.secondQ_gaussianState` — `T ↦ M T Mᵀ` under a change of modes.
* `LGT.FermionFock.pairingState_eq_gaussianState` — a pairing state is a Gaussian state.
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
(lines 307–315). -/
def pairingOf {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n) :
    Matrix ι κ ℂ →ₗ[ℂ] Module.End ℂ (Fock n) where
  toFun T := ∑ i, ∑ j, T i j • (cdag (a i) * cdag (b j))
  map_add' T T' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z T := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- **The general quadratic exponent** `Σ_{ij} T_{ij} c†_i c†_j`. Source: arXiv:1507.08837,
the exponent of `fst` (lines 142–150). -/
abbrev quadratic : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ (Fock n) :=
  pairingOf id id

/-- **The pairing operator** `Σ_{ij} T_{ij} a_i† b_j†` of the modes `a_i` (`Sum.inl i`) with the
modes `b_j` (`Sum.inr j`). Source: arXiv:1507.08837, `eqA` (lines 307–315). -/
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
nilpotent. Source: arXiv:1507.08837, lines 142–150. -/
def gaussianOp (T : Matrix n n ℂ) : Module.End ℂ (Fock n) :=
  IsNilpotent.exp (quadratic T)

/-- **The Gaussian state** `exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩`. Source: arXiv:1507.08837, `fst`
(lines 142–150). -/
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

theorem secondQ_apply_one (M : Matrix n n ℂ) : secondQ M (1 : Fock n) = 1 := by
  rw [secondQ_apply, map_one]

/-- **Covariance of the Gaussian state**:
`Λ(M) exp(Σ T_{ij} c†_i c†_j) |Ω⟩ = exp(Σ (M T Mᵀ)_{ij} c†_i c†_j) |Ω⟩`. -/
theorem secondQ_gaussianState (M T : Matrix n n ℂ) :
    secondQ M (gaussianState T) = gaussianState (M * T * Mᵀ) := by
  have h := LinearMap.congr_fun (secondQ_mul_gaussianOp M T) 1
  rwa [Module.End.mul_apply, Module.End.mul_apply, secondQ_apply_one] at h

/-- **The charge** `Σ_i w_i n_i` of the modes with weights `w`. Source: arXiv:1507.08837,
`fiducialG` (lines 282–287), the difference of the numbers of positive and of negative modes. -/
def chargeOp (w : n → ℂ) : Module.End ℂ (Fock n) :=
  ∑ i, w i • number i

theorem chargeOp_eq_oneBody (w : n → ℂ) : chargeOp w = oneBody (diagonal w) := by
  simp [chargeOp, oneBody_apply, Matrix.diagonal_apply, number]

section Bipartite

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The pairing state** `exp(Σ_{ij} T_{ij} a_i† b_j†) |Ω⟩`. Source: arXiv:1507.08837, `fiducial1`
and `eqA` (lines 301–315). -/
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

/-- **Covariance of the pairing state**: if the modes `a` transform by `M` and the modes `b` by
`N`, then `T ↦ M T Nᵀ`. Source: arXiv:1507.08837, the condition `rotcond` (lines 562–570);
arXiv:1607.08115, `R_A^⊺ T R_B = T` (line 520). -/
theorem secondQ_fromBlocks_pairingState (M : Matrix m m ℂ) (N : Matrix n n ℂ)
    (T : Matrix m n ℂ) :
    secondQ (fromBlocks M 0 0 N) (pairingState T) = pairingState (M * T * Nᵀ) := by
  rw [pairingState_eq_gaussianState, pairingState_eq_gaussianState, secondQ_gaussianState]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

end Bipartite

end FermionFock

end LGT
