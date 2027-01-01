/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.LinkAlgebra
import LGTLean.Models.QuantumLinkSU2.SymmetricAlgebra

/-!
# The symmetric family is a representation of the link algebra

The link operators of the symmetric family, multiplied by `√(n (n + 3))`, and the electric operators
of the two ends of the link on the spins `2j ≤ n` satisfy all relations of the link algebra of the
`SU(2)` quantum link model, the Lie algebra of `SO(5)`
(`LGT.QuantumLinkSU2.hasLinkRelations_symmetric`), and they are symmetric for the inner product in
which the states `|j m m'⟩` are orthonormal (`LGT.QuantumLinkSU2.isAdjoint_symmetricU`, …). In this
representation `L² = R²`.
-/

open LGT.SU2Irreps LGT.SU2Lattice.Untruncated ManyBody
open scoped Matrix

noncomputable section

namespace LGT.QuantumLinkSU2

/-- **The commutation relations of the link algebra** on a complex vector space, those of
`LGT.QuantumLinkSU2.IsLinkAlgebra` without the inner product. -/
structure HasLinkRelations {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L R U : Fin 3 → Module.End ℂ M) (U0 : Module.End ℂ M) : Prop where
  left : ∀ a, L a * L (a + 1) - L (a + 1) * L a = Complex.I • L (a + 2)
  right : ∀ a, R a * R (a + 1) - R (a + 1) * R a = Complex.I • R (a + 2)
  left_right : ∀ a b, L a * R b = R b * L a
  left_zero : ∀ a, L a * U0 - U0 * L a = -(Complex.I / 2) • U a
  right_zero : ∀ a, R a * U0 - U0 * R a = (Complex.I / 2) • U a
  left_same : ∀ a, L a * U a - U a * L a = (Complex.I / 2) • U0
  left_next : ∀ a, L a * U (a + 1) - U (a + 1) * L a = (Complex.I / 2) • U (a + 2)
  left_prev : ∀ a, L a * U (a + 2) - U (a + 2) * L a = -(Complex.I / 2) • U (a + 1)
  right_same : ∀ a, R a * U a - U a * R a = -(Complex.I / 2) • U0
  right_next : ∀ a, R a * U (a + 1) - U (a + 1) * R a = (Complex.I / 2) • U (a + 2)
  right_prev : ∀ a, R a * U (a + 2) - U (a + 2) * R a = -(Complex.I / 2) • U (a + 1)
  zero_same : ∀ a, U0 * U a - U a * U0 = Complex.I • (R a - L a)
  same_next : ∀ a, U a * U (a + 1) - U (a + 1) * U a = Complex.I • (R (a + 2) + L (a + 2))

/-- The link algebra on an inner product space: the relations, and symmetric operators. -/
theorem isLinkAlgebra_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {L R U : Fin 3 → Module.End ℂ W} {U0 : Module.End ℂ W} :
    IsLinkAlgebra L R U U0 ↔ HasLinkRelations L R U U0 ∧ (∀ a, (L a).IsSymmetric) ∧
      (∀ a, (R a).IsSymmetric) ∧ U0.IsSymmetric ∧ ∀ a, (U a).IsSymmetric := by
  constructor
  · intro h
    refine ⟨⟨fun a ↦ ?_, fun a ↦ ?_, h.left_right, h.left_zero, h.right_zero, h.left_same,
      h.left_next, h.left_prev, h.right_same, h.right_next, h.right_prev, h.zero_same,
      h.same_next⟩, h.left.symm, h.right.symm, h.symm_zero, h.symm⟩
    · fin_cases a
      exacts [h.left.comm01, h.left.comm12, h.left.comm20]
    · fin_cases a
      exacts [h.right.comm01, h.right.comm12, h.right.comm20]
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h1, h.left 0, h.left 1, h.left 2⟩, ⟨h2, h.right 0, h.right 1, h.right 2⟩, h3, h4,
      h.left_right, h.left_zero, h.right_zero, h.left_same, h.left_next, h.left_prev, h.right_same,
      h.right_next, h.right_prev, h.zero_same, h.same_next⟩

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-! ### Linear combinations -/

/-- Closes linear identities with coefficients in `ℂ`. -/
local macro "scalars" : tactic => `(tactic|
  (match_scalars <;> ring_nf <;> (try simp only [Complex.I_sq, Complex.I_pow_three]) <;>
    (try ring_nf)))

section Abstract

variable {A : Type*} [Ring A] [Algebra ℂ A] {L R : Fin 3 → A} {u : Fin 2 → Fin 2 → A} {s c : ℂ}

/-- `U⁰` from the entries of the link matrix. -/
private def v0 (s : ℂ) (u : Fin 2 → Fin 2 → A) : A := (s / 2) • (u 0 0 + u 1 1)

/-- `U^a` from the entries of the link matrix. -/
private def v (s : ℂ) (u : Fin 2 → Fin 2 → A) : Fin 3 → A :=
  ![(s / 2) • (-Complex.I) • (u 0 1 + u 1 0), (s / 2) • (u 0 1 - u 1 0),
    (s / 2) • (-Complex.I) • (u 0 0 - u 1 1)]

/-- The commutators of the entries of the link matrix. -/
private structure Entries (s : ℂ) (L R : Fin 3 → A) (u : Fin 2 → Fin 2 → A) : Prop where
  h1 : (s * s) • (u 0 0 * u 0 1 - u 0 1 * u 0 0) = (2 : ℂ) • (L 0 - Complex.I • L 1)
  h2 : (s * s) • (u 0 0 * u 1 0 - u 1 0 * u 0 0) = -(2 : ℂ) • (R 0 + Complex.I • R 1)
  h3 : (s * s) • (u 0 0 * u 1 1 - u 1 1 * u 0 0) = (2 : ℂ) • (R 2 - L 2)
  h4 : (s * s) • (u 0 1 * u 1 0 - u 1 0 * u 0 1) = (2 : ℂ) • (R 2 + L 2)
  h5 : (s * s) • (u 0 1 * u 1 1 - u 1 1 * u 0 1) = (2 : ℂ) • (R 0 - Complex.I • R 1)
  h6 : (s * s) • (u 1 0 * u 1 1 - u 1 1 * u 1 0) = -(2 : ℂ) • (L 0 + Complex.I • L 1)

private theorem Entries.zero_same (h : Entries s L R u) (a : Fin 3) :
    v0 s u * v s u a - v s u a * v0 s u = Complex.I • (R a - L a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  fin_cases a <;>
  simp only [v0, v, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul,
    mul_sub]
  · linear_combination (norm := skip) (-Complex.I / 4) • h1 + (-Complex.I / 4) • h2 +
      (Complex.I / 4) • h5 + (Complex.I / 4) • h6
    scalars
  · linear_combination (norm := skip) (1 / 4 : ℂ) • h1 - (1 / 4 : ℂ) • h2 -
      (1 / 4 : ℂ) • h5 + (1 / 4 : ℂ) • h6
    scalars
  · linear_combination (norm := skip) (Complex.I / 2) • h3
    scalars

private theorem Entries.same_next (h : Entries s L R u) (a : Fin 3) :
    v s u a * v s u (a + 1) - v s u (a + 1) * v s u a = Complex.I • (R (a + 2) + L (a + 2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  fin_cases a
  · change v s u 0 * v s u 1 - v s u 1 * v s u 0 = Complex.I • (R 2 + L 2)
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    linear_combination (norm := skip) (Complex.I / 2) • h4
    scalars
  · change v s u 1 * v s u 2 - v s u 2 * v s u 1 = Complex.I • (R 0 + L 0)
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    linear_combination (norm := skip) (Complex.I / 4) • h1 - (Complex.I / 4) • h2 +
      (Complex.I / 4) • h5 - (Complex.I / 4) • h6
    scalars
  · change v s u 2 * v s u 0 - v s u 0 * v s u 2 = Complex.I • (R 1 + L 1)
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    linear_combination (norm := skip) (-1 / 4 : ℂ) • h1 - (1 / 4 : ℂ) • h2 -
      (1 / 4 : ℂ) • h5 - (1 / 4 : ℂ) • h6
    scalars

/-- The commutators of the electric operators with the entries of the link matrix. -/
private structure Covariant (L R : Fin 3 → A) (u : Fin 2 → Fin 2 → A) : Prop where
  left : ∀ a m m', L a * u m m' - u m m' * L a =
    -∑ k, ((1 / 2 : ℂ) • SpinCover.pauli a) m k • u k m'
  right : ∀ a m m', R a * u m m' - u m m' * R a =
    ∑ k, ((1 / 2 : ℂ) • SpinCover.pauli a) k m' • u m k

private theorem comm_combination (x y z : A) (p q : ℂ) :
    x * (p • y + q • z) - (p • y + q • z) * x = p • (x * y - y * x) + q • (x * z - z * x) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

private theorem v0_eq (s : ℂ) (u : Fin 2 → Fin 2 → A) :
    v0 s u = (s / 2) • u 0 0 + (s / 2) • u 1 1 := by rw [v0, smul_add]
private theorem v_zero (s : ℂ) (u : Fin 2 → Fin 2 → A) :
    v s u 0 = (s / 2 * -Complex.I) • u 0 1 + (s / 2 * -Complex.I) • u 1 0 := by
  change (s / 2) • (-Complex.I) • (u 0 1 + u 1 0) = _; module
private theorem v_one (s : ℂ) (u : Fin 2 → Fin 2 → A) :
    v s u 1 = (s / 2) • u 0 1 + (-(s / 2)) • u 1 0 := by
  change (s / 2) • (u 0 1 - u 1 0) = _; module
private theorem v_two (s : ℂ) (u : Fin 2 → Fin 2 → A) :
    v s u 2 = (s / 2 * -Complex.I) • u 0 0 + (s / 2 * Complex.I) • u 1 1 := by
  change (s / 2) • (-Complex.I) • (u 0 0 - u 1 1) = _; module

/-- Reduces a commutator of an electric operator with `U⁰` or `U^a` to the entries. -/
local macro "electric_comm" h:term : tactic => `(tactic|
  (simp only [v0_eq, v_zero, v_one, v_two, comm_combination, $h:term, Fin.sum_univ_two,
      Matrix.smul_apply, SpinCover.pauli_zero, SpinCover.pauli_one, SpinCover.pauli_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
   scalars))

private theorem Covariant.left_zero (h : Covariant L R u) (a : Fin 3) :
    L a * v0 s u - v0 s u * L a = -(Complex.I / 2) • v s u a := by
  have h := h.left
  fin_cases a
  · change L 0 * v0 s u - v0 s u * L 0 = -(Complex.I / 2) • v s u 0
    electric_comm h
  · change L 1 * v0 s u - v0 s u * L 1 = -(Complex.I / 2) • v s u 1
    electric_comm h
  · change L 2 * v0 s u - v0 s u * L 2 = -(Complex.I / 2) • v s u 2
    electric_comm h

private theorem Covariant.left_same (h : Covariant L R u) (a : Fin 3) :
    L a * v s u a - v s u a * L a = (Complex.I / 2) • v0 s u := by
  have h := h.left
  fin_cases a
  · change L 0 * v s u 0 - v s u 0 * L 0 = (Complex.I / 2) • v0 s u
    electric_comm h
  · change L 1 * v s u 1 - v s u 1 * L 1 = (Complex.I / 2) • v0 s u
    electric_comm h
  · change L 2 * v s u 2 - v s u 2 * L 2 = (Complex.I / 2) • v0 s u
    electric_comm h

private theorem Covariant.left_next (h : Covariant L R u) (a : Fin 3) :
    L a * v s u (a + 1) - v s u (a + 1) * L a = (Complex.I / 2) • v s u (a + 2) := by
  have h := h.left
  fin_cases a
  · change L 0 * v s u 1 - v s u 1 * L 0 = (Complex.I / 2) • v s u 2
    electric_comm h
  · change L 1 * v s u 2 - v s u 2 * L 1 = (Complex.I / 2) • v s u 0
    electric_comm h
  · change L 2 * v s u 0 - v s u 0 * L 2 = (Complex.I / 2) • v s u 1
    electric_comm h

private theorem Covariant.left_prev (h : Covariant L R u) (a : Fin 3) :
    L a * v s u (a + 2) - v s u (a + 2) * L a = -(Complex.I / 2) • v s u (a + 1) := by
  have h := h.left
  fin_cases a
  · change L 0 * v s u 2 - v s u 2 * L 0 = -(Complex.I / 2) • v s u 1
    electric_comm h
  · change L 1 * v s u 0 - v s u 0 * L 1 = -(Complex.I / 2) • v s u 2
    electric_comm h
  · change L 2 * v s u 1 - v s u 1 * L 2 = -(Complex.I / 2) • v s u 0
    electric_comm h

private theorem Covariant.right_zero (h : Covariant L R u) (a : Fin 3) :
    R a * v0 s u - v0 s u * R a = (Complex.I / 2) • v s u a := by
  have h := h.right
  fin_cases a
  · change R 0 * v0 s u - v0 s u * R 0 = (Complex.I / 2) • v s u 0
    electric_comm h
  · change R 1 * v0 s u - v0 s u * R 1 = (Complex.I / 2) • v s u 1
    electric_comm h
  · change R 2 * v0 s u - v0 s u * R 2 = (Complex.I / 2) • v s u 2
    electric_comm h

private theorem Covariant.right_same (h : Covariant L R u) (a : Fin 3) :
    R a * v s u a - v s u a * R a = -(Complex.I / 2) • v0 s u := by
  have h := h.right
  fin_cases a
  · change R 0 * v s u 0 - v s u 0 * R 0 = -(Complex.I / 2) • v0 s u
    electric_comm h
  · change R 1 * v s u 1 - v s u 1 * R 1 = -(Complex.I / 2) • v0 s u
    electric_comm h
  · change R 2 * v s u 2 - v s u 2 * R 2 = -(Complex.I / 2) • v0 s u
    electric_comm h

private theorem Covariant.right_next (h : Covariant L R u) (a : Fin 3) :
    R a * v s u (a + 1) - v s u (a + 1) * R a = (Complex.I / 2) • v s u (a + 2) := by
  have h := h.right
  fin_cases a
  · change R 0 * v s u 1 - v s u 1 * R 0 = (Complex.I / 2) • v s u 2
    electric_comm h
  · change R 1 * v s u 2 - v s u 2 * R 1 = (Complex.I / 2) • v s u 0
    electric_comm h
  · change R 2 * v s u 0 - v s u 0 * R 2 = (Complex.I / 2) • v s u 1
    electric_comm h

private theorem Covariant.right_prev (h : Covariant L R u) (a : Fin 3) :
    R a * v s u (a + 2) - v s u (a + 2) * R a = -(Complex.I / 2) • v s u (a + 1) := by
  have h := h.right
  fin_cases a
  · change R 0 * v s u 2 - v s u 2 * R 0 = -(Complex.I / 2) • v s u 1
    electric_comm h
  · change R 1 * v s u 0 - v s u 0 * R 1 = -(Complex.I / 2) • v s u 2
    electric_comm h
  · change R 2 * v s u 1 - v s u 1 * R 2 = -(Complex.I / 2) • v s u 0
    electric_comm h

end Abstract

/-! ### The operators of the symmetric family -/

section Symmetric

private theorem mat_phiMap_eq_zero {J K : ℕ} (h1 : J ≠ K - 1) (h2 : J ≠ K + 1) (m : Fin 2) :
    mat J K (phiMap m) = 0 := by
  rw [phiMap_eq, mat_add, mat_eq_zero_of_mapsDeg (mapsDeg_pderiv m K) h1,
    mat_eq_zero_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_linX eps m) K) h2, add_zero]

/-- The link operators couple the spins `2j ≤ n` only. -/
theorem symmetricCoupling_U_eq_restrict {n : ℕ} (hn : 0 < n) (m m' : Fin 2) :
    (symmetricCoupling hD n).U m m' = ((normCoupling D hD).restrict (fun J K ↦ J ≤ n ∧ K ≤ n)
      fun J K ↦ (linkWeight n (min J K) : ℂ)).U m m' := by
  refine RepBasis.ext_single fun J Y K ↦ ?_
  rw [RepBasis.Coupling.U, RepBasis.Coupling.U, RepBasis.blockOp_single_apply,
    RepBasis.blockOp_single_apply]
  refine if_congr Iff.rfl ?_ rfl
  simp only [symmetricCoupling, RepBasis.Coupling.restrict, ite_true]
  split_ifs with h
  · rfl
  · by_cases hJK : min J K < n
    · -- the blocks are not neighbours
      by_cases hK : K = J - 1 ∨ K = J + 1
      · omega
      · rw [normCoupling_φ, mat_phiMap_eq_zero (by omega) (by omega)]
        simp
    · rw [linkWeight_eq_zero hn (not_lt.1 hJK)]
      simp

private theorem dsubst_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    dsubst (M + N) = dsubst M + dsubst N :=
  MvPolynomial.derivation_ext fun i ↦ by simp [linX, add_smul, Finset.sum_add_distrib]

private theorem drep_add (k : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    drep k (M + N) = drep k M + drep k N := by
  rw [drep, Matrix.transpose_add, dsubst_add, Derivation.coe_add_linearMap, mat_add, drep, drep]

theorem leftOp_add_smul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    leftOp n (M + c • N) = leftOp n M + c • leftOp n N := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  by_cases h : J ≤ n <;> simp [leftOp, h, drep_add, drep_smul, Matrix.add_mul, Matrix.neg_mul]
  try abel

theorem rightOp_add_smul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    rightOp n (M + c • N) = rightOp n M + c • rightOp n N := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  by_cases h : J ≤ n <;> simp [rightOp, h, drep_add, drep_smul, Matrix.mul_add]

theorem leftOp_smul (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    leftOp n (c • M) = c • leftOp n M := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  by_cases h : J ≤ n <;> simp [leftOp, h, drep_smul]

theorem rightOp_smul (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    rightOp n (c • M) = c • rightOp n M := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  by_cases h : J ≤ n <;> simp [rightOp, h, drep_smul]

theorem leftOp_pauli (n : ℕ) (a : Fin 3) :
    leftOp n ((1 / 2 : ℂ) • SpinCover.pauli a) = leftGen n a := by
  rw [leftOp, leftGen]
  congr 1
  funext J
  simp only [cutGen, Nat.cast_le, spinGen]

theorem rightOp_pauli (n : ℕ) (a : Fin 3) :
    rightOp n ((1 / 2 : ℂ) • SpinCover.pauli a) = rightGen n a := by
  rw [rightOp, rightGen]
  congr 1
  funext J
  simp only [cutGen, Nat.cast_le, spinGen]

private theorem matrices :
    leftMatrix 0 0 = (1 / 2 : ℂ) • SpinCover.pauli 0 +
        (-Complex.I) • (1 / 2 : ℂ) • SpinCover.pauli 1 ∧
      leftMatrix 1 1 = (-1 : ℂ) • ((1 / 2 : ℂ) • SpinCover.pauli 0 +
        Complex.I • (1 / 2 : ℂ) • SpinCover.pauli 1) ∧
      leftMatrix 1 0 = (-1 : ℂ) • (1 / 2 : ℂ) • SpinCover.pauli 2 ∧
      rightMatrix 0 0 = (1 / 2 : ℂ) • SpinCover.pauli 0 +
        Complex.I • (1 / 2 : ℂ) • SpinCover.pauli 1 ∧
      rightMatrix 1 1 = (-1 : ℂ) • ((1 / 2 : ℂ) • SpinCover.pauli 0 +
        (-Complex.I) • (1 / 2 : ℂ) • SpinCover.pauli 1) ∧
      rightMatrix 0 1 = (-1 : ℂ) • (1 / 2 : ℂ) • SpinCover.pauli 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [leftMatrix, rightMatrix, eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero,
        eps_apply_one_one] <;> ring_nf <;> simp <;> norm_num

private theorem entries_symmetric {n : ℕ} (hn : 0 < n) :
    Entries ((√(n * (n + 3)) : ℝ) : ℂ) (fun a ↦ leftGen n a) (fun a ↦ rightGen n a)
      (symmetricCoupling hD n).U := by
  have hs : ((√(n * (n + 3)) : ℝ) : ℂ) * ((√(n * (n + 3)) : ℝ) : ℂ) =
      ((n * (n + 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := matrices
  have m7 := (rightMatrix_comm 1 0).trans m6
  have h := commutator_symmetricCoupling_U hD hn
  constructor <;> rw [hs, h] <;>
    simp only [m1, m2, m3, m4, m5, m6, m7, leftOp_smul, rightOp_smul, leftOp_add_smul,
      rightOp_add_smul, eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero,
      eps_apply_one_one] <;>
    simp only [← leftOp_pauli, ← rightOp_pauli, leftOp_smul, rightOp_smul] <;>
    module

private theorem covariant_symmetric {n : ℕ} (hn : 0 < n) :
    Covariant (fun a ↦ leftGen n a) (fun a ↦ rightGen n a) (symmetricCoupling hD n).U := by
  have hS : ∀ J K : ℕ, (J ≤ n ∧ K ≤ n) → (J : ℕ∞) ≤ n ∧ (K : ℕ∞) ≤ n := fun J K h ↦
    ⟨Nat.cast_le.2 h.1, Nat.cast_le.2 h.2⟩
  constructor <;> intro a m m'
  · simp only [symmetricCoupling_U_eq_restrict hD hn, ← spinGen_one]
    exact leftGen_comm_U_restrict hD n a _ _ hS m m'
  · simp only [symmetricCoupling_U_eq_restrict hD hn, ← spinGen_one]
    exact rightGen_comm_U_restrict hD n a _ _ hS m m'

/-- The link operator `U⁰ = √(n (n + 3)) (U_{00} + U_{11}) / 2` of the symmetric family. -/
def symmetricU0 (n : ℕ) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  ((√(n * (n + 3)) : ℝ) / 2 : ℂ) •
    ((symmetricCoupling hD n).U 0 0 + (symmetricCoupling hD n).U 1 1)

/-- The link operators `U^a` of the symmetric family, with
`√(n (n + 3)) U = U⁰ 1 + i ∑_a U^a τ^a` (`LGT.QuantumLinkSU2.symmetricCoupling_eq`). -/
def symmetricU (n : ℕ) : Fin 3 → Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  ![((√(n * (n + 3)) : ℝ) / 2 : ℂ) • (-Complex.I) •
      ((symmetricCoupling hD n).U 0 1 + (symmetricCoupling hD n).U 1 0),
    ((√(n * (n + 3)) : ℝ) / 2 : ℂ) •
      ((symmetricCoupling hD n).U 0 1 - (symmetricCoupling hD n).U 1 0),
    ((√(n * (n + 3)) : ℝ) / 2 : ℂ) • (-Complex.I) •
      ((symmetricCoupling hD n).U 0 0 - (symmetricCoupling hD n).U 1 1)]

/-- The link matrix of the source, `U = U⁰ 1 + i ∑_a U^a τ^a`, is `√(n (n + 3))` times the matrix of
the link operators of the symmetric family. -/
theorem symmetricCoupling_eq (n : ℕ) (m m' : Fin 2) :
    ((√(n * (n + 3)) : ℝ) : ℂ) • (symmetricCoupling hD n).U m m' =
      (if m = m' then symmetricU0 hD n else 0) +
        Complex.I • ∑ a, SpinCover.pauli a m m' • symmetricU hD n a := by
  fin_cases m <;> fin_cases m' <;>
  · simp only [symmetricU0, symmetricU, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, SpinCover.pauli_zero, SpinCover.pauli_one,
      SpinCover.pauli_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ite_true, ite_false]
    scalars

/-- **The symmetric family satisfies the relations of the `SO(5)` link algebra**, with the electric
operators of the spins `2j ≤ n` and the link operators multiplied by `√(n (n + 3))`. -/
theorem hasLinkRelations_symmetric {n : ℕ} (hn : 0 < n) :
    HasLinkRelations (fun a ↦ leftGen n a) (fun a ↦ rightGen n a) (symmetricU hD n)
      (symmetricU0 hD n) := by
  have h1 := entries_symmetric hD hn
  have h2 := covariant_symmetric hD hn
  exact ⟨leftGen_mul_sub n, rightGen_mul_sub n, fun a b ↦ commute_leftGen_rightGen n n a b,
    h2.left_zero, h2.right_zero, h2.left_same, h2.left_next, h2.left_prev, h2.right_same,
    h2.right_next, h2.right_prev, h1.zero_same, h1.same_next⟩

/-- In the symmetric family the electric energies of the two ends are equal. -/
theorem casimir_symmetric_eq (n : ℕ) :
    ∑ a, leftGen n a * leftGen n a = ∑ a, rightGen n a * rightGen n a :=
  sum_leftGen_mul_self_eq n

/-! ### Symmetric operators -/

private theorem isAdjoint_entry (n : ℕ) (m m' : Fin 2) :
    IsAdjoint linkBasis ((symmetricCoupling hD n).U m m')
      (∑ j, ∑ l, (eps m j * eps m' l) • (symmetricCoupling hD n).U j l) := by
  have h := isAdjoint_symmetricCoupling_U hD n m m'
  have e : (symmetricCoupling hD n).Urev m' m =
      ∑ j, ∑ l, (eps m j * eps m' l) • (symmetricCoupling hD n).U j l := by
    refine linkBasis.ext fun k ↦ linkBasis.repr.injective (Finsupp.ext fun j ↦ ?_)
    rw [repr_symmetricCoupling_Urev, normCoupling_Urev]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, repr_symmetricCoupling_U, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rwa [e] at h

private theorem adjoints (n : ℕ) :
    IsAdjoint linkBasis ((symmetricCoupling hD n).U 0 0) ((symmetricCoupling hD n).U 1 1) ∧
      IsAdjoint linkBasis ((symmetricCoupling hD n).U 0 1)
        ((-1 : ℂ) • (symmetricCoupling hD n).U 1 0) := by
  have h1 := isAdjoint_entry hD n 0 0
  have h2 := isAdjoint_entry hD n 0 1
  simp only [Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero,
    eps_apply_one_one, mul_zero, zero_mul, zero_smul, zero_add, add_zero, mul_one, one_smul,
    one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- `U⁰` is symmetric. -/
theorem isAdjoint_symmetricU0 (n : ℕ) :
    IsAdjoint linkBasis (symmetricU0 hD n) (symmetricU0 hD n) := by
  have h := (((adjoints hD n).1.add (adjoints hD n).1.symm)).smul
    ((√(n * (n + 3)) : ℝ) / 2 : ℂ)
  have hs : star ((√(n * (n + 3)) : ℝ) / 2 : ℂ) = ((√(n * (n + 3)) : ℝ) / 2 : ℂ) := by simp
  rw [hs, add_comm ((symmetricCoupling hD n).U 1 1)] at h
  exact h

/-- The operators `U^a` are symmetric. -/
theorem isAdjoint_symmetricU (n : ℕ) (a : Fin 3) :
    IsAdjoint linkBasis (symmetricU hD n a) (symmetricU hD n a) := by
  obtain ⟨h1, h2⟩ := adjoints hD n
  have h3 : IsAdjoint linkBasis ((-1 : ℂ) • (symmetricCoupling hD n).U 1 0)
    ((symmetricCoupling hD n).U 0 1) := h2.symm
  have hs : star ((√(n * (n + 3)) : ℝ) / 2 : ℂ) = ((√(n * (n + 3)) : ℝ) / 2 : ℂ) := by simp
  have hI : star (-Complex.I) = Complex.I := by simp
  fin_cases a
  · have h := ((h2.add (h3.smul (-1))).smul (-Complex.I)).smul ((√(n * (n + 3)) : ℝ) / 2 : ℂ)
    rw [hs, hI] at h
    convert h using 1
    · change _ • _ • _ = _; simp
    · change _ • (-Complex.I) • ((symmetricCoupling hD n).U 0 1 +
        (symmetricCoupling hD n).U 1 0) = _
      simp; module
  · have h := (h2.add h3).smul ((√(n * (n + 3)) : ℝ) / 2 : ℂ)
    rw [hs] at h
    convert h using 1
    · change _ • _ = _; simp [sub_eq_add_neg]
    · change _ • ((symmetricCoupling hD n).U 0 1 - (symmetricCoupling hD n).U 1 0) = _
      module
  · have h := ((h1.add (h1.symm.smul (-1))).smul (-Complex.I)).smul
      ((√(n * (n + 3)) : ℝ) / 2 : ℂ)
    rw [hs, hI] at h
    convert h using 1
    · change _ • _ • _ = _; simp [sub_eq_add_neg]
    · change _ • (-Complex.I) • ((symmetricCoupling hD n).U 0 0 -
        (symmetricCoupling hD n).U 1 1) = _
      simp; module

private theorem isAdjoint_commutator {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A B C : Module.End ℂ M} (hA : IsAdjoint b A A)
    (hB : IsAdjoint b B B) (h : A * B - B * A = Complex.I • C) : IsAdjoint b C C := by
  have h1 : C = (-Complex.I) • (A * B + (-1 : ℂ) • (B * A)) := by
    rw [neg_one_smul, ← sub_eq_add_neg, h, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h2 := ((hA.mul hB).add ((hB.mul hA).smul (-1))).smul (-Complex.I)
  rw [← h1] at h2
  convert h2 using 1
  rw [h1]
  simp
  module

include hD in
/-- The electric operators of both ends are symmetric. -/
theorem isAdjoint_electric_symmetric {n : ℕ} (hn : 0 < n) (a : Fin 3) :
    IsAdjoint linkBasis (leftGen n a) (leftGen n a) ∧
      IsAdjoint linkBasis (rightGen n a) (rightGen n a) := by
  have h := hasLinkRelations_symmetric hD hn
  have h1 := isAdjoint_commutator (isAdjoint_symmetricU0 hD n) (isAdjoint_symmetricU hD n a)
    (h.zero_same a)
  have h2 := isAdjoint_commutator (isAdjoint_symmetricU hD n (a + 1))
    (isAdjoint_symmetricU hD n (a + 1 + 1)) (h.same_next (a + 1))
  have e : ∀ c : Fin 3, c + 1 + 2 = c := by decide
  rw [e a] at h2
  constructor
  · have h3 := (h2.add (h1.smul (-1))).smul (1 / 2)
    convert h3 using 1 <;> simp <;> module
  · have h3 := (h2.add h1).smul (1 / 2)
    convert h3 using 1 <;> simp <;> module

end Symmetric

end LGT.QuantumLinkSU2
