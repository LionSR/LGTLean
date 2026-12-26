/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpecialUnitaryGap
import Mathlib.GroupTheory.Perm.Fin

/-!
# Minors with arbitrary rows and columns, and the electric energy

For tuples `I, J` of `k` indices let `M(I; J)` be the determinant of the entries `U_{I_a J_b}`, a
function on `SU(N)` (`LGT.QubitEmbedding.tupleMinor`). It is a matrix element of `⋀^k N`, or zero.
This file expands it in the first column (`LGT.QubitEmbedding.det_submatrix_cons`),

  `M(i,I; j,J) = U_{ij} M(I; J) - ∑_b U_{I_b j} M(I with i in place of I_b; J)`,

computes the electric fields of it (`LGT.QubitEmbedding.leftGen_tupleMinor`) and the electric energy
of a product (`LGT.QubitEmbedding.energy_coeff_mul_tupleMinor`): with a constant `c`,

  `E² (U_{ij} M(I; J)) = c U_{ij} M(I; J) - 2 M(i,I; j,J)`

for the energy `E² = ∑_{pq} E_{pq} E_{qp}` of the traceless matrix units. Hence `M(I; J)` is an
eigenfunction of the electric energy, with an eigenvalue that depends on `k` only
(`LGT.QubitEmbedding.energy_tupleMinor`).
-/

open Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

open RepFunctions

/-- **Expansion of a determinant in the first column**, with the rows exchanged rather than
cycled. -/
theorem det_submatrix_cons {R m n : Type*} [CommRing R] {k : ℕ} (A : Matrix m n R) (i : m)
    (I : Fin k → m) (j : n) (J : Fin k → n) :
    (A.submatrix (Fin.cons i I : Fin (k + 1) → m) (Fin.cons j J : Fin (k + 1) → n)).det =
      A i j * (A.submatrix I J).det -
        ∑ b, A (I b) j * (A.submatrix (Function.update I b i) J).det := by
  rw [det_apply, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp [mul_smul_comm]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [det_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have h : ∀ a : Fin k, (Fin.cons i I : Fin (k + 1) → m)
        (Equiv.Perm.decomposeFin.symm (b.succ, τ) a.succ) = Function.update I b i (τ a) :=
      fun a ↦ by
        rw [Equiv.Perm.decomposeFin_symm_apply_succ]
        by_cases hb : τ a = b
        · rw [hb, Equiv.swap_apply_right, Fin.cons_zero, Function.update_self]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using hb),
            Fin.cons_succ, Function.update_of_ne hb]
    rw [Fin.prod_univ_succ]
    simp only [submatrix_apply, h, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero,
      Fin.cons_succ, Equiv.Perm.decomposeFin.symm_sign, Fin.succ_ne_zero, ite_false, neg_mul,
      one_mul, mul_smul_comm]
    rw [Units.neg_smul]

variable {N k : ℕ}

/-- The defining representation of `SU(N)`. -/
local notation "𝐃" => specialUnitaryHom (Fin N)

/-- **The minor `M(I; J)`** of the group element with the rows `I` and the columns `J`, for
arbitrary tuples of indices. -/
def tupleMinor (I J : Fin k → Fin N) : Space 𝐃 :=
  ((Matrix.of (coeff 𝐃)).submatrix I J).det

theorem tupleMinor_cons (i j : Fin N) (I J : Fin k → Fin N) :
    tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N) (Fin.cons j J : Fin (k + 1) → Fin N) =
      coeff 𝐃 i j * tupleMinor I J -
        ∑ b, coeff 𝐃 (I b) j * tupleMinor (Function.update I b i) J :=
  det_submatrix_cons _ i I j J

/-- Exchanging two rows changes the sign. -/
theorem tupleMinor_swap (I J : Fin k → Fin N) {a b : Fin k} (hab : a ≠ b) :
    tupleMinor (I ∘ Equiv.swap a b) J = -tupleMinor I J := by
  have h := det_permute (Equiv.swap a b) ((Matrix.of (coeff 𝐃)).submatrix I J)
  rw [Equiv.Perm.sign_swap hab] at h
  simpa [tupleMinor] using h

/-- Simultaneous permutations of the rows and columns do not change the minor. -/
theorem tupleMinor_comp (I J : Fin k → Fin N) (e : Equiv.Perm (Fin k)) :
    tupleMinor (I ∘ e) (J ∘ e) = tupleMinor I J :=
  det_submatrix_equiv_self e ((Matrix.of (coeff 𝐃)).submatrix I J)

/-! ### The electric fields -/

private theorem leftGen_prod (X : lieAlgebra 𝐃) (I J : Fin k → Fin N) :
    leftGen 𝐃 X (∏ a, coeff 𝐃 (I a) (J a)) =
      -∑ a, ∑ c, X.val (I a) c • ∏ b, coeff 𝐃 (Function.update I a c b) (J b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, leftGen_mul, ih (fun a ↦ I a.succ) (fun a ↦ J a.succ), leftGen_coeff,
      Fin.sum_univ_succ, neg_add_rev, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero a).symm, mul_smul_comm]
      congr 3 with b
      simp [Function.update_apply]
    · congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fin.prod_univ_succ, Function.update_self, mul_smul_comm, mul_comm]
      rfl

/-- **The electric field of a minor** replaces one row at a time. -/
theorem leftGen_tupleMinor (X : lieAlgebra 𝐃) (I J : Fin k → Fin N) :
    leftGen 𝐃 X (tupleMinor I J) =
      -∑ a, ∑ c, X.val (I a) c • tupleMinor (Function.update I a c) J := by
  have h : ∀ I : Fin k → Fin N, tupleMinor I J =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ a, coeff 𝐃 (I a) (J (σ a)) := by
    intro I
    rw [tupleMinor, ← det_transpose, det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Int.cast_smul_eq_zsmul]
    rfl
  rw [h, map_sum]
  simp only [map_smul, leftGen_prod X I, h, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦ smul_comm _ _ _

/-! ### The electric energy -/

variable (N) in
/-- The electric energy `∑_{pq} E_{pq} E_{qp}` in terms of the traceless matrix units, twice the
energy `∑_a (E^a)²`. -/
def energy : Module.End ℂ (Space 𝐃) :=
  ∑ p, ∑ q, leftGen 𝐃 (tracelessUnit p q) * leftGen 𝐃 (tracelessUnit q p)

theorem energy_apply (f : Space 𝐃) : energy N f =
    ∑ p, ∑ q, leftGen 𝐃 (tracelessUnit p q) (leftGen 𝐃 (tracelessUnit q p) f) := by
  simp only [energy, LinearMap.sum_apply, mul_apply_eq_comp]

/-- The energy of a product. -/
theorem energy_mul (f h : Space 𝐃) : energy N (f * h) = energy N f * h + f * energy N h +
    (2 : ℂ) • ∑ p, ∑ q, leftGen 𝐃 (tracelessUnit p q) f * leftGen 𝐃 (tracelessUnit q p) h := by
  have h1 : ∑ p, ∑ q, leftGen 𝐃 (tracelessUnit q p) f * leftGen 𝐃 (tracelessUnit p q) h =
      ∑ p, ∑ q, leftGen 𝐃 (tracelessUnit p q) f * leftGen 𝐃 (tracelessUnit q p) h :=
    Finset.sum_comm
  simp only [energy_apply, leftGen_mul, map_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, two_smul]
  nth_rewrite 2 [← h1]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

theorem tracelessUnit_val (p q a c : Fin N) : (tracelessUnit p q).val a c =
    (if p = a ∧ q = c then 1 else 0) - (if p = q ∧ a = c then (N : ℂ)⁻¹ else 0) := by
  simp only [tracelessUnit, Matrix.sub_apply, Matrix.single_apply, Matrix.smul_apply,
    Matrix.one_apply, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  by_cases h : p = q <;> by_cases h' : a = c <;> simp [h, h']

theorem leftGen_tracelessUnit_tupleMinor (p q : Fin N) (I J : Fin k → Fin N) :
    leftGen 𝐃 (tracelessUnit p q) (tupleMinor I J) =
      (if p = q then (k * (N : ℂ)⁻¹) else 0) • tupleMinor I J -
        ∑ a, if p = I a then tupleMinor (Function.update I a q) J else 0 := by
  rw [leftGen_tupleMinor]
  have h : ∀ a, ∑ c, (tracelessUnit p q).val (I a) c • tupleMinor (Function.update I a c) J =
      (if p = I a then tupleMinor (Function.update I a q) J else 0) -
        (if p = q then (N : ℂ)⁻¹ else 0) • tupleMinor I J := by
    intro a
    simp only [tracelessUnit_val, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul]
    congr 1
    · by_cases hp : p = I a <;> simp [hp]
    · by_cases hp : p = q <;> simp [hp]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  by_cases hp : p = q
  · simp only [hp, ite_true, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    abel
  · simp [hp]

theorem leftGen_tracelessUnit_coeff (p q i j : Fin N) :
    leftGen 𝐃 (tracelessUnit p q) (coeff 𝐃 i j) =
      (if p = q then (N : ℂ)⁻¹ else 0) • coeff 𝐃 i j - if p = i then coeff 𝐃 q j else 0 := by
  have h : ∑ c, (tracelessUnit p q).val i c • coeff 𝐃 c j =
      (if p = i then coeff 𝐃 q j else 0) - (if p = q then (N : ℂ)⁻¹ else 0) • coeff 𝐃 i j := by
    simp only [tracelessUnit_val, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul]
    congr 1
    · by_cases hp : p = i <;> simp only [hp, true_and, false_and, ite_true, ite_false,
        Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero]
    · by_cases hp : p = q <;> simp only [hp, true_and, false_and, ite_true, ite_false,
        Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero]
  rw [leftGen_coeff, h]
  abel

/-- **The mixed term** of the energy of `U_{ij} M(I; J)`. -/
theorem sum_leftGen_coeff_mul_tupleMinor (hN : N ≠ 0) (i j : Fin N) (I J : Fin k → Fin N) :
    ∑ p, ∑ q, leftGen 𝐃 (tracelessUnit p q) (coeff 𝐃 i j) *
        leftGen 𝐃 (tracelessUnit q p) (tupleMinor I J) =
      (1 - k * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) -
        tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N) (Fin.cons j J : Fin (k + 1) → Fin N) := by
  simp only [leftGen_tracelessUnit_coeff, leftGen_tracelessUnit_tupleMinor]
  have h : ∀ p q, ((if p = q then (N : ℂ)⁻¹ else 0) • coeff 𝐃 i j -
      if p = i then coeff 𝐃 q j else 0) *
      ((if q = p then (k * (N : ℂ)⁻¹) else 0) • tupleMinor I J -
        ∑ a, if q = I a then tupleMinor (Function.update I a p) J else 0) =
      (if p = q then (k * (N : ℂ)⁻¹ * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) else 0) -
      (∑ a, if p = q then if q = I a then
        (N : ℂ)⁻¹ • (coeff 𝐃 i j * tupleMinor (Function.update I a p) J) else 0 else 0) -
      (if q = p then if p = i then
        (k * (N : ℂ)⁻¹) • (coeff 𝐃 q j * tupleMinor I J) else 0 else 0) +
      ∑ a, if q = I a then if p = i then
        coeff 𝐃 q j * tupleMinor (Function.update I a p) J else 0 else 0 := by
    intro p q
    rw [sub_mul, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have e1 : ((if p = q then (N : ℂ)⁻¹ else 0) • coeff 𝐃 i j) *
        ((if q = p then (k * (N : ℂ)⁻¹) else 0) • tupleMinor I J) =
        if p = q then (k * (N : ℂ)⁻¹ * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) else 0 := by
      by_cases hp : p = q
      · simp only [hp, ite_true, smul_mul_smul_comm]
        congr 1
        ring
      · simp [hp]
    have e2 : ∀ a, ((if p = q then (N : ℂ)⁻¹ else 0) • coeff 𝐃 i j) *
        (if q = I a then tupleMinor (Function.update I a p) J else 0) =
        if p = q then if q = I a then
          (N : ℂ)⁻¹ • (coeff 𝐃 i j * tupleMinor (Function.update I a p) J) else 0 else 0 := by
      intro a
      split_ifs <;> simp
    have e3 : (if p = i then coeff 𝐃 q j else 0) *
        ((if q = p then (k * (N : ℂ)⁻¹) else 0) • tupleMinor I J) =
        if q = p then if p = i then
          (k * (N : ℂ)⁻¹) • (coeff 𝐃 q j * tupleMinor I J) else 0 else 0 := by
      split_ifs <;> simp
    have e4 : ∀ a, (if p = i then coeff 𝐃 q j else 0) *
        (if q = I a then tupleMinor (Function.update I a p) J else 0) =
        if q = I a then if p = i then
          coeff 𝐃 q j * tupleMinor (Function.update I a p) J else 0 else 0 := by
      intro a
      split_ifs <;> simp
    simp only [e1, e2, e3, e4]
    abel
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ p : Fin N, ∑ q, (if p = q then
      (k * (N : ℂ)⁻¹ * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) else 0) =
      (k * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    field_simp
  have s2 : ∑ p : Fin N, ∑ q, ∑ a, (if p = q then if q = I a then
      (N : ℂ)⁻¹ • (coeff 𝐃 i j * tupleMinor (Function.update I a p) J) else 0 else 0) =
      (k * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) := by
    have : ∀ p : Fin N, ∑ q, ∑ a, (if p = q then if q = I a then
        (N : ℂ)⁻¹ • (coeff 𝐃 i j * tupleMinor (Function.update I a p) J) else 0 else 0) =
        ∑ a, if p = I a then
          (N : ℂ)⁻¹ • (coeff 𝐃 i j * tupleMinor (Function.update I a p) J) else 0 := fun p ↦ by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.update_eq_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have s3 : ∑ p : Fin N, ∑ q, (if q = p then if p = i then
      (k * (N : ℂ)⁻¹) • (coeff 𝐃 q j * tupleMinor I J) else 0 else 0) =
      (k * (N : ℂ)⁻¹) • (coeff 𝐃 i j * tupleMinor I J) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have s4 : ∑ p : Fin N, ∑ q, ∑ a, (if q = I a then if p = i then
      coeff 𝐃 q j * tupleMinor (Function.update I a p) J else 0 else 0) =
      ∑ a, coeff 𝐃 (I a) j * tupleMinor (Function.update I a i) J := by
    have : ∀ p : Fin N, ∑ q, ∑ a, (if q = I a then if p = i then
        coeff 𝐃 q j * tupleMinor (Function.update I a p) J else 0 else 0) =
        ∑ a, if p = i then coeff 𝐃 (I a) j * tupleMinor (Function.update I a p) J else 0 :=
      fun p ↦ by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [s1, s2, s3, s4, tupleMinor_cons]
  module

/-- The energy of a matrix entry. -/
theorem energy_coeff (i j : Fin N) :
    energy N (coeff 𝐃 i j) = (N - (N : ℂ)⁻¹) • coeff 𝐃 i j := by
  have h : ∀ p q, leftGen 𝐃 (tracelessUnit p q) (leftGen 𝐃 (tracelessUnit q p) (coeff 𝐃 i j)) =
      (if q = p then (N : ℂ)⁻¹ • leftGen 𝐃 (tracelessUnit p q) (coeff 𝐃 i j) else 0) -
        if q = i then leftGen 𝐃 (tracelessUnit p q) (coeff 𝐃 p j) else 0 := by
    intro p q
    rw [leftGen_tracelessUnit_coeff q p, map_sub, map_smul]
    split_ifs <;> simp
  have h0 : ∑ p, leftGen 𝐃 (tracelessUnit p p) (coeff 𝐃 i j) = 0 := by
    rw [← LinearMap.sum_apply, sum_leftGen_tracelessUnit, LinearMap.zero_apply]
  have h1 : ∀ p, ∑ q, leftGen 𝐃 (tracelessUnit p q) (leftGen 𝐃 (tracelessUnit q p)
      (coeff 𝐃 i j)) = (N : ℂ)⁻¹ • leftGen 𝐃 (tracelessUnit p p) (coeff 𝐃 i j) -
        ((if p = i then (N : ℂ)⁻¹ • coeff 𝐃 p j else 0) - coeff 𝐃 i j) := by
    intro p
    rw [Finset.sum_congr rfl fun q _ ↦ h p q, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
      leftGen_tracelessUnit_coeff p i p j, ite_eq_left rfl, ite_smul, zero_smul]
  rw [energy_apply, Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_sub_distrib,
    ← Finset.smul_sum, h0, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- The eigenvalue of the energy on `⋀^k N`, by recursion in `k`. -/
def level (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => level N k + (N - (N : ℝ)⁻¹) + 2 * (1 - k * (N : ℝ)⁻¹) - 2 * (k + 1)

theorem energy_tupleMinor_aux (hN : N ≠ 0) {I J : Fin k → Fin N}
    (h : energy N (tupleMinor I J) = (level N k : ℂ) • tupleMinor I J) (i j : Fin N) :
    energy N (coeff 𝐃 i j * tupleMinor I J) =
      ((level N (k + 1) + 2 * (k + 1) : ℝ) : ℂ) • (coeff 𝐃 i j * tupleMinor I J) -
        (2 : ℂ) • tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N)
          (Fin.cons j J : Fin (k + 1) → Fin N) := by
  rw [energy_mul, energy_coeff, h, sum_leftGen_coeff_mul_tupleMinor hN, level, smul_mul_assoc,
    mul_smul_comm]
  push_cast
  module

/-- **`M(I; J)` is an eigenfunction of the electric energy**, with an eigenvalue that depends on the
size only. -/
theorem energy_tupleMinor (hN : N ≠ 0) (I J : Fin k → Fin N) :
    energy N (tupleMinor I J) = (level N k : ℂ) • tupleMinor I J := by
  induction k with
  | zero =>
    have h : tupleMinor I J = 1 := det_isEmpty
    rw [h, energy_apply, level]
    simp
  | succ k ih =>
    obtain ⟨i, I, rfl⟩ : ∃ i I', I = (Fin.cons i I' : Fin (k + 1) → Fin N) :=
      ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    obtain ⟨j, J, rfl⟩ : ∃ j J', J = (Fin.cons j J' : Fin (k + 1) → Fin N) :=
      ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
    have hs : ∀ b, tupleMinor (Fin.cons (I b) (Function.update I b i) : Fin (k + 1) → Fin N)
        (Fin.cons j J : Fin (k + 1) → Fin N) = -tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N)
          (Fin.cons j J : Fin (k + 1) → Fin N) := by
      intro b
      rw [← tupleMinor_swap _ _ (Fin.succ_ne_zero b).symm]
      congr 1
      funext a
      refine Fin.cases ?_ (fun a ↦ ?_) a
      · simp
      · by_cases hab : a = b
        · subst hab
          simp
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (by simpa using hab), Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hab]
    conv_lhs => rw [tupleMinor_cons]
    rw [map_sub, map_sum, energy_tupleMinor_aux hN (ih I J)]
    simp only [energy_tupleMinor_aux hN (ih _ J), hs, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
    have h := tupleMinor_cons i j I J
    set M := tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N) (Fin.cons j J : Fin (k + 1) → Fin N)
    rw [← Nat.cast_smul_eq_nsmul ℂ, eq_add_of_sub_eq h.symm]
    push_cast
    module

/-- **The energy of the product of an entry and a minor.** -/
theorem energy_coeff_mul_tupleMinor (hN : N ≠ 0) (i j : Fin N) (I J : Fin k → Fin N) :
    energy N (coeff 𝐃 i j * tupleMinor I J) =
      ((level N (k + 1) + 2 * (k + 1) : ℝ) : ℂ) • (coeff 𝐃 i j * tupleMinor I J) -
        (2 : ℂ) • tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N)
          (Fin.cons j J : Fin (k + 1) → Fin N) :=
  energy_tupleMinor_aux hN (energy_tupleMinor hN I J) i j

end QubitEmbedding

end LGT

end
