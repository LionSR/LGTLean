/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.Exponential.ProductFormula

/-!
# Reflection positivity of traces with matrix exponentials

Let a finite system consist of two halves with the same states `X`, exchanged by a reflection. An
operator `B` on the left half is reflected to the complex conjugate matrix `B̄` on the right half. A
matrix `M` on the two halves is **reflection positive** (`LGT.IsReflectionPositive`) if it is a sum
of matrices `B ⊗ B̄` (`LGT.isReflectionPositive_iff_exists`); equivalently, if the matrix
`M_{(i,j),(k,l)}` is positive semidefinite in the indices `(i,k)`, `(j,l)`. Such matrices are
closed under sums, products and limits, and their traces are nonnegative.

**The theorem** (`LGT.IsReflectionPositive.exp_add`). For every matrix `A` and every reflection
positive `K`, `exp (A ⊗ 1 + 1 ⊗ Ā + K)` is reflection positive. So for a Hamiltonian
`H = H_L ⊗ 1 + 1 ⊗ H̄_L - K`

`tr (e^{-βH} (B ⊗ B̄)) ≥ 0` for every matrix `B` and `β ≥ 0`

(`LGT.IsReflectionPositive.trace_exp_mul_nonneg`).

**Fermions** (`LGT.IsReflectionPositive.trace_exp_fermion_nonneg`). Let `F = F*`, `F² = 1` be the
parity of the left half. An odd operator `A` on the left times its reflection is `A F ⊗ Ā` in the
Jordan–Wigner representation in which the left half comes first. The couplings `± i A F ⊗ Ā`, all
with the same sign, are allowed for odd `A`, if `H_L` and the operators in `K` and the observable
are even. The reason is that a unitary operator on the right half maps `± i A F ⊗ Ā` to
`A F ⊗ (A F)‾` and does not change the even operators.

These are the arguments of Dyson, Lieb and Simon for spins and of Jaffe and Pedrocchi,
arXiv:1305.1792, for Majorana operators; here the trace is taken over finitely many states, and the
operators of one half are arbitrary matrices. The file mentions no gauge theory and belongs in
QICLean.
-/

open Matrix Filter Topology NormedSpace
open scoped Kronecker ComplexOrder ComplexConjugate Matrix.Norms.Operator

noncomputable section

namespace LGT

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The complex conjugate of a matrix: the reflection of an operator. -/
def conjMatrix (A : Matrix X X ℂ) : Matrix X X ℂ := A.map star

omit [Fintype X] [DecidableEq X] in
@[simp]
theorem conjMatrix_apply (A : Matrix X X ℂ) (i j : X) : conjMatrix A i j = star (A i j) := rfl

omit [DecidableEq X] in
theorem conjMatrix_mul (A B : Matrix X X ℂ) :
    conjMatrix (A * B) = conjMatrix A * conjMatrix B := by
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype X] in
theorem conjMatrix_one : conjMatrix (1 : Matrix X X ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

omit [Fintype X] [DecidableEq X] in
/-- **Reflection positive matrices** on two halves with the states `X`: `M_{(i,j),(k,l)}` is
positive semidefinite in the indices `(i,k)` and `(j,l)`. -/
def IsReflectionPositive (M : Matrix (X × X) (X × X) ℂ) : Prop :=
  (Matrix.of fun p q : X × X ↦ M (p.1, q.1) (p.2, q.2)).PosSemidef

namespace IsReflectionPositive

variable {M N K : Matrix (X × X) (X × X) ℂ}

omit [Fintype X] [DecidableEq X] in
theorem zero : IsReflectionPositive (0 : Matrix (X × X) (X × X) ℂ) :=
  (PosSemidef.zero : (0 : Matrix (X × X) (X × X) ℂ).PosSemidef)

omit [Fintype X] [DecidableEq X] in
theorem add (hM : IsReflectionPositive M) (hN : IsReflectionPositive N) :
    IsReflectionPositive (M + N) :=
  PosSemidef.add hM hN

omit [Fintype X] [DecidableEq X] in
theorem sum {ι : Type*} (s : Finset ι) {M : ι → Matrix (X × X) (X × X) ℂ}
    (h : ∀ i ∈ s, IsReflectionPositive (M i)) : IsReflectionPositive (∑ i ∈ s, M i) :=
  Finset.sum_induction _ IsReflectionPositive (fun _ _ ↦ add) zero h

omit [Fintype X] [DecidableEq X] in
theorem smul (hM : IsReflectionPositive M) {c : ℝ} (hc : 0 ≤ c) :
    IsReflectionPositive ((c : ℂ) • M) :=
  PosSemidef.smul hM (Complex.zero_le_real.2 hc)

omit [Fintype X] [DecidableEq X] in
/-- An operator times its reflection. -/
theorem kronecker (B : Matrix X X ℂ) : IsReflectionPositive (B ⊗ₖ conjMatrix B) := by
  have h : (Matrix.of fun p q : X × X ↦ (B ⊗ₖ conjMatrix B) (p.1, q.1) (p.2, q.2)) =
      vecMulVec (fun p : X × X ↦ B p.1 p.2) (star fun p : X × X ↦ B p.1 p.2) := by
    ext p q
    rfl
  rw [IsReflectionPositive, h]
  exact posSemidef_vecMulVec_self_star _

end IsReflectionPositive

omit [DecidableEq X] in
/-- **The reflection positive matrices are the sums of `B ⊗ B̄`.** -/
theorem isReflectionPositive_iff_exists {M : Matrix (X × X) (X × X) ℂ} :
    IsReflectionPositive M ↔
      ∃ (r : ℕ) (B : Fin r → Matrix X X ℂ), M = ∑ i, B i ⊗ₖ conjMatrix (B i) := by
  constructor
  · intro h
    obtain ⟨r, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 h
    refine ⟨r, fun i ↦ Matrix.of fun a b ↦ v i (a, b), ?_⟩
    ext ⟨i, j⟩ ⟨k, l⟩
    have h1 := congrFun (congrFun hv (i, k)) (j, l)
    simp only [Matrix.of_apply, Matrix.sum_apply] at h1
    rw [h1, Matrix.sum_apply]
    rfl
  · rintro ⟨r, B, rfl⟩
    exact .sum _ fun i _ ↦ .kronecker _

namespace IsReflectionPositive

variable {M N K : Matrix (X × X) (X × X) ℂ}

omit [DecidableEq X] in
/-- **Products of reflection positive matrices are reflection positive.** -/
theorem mul (hM : IsReflectionPositive M) (hN : IsReflectionPositive N) :
    IsReflectionPositive (M * N) := by
  obtain ⟨r, B, rfl⟩ := isReflectionPositive_iff_exists.1 hM
  obtain ⟨r', B', rfl⟩ := isReflectionPositive_iff_exists.1 hN
  rw [Finset.sum_mul]
  refine .sum _ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine .sum _ fun j _ ↦ ?_
  rw [← mul_kronecker_mul, ← conjMatrix_mul]
  exact .kronecker _

omit [Fintype X] in
theorem one : IsReflectionPositive (1 : Matrix (X × X) (X × X) ℂ) := by
  have h := kronecker (1 : Matrix X X ℂ)
  rwa [conjMatrix_one, one_kronecker_one] at h

theorem pow (hM : IsReflectionPositive M) : ∀ k : ℕ, IsReflectionPositive (M ^ k)
  | 0 => by rw [pow_zero]; exact one
  | k + 1 => by rw [pow_succ]; exact (pow hM k).mul hM

omit [DecidableEq X] in
/-- **The trace of a reflection positive matrix is nonnegative.** -/
theorem trace_nonneg (hM : IsReflectionPositive M) : 0 ≤ M.trace := by
  obtain ⟨r, B, rfl⟩ := isReflectionPositive_iff_exists.1 hM
  rw [trace_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h : (conjMatrix (B i)).trace = star (B i).trace := by
    simp [Matrix.trace]
  rw [trace_kronecker, h]
  exact mul_star_self_nonneg _

omit [DecidableEq X] in
theorem isClosed : IsClosed {M : Matrix (X × X) (X × X) ℂ | IsReflectionPositive M} := by
  have h : {M : Matrix (X × X) (X × X) ℂ | IsReflectionPositive M} =
      (fun M : Matrix (X × X) (X × X) ℂ ↦ (Matrix.of fun p q : X × X ↦ M (p.1, q.1) (p.2, q.2) :
        Matrix (X × X) (X × X) ℂ)) ⁻¹' {A | A.PosSemidef} := rfl
  rw [h]
  refine IsClosed.preimage ?_ ?_
  · exact continuous_matrix fun p q ↦ continuous_id.matrix_elem _ _
  · simp only [posSemidef_iff_dotProduct_mulVec, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_iInter fun x ↦ ?_)
    exact isClosed_le continuous_const (by fun_prop)

/-- The exponential of a reflection positive matrix. -/
theorem exp (hK : IsReflectionPositive K) : IsReflectionPositive (NormedSpace.exp K) := by
  have h := exp_series_hasSum_exp' (𝕂 := ℂ) K
  refine isClosed.mem_of_tendsto h (Eventually.of_forall fun s ↦ .sum _ fun k _ ↦ ?_)
  have h1 := (hK.pow k).smul (c := (k.factorial : ℝ)⁻¹) (by positivity)
  push_cast at h1
  exact h1

omit [Fintype X] [DecidableEq X] in
theorem conjMatrix_eq (A : Matrix X X ℂ) : conjMatrix A = Aᴴᵀ := rfl

/-- Operators on one half and their reflections. -/
theorem exp_kronecker (A : Matrix X X ℂ) :
    IsReflectionPositive (NormedSpace.exp (A ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A)) := by
  have h : NormedSpace.exp (conjMatrix A) = conjMatrix (NormedSpace.exp A) := by
    rw [conjMatrix_eq, conjMatrix_eq, Matrix.exp_transpose, Matrix.exp_conjTranspose]
  rw [exp_kronecker_sum, h]
  exact .kronecker _

/-- **Trotter's formula**, `(e^{x/n} e^{y/n})^n → e^{x+y}`. -/
theorem tendsto_trotter {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    [NormOneClass 𝔸] (x y : 𝔸) :
    Tendsto (fun k : ℕ ↦ (NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • x) *
      NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • y)) ^ (k + 1)) atTop
        (𝓝 (NormedSpace.exp (x + y))) := by
  set R := ‖x‖ + ‖y‖ with hR
  have hR0 : 0 ≤ R := by positivity
  set C := Real.exp R ^ 4 / 2 * ‖x * y - y * x‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ k : ℕ, ‖(NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • x) *
      NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • y)) ^ (k + 1) - NormedSpace.exp (x + y)‖ ≤
        Real.exp R * C * (1 / ((k : ℝ) + 1)) := by
    intro k
    set c : ℂ := ((k + 1 : ℕ) : ℂ)⁻¹ with hc
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcn : ‖c‖ = 1 / ((k : ℝ) + 1) := by
      rw [hc, norm_inv, Complex.norm_natCast]
      push_cast
      rw [one_div]
    have hc1 : ‖c‖ ≤ 1 := by
      rw [hcn, div_le_one hk]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx : ‖c • x‖ = ‖c‖ * ‖x‖ := norm_smul _ _
    have hy : ‖c • y‖ = ‖c‖ * ‖y‖ := norm_smul _ _
    have hbd : ∀ z : 𝔸, ‖z‖ ≤ R → ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖NormedSpace.exp (s • z)‖ ≤ Real.exp R :=
      fun z hz s hs ↦ (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.2 (by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        nlinarith [norm_nonneg z, hs.2]))
    have h1 := ProductFormula.norm_exp_mul_exp_sub_exp_add_le (x := c • x) (y := c • y)
      (M := Real.exp R)
      (hbd _ (by rw [hx]; nlinarith [norm_nonneg x, norm_nonneg y]))
      (hbd _ (by rw [hy]; nlinarith [norm_nonneg x, norm_nonneg y]))
      (hbd _ ((norm_add_le _ _).trans (by rw [hx, hy]; nlinarith [norm_nonneg x, norm_nonneg y])))
    have h2 : c • x * c • y - c • y * c • x = (c * c) • (x * y - y * x) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub]
    rw [h2, norm_smul, norm_mul] at h1
    have h3 : NormedSpace.exp (c • x + c • y) ^ (k + 1) = NormedSpace.exp (x + y) := by
      have h4 := ProductFormula.exp_smul_div_pow (n := k + 1) (Nat.succ_ne_zero k) 1 (x + y)
      rw [one_smul, one_div] at h4
      rw [← smul_add]
      exact h4
    have h5 : ‖NormedSpace.exp (c • x) * NormedSpace.exp (c • y)‖ ≤ Real.exp (‖c‖ * R) := by
      refine (norm_mul_le _ _).trans ((mul_le_mul (norm_exp_le_real_exp_norm _)
        (norm_exp_le_real_exp_norm _) (norm_nonneg _) (Real.exp_nonneg _)).trans (le_of_eq ?_))
      rw [← Real.exp_add, hx, hy, ← mul_add]
    have h6 : ‖NormedSpace.exp (c • x + c • y)‖ ≤ Real.exp (‖c‖ * R) := by
      refine (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [← smul_add, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    have h7 := ProductFormula.norm_pow_sub_pow_le h5 h6 (k + 1)
    rw [h3] at h7
    refine h7.trans ?_
    have h8 : Real.exp (‖c‖ * R) ^ (k + 1 - 1) ≤ Real.exp R := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.add_sub_cancel, hcn, ← mul_assoc,
        mul_one_div]
      have h9 : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one hk]; linarith
      nlinarith
    calc _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp R * (Real.exp R ^ 4 / 2 *
          (‖c‖ * ‖c‖ * ‖x * y - y * x‖)) := by gcongr
      _ = _ := by
          rw [hcn, hC]
          push_cast
          field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) key ?_
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.exp R * C)
  rwa [mul_zero] at h

/-- **The theorem on exponentials.** For every matrix `A` and every reflection positive `K` the
matrix `exp (A ⊗ 1 + 1 ⊗ Ā + K)` is reflection positive. -/
theorem exp_add (A : Matrix X X ℂ) (hK : IsReflectionPositive K) :
    IsReflectionPositive (NormedSpace.exp (A ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A + K)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (NormedSpace.exp _) (0 : Matrix (X × X) (X × X) ℂ)]
    exact zero
  refine isClosed.mem_of_tendsto (tendsto_trotter _ _) (Eventually.of_forall fun k ↦ ?_)
  refine ((?_ : IsReflectionPositive _).mul (?_ : IsReflectionPositive _)).pow _
  · have h : ((k + 1 : ℕ) : ℂ)⁻¹ • (A ⊗ₖ (1 : Matrix X X ℂ) + 1 ⊗ₖ conjMatrix A) =
        (((k + 1 : ℕ) : ℂ)⁻¹ • A) ⊗ₖ 1 + 1 ⊗ₖ conjMatrix (((k + 1 : ℕ) : ℂ)⁻¹ • A) := by
      have h1 : conjMatrix (((k + 1 : ℕ) : ℂ)⁻¹ • A) = ((k + 1 : ℕ) : ℂ)⁻¹ • conjMatrix A := by
        ext i j
        simp
      rw [h1, smul_add, smul_kronecker, kronecker_smul]
    rw [h]
    exact exp_kronecker _
  · have h := (hK.smul (c := ((k + 1 : ℕ) : ℝ)⁻¹) (by positivity)).exp
    push_cast at h ⊢
    exact h

/-- **Reflection positivity of a trace state.** For `H = H_L ⊗ 1 + 1 ⊗ H̄_L - K` with a reflection
positive `K`, a reflection positive `P` such as a projection, `β ≥ 0` and every matrix `B` of the
left half, `tr (e^{-βH} P (B ⊗ B̄)) ≥ 0`. -/
theorem trace_exp_mul_nonneg (H : Matrix X X ℂ) (hK : IsReflectionPositive K)
    {P : Matrix (X × X) (X × X) ℂ} (hP : IsReflectionPositive P) {β : ℝ} (hβ : 0 ≤ β)
    (B : Matrix X X ℂ) :
    0 ≤ (NormedSpace.exp ((-β : ℂ) • (H ⊗ₖ 1 + 1 ⊗ₖ conjMatrix H - K)) * P *
      (B ⊗ₖ conjMatrix B)).trace := by
  have h : (-β : ℂ) • (H ⊗ₖ (1 : Matrix X X ℂ) + 1 ⊗ₖ conjMatrix H - K) =
      ((-β : ℂ) • H) ⊗ₖ 1 + 1 ⊗ₖ conjMatrix ((-β : ℂ) • H) + (β : ℂ) • K := by
    have h1 : conjMatrix ((-β : ℂ) • H) = (-β : ℂ) • conjMatrix H := by
      ext i j
      simp
    rw [h1, smul_sub, smul_add, smul_kronecker, kronecker_smul, neg_smul (β : ℂ) K, sub_neg_eq_add]
  rw [h]
  exact ((exp_add _ (hK.smul hβ)).mul hP |>.mul (.kronecker B)).trace_nonneg

/-! ### Fermions -/

/-- **The coupling of odd operators**, `Σ_c (A_c F) ⊗ Ā_c`: the products of the odd operators `A_c`
of the left half and their reflections, in the Jordan–Wigner representation with the parity `F` of
the left half. -/
def oddCoupling {ι : Type*} [Fintype ι] (F : Matrix X X ℂ) (A : ι → Matrix X X ℂ) :
    Matrix (X × X) (X × X) ℂ :=
  ∑ c, (A c * F) ⊗ₖ conjMatrix (A c)

/-- **Reflection positivity with fermions.** Let `F`, `F² = 1`, be the parity of the left half, let
`H` and all `B_k`, `P_j` and `C` be even, let all `A_c` be odd, and let `s = ±1`. For

`-βH_{tot} = A₀ ⊗ 1 + 1 ⊗ Ā₀ + s i Σ_c (A_c F) ⊗ Ā_c + Σ_k B_k ⊗ B̄_k`, `A₀` even,

`tr (e^{-βH_{tot}} (Σ_j P_j ⊗ P̄_j) (C ⊗ C̄)) ≥ 0`. The sign `s` has to be the same for all `c`. -/
theorem trace_exp_fermion_nonneg {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    {F : Matrix X X ℂ} (hF : F * F = 1) {s : ℝ} (hs : s * s = 1) {A₀ C : Matrix X X ℂ}
    {A : ι → Matrix X X ℂ} {B : κ → Matrix X X ℂ} {P : η → Matrix X X ℂ} (h₀ : Commute F A₀)
    (hA : ∀ c, F * A c = -(A c * F)) (hB : ∀ k, Commute F (B k)) (hP : ∀ j, Commute F (P j))
    (hC : Commute F C) :
    0 ≤ (NormedSpace.exp (A₀ ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A₀ + (s * Complex.I : ℂ) • oddCoupling F A +
      ∑ k, B k ⊗ₖ conjMatrix (B k)) * (∑ j, P j ⊗ₖ conjMatrix (P j)) *
        (C ⊗ₖ conjMatrix C)).trace := by
  set G := conjMatrix F with hG
  have hGG : G * G = 1 := by rw [hG, ← conjMatrix_mul, hF, conjMatrix_one]
  have hs' : (s : ℂ) * s = 1 := by exact_mod_cast hs
  -- the unitary operator on the right half
  set V : Matrix X X ℂ := 1 + (s * Complex.I : ℂ) • G with hV
  set V' : Matrix X X ℂ := (2⁻¹ : ℂ) • (1 - (s * Complex.I : ℂ) • G) with hV'
  have hI : (s * Complex.I : ℂ) * (s * Complex.I) = -1 := by
    linear_combination (s * s : ℂ) * Complex.I_mul_I - hs'
  have hVV : V * V' = 1 := by
    rw [hV, hV', mul_smul_comm, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      smul_mul_smul_comm, hGG, hI]
    module
  have hV'V : V' * V = 1 := by
    rw [hV, hV', smul_mul_assoc, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      smul_mul_smul_comm, hGG, hI]
    module
  have heven : ∀ {B : Matrix X X ℂ}, Commute F B → V * conjMatrix B * V' = conjMatrix B := by
    intro B hB
    have h1 : G * conjMatrix B = conjMatrix B * G := by
      rw [hG, ← conjMatrix_mul, ← conjMatrix_mul, hB.eq]
    have h2 : V * conjMatrix B = conjMatrix B * V := by
      rw [hV, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1]
    rw [h2, mul_assoc, hVV, mul_one]
  have hodd : ∀ c, V * conjMatrix (A c) * V' = -(s * Complex.I : ℂ) • conjMatrix (A c * F) := by
    intro c
    have h1 : G * conjMatrix (A c) = -(conjMatrix (A c) * G) := by
      have h2 := congrArg conjMatrix (hA c)
      have h3 : conjMatrix (-(A c * F)) = -conjMatrix (A c * F) := by
        ext i j
        simp
      rwa [h3, conjMatrix_mul, conjMatrix_mul] at h2
    have h2 : V * conjMatrix (A c) = conjMatrix (A c) * (1 - (s * Complex.I : ℂ) • G) := by
      rw [hV, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, smul_neg,
        sub_eq_add_neg]
    have h4 : (1 - (s * Complex.I : ℂ) • G) * V' = -(s * Complex.I : ℂ) • G := by
      rw [hV', mul_smul_comm, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
        smul_mul_smul_comm, hGG, hI]
      module
    rw [h2, mul_assoc, h4, mul_smul_comm, conjMatrix_mul]
  -- the unitary operator on both halves
  set W : Matrix (X × X) (X × X) ℂ := 1 ⊗ₖ V with hW
  set W' : Matrix (X × X) (X × X) ℂ := 1 ⊗ₖ V' with hW'
  have hWW : W * W' = 1 := by rw [hW, hW', ← mul_kronecker_mul, one_mul, hVV, one_kronecker_one]
  have hW'W : W' * W = 1 := by
    rw [hW, hW', ← mul_kronecker_mul, one_mul, hV'V, one_kronecker_one]
  have hconj : ∀ B B' : Matrix X X ℂ, W * (B ⊗ₖ B') * W' = B ⊗ₖ (V * B' * V') := fun B B' ↦ by
    rw [hW, hW', ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  have hu : W⁻¹ = W' := Matrix.inv_eq_right_inv hWW
  have hexp : W * NormedSpace.exp (A₀ ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A₀ +
      (s * Complex.I : ℂ) • oddCoupling F A + ∑ k, B k ⊗ₖ conjMatrix (B k)) * W' =
        NormedSpace.exp (A₀ ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A₀ +
          (∑ c, (A c * F) ⊗ₖ conjMatrix (A c * F) + ∑ k, B k ⊗ₖ conjMatrix (B k))) := by
    rw [← hu, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ hWW), hu]
    congr 1
    have h1 : ∀ c, W * ((s * Complex.I : ℂ) • ((A c * F) ⊗ₖ conjMatrix (A c))) * W' =
        (A c * F) ⊗ₖ conjMatrix (A c * F) := fun c ↦ by
      rw [mul_smul_comm, smul_mul_assoc, hconj, hodd, kronecker_smul, smul_smul, mul_neg, hI,
        neg_neg, one_smul]
    have h2 : W * (1 ⊗ₖ conjMatrix A₀) * W' = 1 ⊗ₖ conjMatrix A₀ := by rw [hconj, heven h₀]
    have h3 : W * (A₀ ⊗ₖ 1) * W' = A₀ ⊗ₖ 1 := by rw [hconj, mul_one, hVV]
    have h5 : ∀ k, W * (B k ⊗ₖ conjMatrix (B k)) * W' = B k ⊗ₖ conjMatrix (B k) := fun k ↦ by
      rw [hconj, heven (hB k)]
    rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, h2, h3, oddCoupling, Finset.smul_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, add_assoc]
    simp only [h1, h5]
  have hPW : W * (∑ j, P j ⊗ₖ conjMatrix (P j)) * W' = ∑ j, P j ⊗ₖ conjMatrix (P j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hconj, heven (hP j)]
  have hCW : W * (C ⊗ₖ conjMatrix C) * W' = C ⊗ₖ conjMatrix C := by rw [hconj, heven hC]
  have hK : IsReflectionPositive (∑ c, (A c * F) ⊗ₖ conjMatrix (A c * F) +
      ∑ k, B k ⊗ₖ conjMatrix (B k)) :=
    (sum _ fun _ _ ↦ kronecker _).add (sum _ fun _ _ ↦ kronecker _)
  have hfin := (((exp_add A₀ hK).mul (sum Finset.univ fun j _ ↦ kronecker (P j))).mul
    (kronecker C)).trace_nonneg
  rw [← hexp, ← hPW, ← hCW] at hfin
  set E' := NormedSpace.exp (A₀ ⊗ₖ 1 + 1 ⊗ₖ conjMatrix A₀ +
      (s * Complex.I : ℂ) • oddCoupling F A + ∑ k, B k ⊗ₖ conjMatrix (B k))
  set Q := ∑ j, P j ⊗ₖ conjMatrix (P j)
  set O := C ⊗ₖ conjMatrix C
  have h4 : W * E' * W' * (W * Q * W') * (W * O * W') = W * (E' * Q * O * W') := by
    calc _ = W * E' * (W' * W) * Q * (W' * W) * O * W' := by simp only [mul_assoc]
      _ = _ := by rw [hW'W]; simp only [mul_one, mul_assoc]
  rwa [h4, Matrix.trace_mul_comm, mul_assoc, hW'W, mul_one] at hfin

end IsReflectionPositive

end LGT

end
