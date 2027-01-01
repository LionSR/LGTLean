/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.PairingContraction
import QICLean.Algebra.Polynomial.NewtonGirard

/-!
# Expansion of the vacuum amplitude of a contraction of pairing states

The vacuum amplitude `a(z) = ⟨Ω| ⟨σ|z t⟩⟩` of the contraction of the pairing states of `z T` and of
`S` is a polynomial in `z` (`LGT.FermionFock.amplitudePoly`) with constant term one, and
`a(z)² = det(1 + z σ† d)` for `σ = S - Sᵀ` and the virtual block `d` of `T - Tᵀ`. The square does
not determine the sign for one `z`, but it determines the polynomial. With `M = σ† d`, if
`tr M = ⋯ = tr M^{k-1} = 0`, then

`a(z) = 1 - (-1)^k tr(M^k) / (2k) z^k + O(z^{k+1})`

(`LGT.FermionFock.coeff_amplitudePoly_eq_zero`, `LGT.FermionFock.coeff_amplitudePoly`): the lowest
order of a contraction of pairing states is the sum over its shortest closed paths. This is the
expansion of a gauged Gaussian fermionic projected entangled pair state in Wilson loops.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 1543–1582, where the
expansion is used without a derivation for the corners of a plaquette.

## Main definitions

* `LGT.FermionFock.amplitudePoly` — the amplitude as a polynomial.

## Main results

* `LGT.FermionFock.eval_amplitudePoly`, `LGT.FermionFock.amplitudePoly_sq`.
* `LGT.FermionFock.coeff_amplitudePoly_eq_zero`, `LGT.FermionFock.coeff_amplitudePoly`.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

namespace FermionFock

/-- **The square root of `det(1 - X N)`**: if the traces of the powers of `N` below `k` vanish, the
coefficients of a polynomial `p` with `p² = det(1 - X N)` and `p(0) = 1` vanish below `k`, and the
next one is `-tr(N^k) / (2k)`. -/
private theorem coeff_of_sq_eq_charpolyRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℂ} {p : ℂ[X]} (h0 : p.coeff 0 = 1) (hp : p ^ 2 = N.charpolyRev) {k : ℕ}
    (hk : 0 < k) (hN : ∀ j, 0 < j → j < k → (N ^ j).trace = 0) :
    (∀ j, 0 < j → j < k → p.coeff j = 0) ∧ p.coeff k = -(N ^ k).trace / (2 * k) := by
  have hq0 : N.charpolyRev.coeff 0 = 1 := by
    rw [← hp, pow_two, mul_coeff_zero, h0, one_mul]
  -- the coefficients of the determinant
  have hq : ∀ j, 0 < j → j ≤ k → (j : ℂ) * N.charpolyRev.coeff j = -(N ^ j).trace := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hjk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [Nat.succ_eq_add_one, newton_girard_charpolyRev_coeff, Finset.sum_eq_single 0]
      · rw [hq0, one_mul, tsub_zero]
      · intro i hi hi0
        have hi' := Finset.mem_range.mp hi
        rw [hN (j + 1 - i) (by lia) (by lia), mul_zero]
      · simp
  have hq' : ∀ j, 0 < j → j < k → N.charpolyRev.coeff j = 0 := fun j h1 h2 ↦ by
    have h := hq j h1 h2.le
    rw [hN j h1 h2, neg_zero, mul_eq_zero] at h
    exact h.resolve_left (Nat.cast_ne_zero.mpr h1.ne')
  -- the coefficients of the square
  have hs : ∀ j, 0 < j → (∀ i, 0 < i → i < j → p.coeff i = 0) →
      N.charpolyRev.coeff j = 2 * p.coeff j := by
    intro j hj h
    rw [← hp, pow_two, coeff_mul, Finset.sum_eq_add_of_mem (0, j) (j, 0) (by simp) (by simp)
      (by simp [hj.ne]), h0, one_mul, mul_one, two_mul]
    rintro ⟨a, b⟩ hab ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at hab
    rw [h a (by grind) (by grind), zero_mul]
  have hz : ∀ j, 0 < j → j < k → p.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have h := hs j h1 fun i hi hij ↦ ih i hij hi (hij.trans h2)
      rw [hq' j h1 h2] at h
      simpa using h.symm
  refine ⟨hz, ?_⟩
  have h1 := hs k hk hz
  have h2 := hq k hk le_rfl
  have h3 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [eq_div_iff (mul_ne_zero two_ne_zero h3), ← h2, h1]
  ring

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **The vacuum amplitude of the contraction as a polynomial**: the coefficient of `z^j` is
`⟨Ω| ⟨σ| (Σ T_{IJ} c†_I c†_J)^j / j! |Ω⟩⟩`. -/
def amplitudePoly (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (nilpotencyClass (quadratic T)),
    monomial j ((j.factorial : ℂ)⁻¹ * fockInner m 1 (contract (gaussianState S)
      ((quadratic T ^ j : Module.End ℂ (Fock (m ⊕ k))) 1)))

/-- The coefficients of the amplitude. -/
theorem coeff_amplitudePoly_eq (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) (j : ℕ) :
    (amplitudePoly S T).coeff j = (j.factorial : ℂ)⁻¹ * fockInner m 1
      (contract (gaussianState S) ((quadratic T ^ j : Module.End ℂ (Fock (m ⊕ k))) 1)) := by
  rw [amplitudePoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases h : j < nilpotencyClass (quadratic T)
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h)
      fun i _ hi ↦ ite_eq_right (Ne.symm hi), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h' : j = i ↦
      h (h'.symm ▸ Finset.mem_range.mp hi),
      pow_eq_zero_of_le (not_lt.mp h) (pow_nilpotencyClass (isNilpotent_pairingOf _ _ _))]
    simp

/-- The degree of the amplitude is bounded independently of `S`. -/
theorem natDegree_amplitudePoly_le (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    (amplitudePoly S T).natDegree ≤ nilpotencyClass (quadratic T) :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj ↦
    (natDegree_monomial_le _).trans (Finset.mem_range.mp hj).le

/-- **The pairing state of `z T` is a polynomial in `z`.** -/
theorem gaussianState_smul {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ) (z : ℂ) :
    gaussianState (z • T) = ∑ j ∈ Finset.range (nilpotencyClass (quadratic T)),
      ((j.factorial : ℂ)⁻¹ * z ^ j) • (quadratic T ^ j : Module.End ℂ (Fock n)) 1 := by
  have hn : quadratic (z • T) ^ nilpotencyClass (quadratic T) = 0 := by
    rw [map_smul, smul_pow, pow_nilpotencyClass (isNilpotent_pairingOf _ _ _), smul_zero]
  have he : gaussianState (z • T) = IsNilpotent.exp (quadratic (z • T)) 1 := rfl
  rw [he, IsNilpotent.exp_eq_sum hn, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_pow, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul, LinearMap.smul_apply]
  push_cast
  rfl

/-- A linear functional of a pairing state is continuous along a line of matrices. -/
theorem continuous_apply_gaussianState_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (f : Fock n →ₗ[ℂ] ℂ) (A C : Matrix n n ℂ) :
    Continuous fun z : ℂ ↦ f (gaussianState (A + z • C)) := by
  have h : ∀ z : ℂ, gaussianState (A + z • C) = gaussianOp A (gaussianState (z • C)) := fun z ↦ by
    rw [gaussianState, gaussianOp_add]
    rfl
  simp only [h, gaussianState_smul, map_sum, map_smul, smul_eq_mul]
  fun_prop

/-- `a(z) = ⟨Ω| ⟨σ|z t⟩⟩`. -/
theorem eval_amplitudePoly (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) (z : ℂ) :
    (amplitudePoly S T).eval z =
      fockInner m 1 (contract (gaussianState S) (gaussianState (z • T))) := by
  rw [gaussianState_smul, map_sum, map_sum, amplitudePoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, eval_monomial, smul_eq_mul]
  ring

omit [Fintype m] [DecidableEq m] in
private theorem eval_charpolyRev_eq (N : Matrix k k ℂ) (z : ℂ) :
    N.charpolyRev.eval z = (1 - z • N).det := by
  rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with hij | hij <;> simp [hij] <;> ring

/-- **`a(z)² = det(1 + z σ† d)`** as polynomials. -/
theorem amplitudePoly_sq (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    amplitudePoly S T ^ 2 = (-((S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂)).charpolyRev := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_pow, eval_amplitudePoly, fockInner_one_contract_gaussianState_sq, eval_charpolyRev_eq]
  congr 1
  have h : (z • T - (z • T)ᵀ).toBlocks₂₂ = z • (T - Tᵀ).toBlocks₂₂ := by
    ext i j
    simp [toBlocks₂₂, mul_sub]
  rw [h, Matrix.mul_smul, smul_neg, sub_neg_eq_add]

theorem coeff_amplitudePoly_zero (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    (amplitudePoly S T).coeff 0 = 1 := by
  have h0 : gaussianState (0 : Matrix (m ⊕ k) (m ⊕ k) ℂ) = 1 := by
    rw [gaussianState, gaussianOp_zero, one_apply_eq_self]
  rw [coeff_zero_eq_eval_zero, eval_amplitudePoly, zero_smul, h0, fockInner_contract]
  have h : prodVec (1 : Fock m) (gaussianState S) = gaussianState (fromBlocks 0 0 0 S) := by
    have h1 : gaussianState (0 : Matrix m m ℂ) = 1 := by
      rw [gaussianState, gaussianOp_zero, one_apply_eq_self]
    rw [← prodVec_gaussianState, h1]
  rw [h, ← star_fockInner, fockInner_one_gaussianState, star_one]

variable {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ} {j : ℕ}

omit [Fintype m] [DecidableEq m] in
private theorem trace_neg_pow (hS : ∀ i, 0 < i → i < j →
    (((S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂) ^ i).trace = 0) (i : ℕ) (h1 : 0 < i) (h2 : i < j) :
    ((-((S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂)) ^ i).trace = 0 := by
  rw [neg_pow, ← neg_one_smul ℂ (1 : Matrix k k ℂ), smul_pow, one_pow, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, hS i h1 h2, smul_zero]

/-- **No closed paths, no correction**: the coefficients of the amplitude vanish up to the length of
the shortest closed path. -/
theorem coeff_amplitudePoly_eq_zero (hS : ∀ i, 0 < i → i < j →
    (((S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂) ^ i).trace = 0) {i : ℕ} (h1 : 0 < i) (h2 : i < j) :
    (amplitudePoly S T).coeff i = 0 :=
  (coeff_of_sq_eq_charpolyRev (coeff_amplitudePoly_zero S T) (amplitudePoly_sq S T)
    (h1.trans h2) (trace_neg_pow hS)).1 i h1 h2

/-- **The first correction** of the amplitude is `-(-1)^j tr((σ† d)^j) / (2j)`. -/
theorem coeff_amplitudePoly (hj : 0 < j) (hS : ∀ i, 0 < i → i < j →
    (((S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂) ^ i).trace = 0) :
    (amplitudePoly S T).coeff j =
      -((-1) ^ j * (((S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂) ^ j).trace) / (2 * j) := by
  rw [(coeff_of_sq_eq_charpolyRev (coeff_amplitudePoly_zero S T) (amplitudePoly_sq S T) hj
    (trace_neg_pow hS)).2]
  rw [neg_pow, ← neg_one_smul ℂ (1 : Matrix k k ℂ), smul_pow, one_pow, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, smul_eq_mul]

/-! ### Physical modes that are not coupled -/

omit [DecidableEq m] [DecidableEq k] in
/-- The contraction of a product state. -/
theorem contract_prodVec (ω v : Fock k) (u : Fock m) :
    contract ω (prodVec u v) = fockInner k ω v • u := by
  refine ext_fockInner fun x ↦ ?_
  rw [fockInner_contract, fockInner_prodVec, map_smul, smul_eq_mul, mul_comm]

/-- **If the matrix of the pairing state couples only virtual modes, the contraction is a multiple
of the vacuum.** -/
theorem contract_gaussianState_eq_smul_one (hT : ∀ i j, (T - Tᵀ) (.inl i) j = 0) :
    contract (gaussianState S) (gaussianState T) =
      fockInner m 1 (contract (gaussianState S) (gaussianState T)) • 1 := by
  have h : gaussianState T = prodVec 1 (gaussianState T.toBlocks₂₂) := by
    have h1 : gaussianState (0 : Matrix m m ℂ) = 1 := by
      rw [gaussianState, gaussianOp_zero, one_apply_eq_self]
    rw [← h1, prodVec_gaussianState, gaussianState_eq_iff]
    ext (i | i) (j | j)
    · simpa using hT i (.inl j)
    · simpa using hT i (.inr j)
    · have h2 := hT j (.inr i)
      rw [Matrix.sub_apply, transpose_apply, sub_eq_zero] at h2
      simp [h2]
    · rfl
  rw [h, contract_prodVec, map_smul, fockInner_one_one, smul_eq_mul, mul_one]

end FermionFock

end LGT

end
