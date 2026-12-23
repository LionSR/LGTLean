/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Pairs of fermions of two kinds

For two sets of fermionic modes, with creation operators `a†_i` and `b†_j`, and a matrix `W`, this
file studies the operator `K(W) = Σ_{ij} W_{ij} a†_i b†_j` and the state `exp(K(W)) |Ω⟩`. A linear
transformation `M` of the modes `a†` and `N` of the modes `b†` changes `W` into `M W Nᵀ`, and the
state determines `W`. Hence the state is invariant under `(M, N)` if and only if `M W Nᵀ = W`.

This decides whether the fiducial states of the Gaussian constructions of Zohar et al. satisfy a
given Gauss law, cf. arXiv:1507.08837, lines 325–337, and arXiv:2008.00882, lines 345–354.

## Main definitions

* `LGT.FermionFock.pairing` — the operator `K(W)`.

## Main results

* `LGT.FermionFock.secondQ_mul_pairing` — `Λ(M ⊕ N) K(W) = K(M W Nᵀ) Λ(M ⊕ N)`.
* `LGT.FermionFock.secondQ_mul_exp_pairing`, `LGT.FermionFock.secondQ_exp_pairing` —
  `Λ(M ⊕ N) exp(K(W)) |Ω⟩ = exp(K(M W Nᵀ)) |Ω⟩`.
* `LGT.FermionFock.exp_pairing_injective` — the state `exp(K(W)) |Ω⟩` determines `W`.
* `LGT.FermionFock.secondQ_exp_pairing_eq_self_iff` — **the state is invariant if and only if
  `M W Nᵀ = W`.**
* `LGT.FermionFock.forall_phase_exp_pairing_eq_self_iff` — for the phases `e^{iα w}` of real
  charges `w`, the state is invariant for all `α` if and only if `W` couples only modes of opposite
  charges.
-/

open Sum

noncomputable section

namespace LGT

namespace FermionFock

section Ring

variable {A : Type*} [Ring A] {a b c d e : A}

private theorem mul_mul_comm_of_anticomm (h1 : a * e = -(e * a)) (h2 : b * e = -(e * b)) :
    a * b * e = e * (a * b) := by
  rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]

private theorem mul_mul_self_of_anticomm (h1 : a * a = 0) (h2 : b * a = -(a * b)) :
    a * b * (a * b) = 0 := by
  rw [mul_assoc, ← mul_assoc b, h2, neg_mul, mul_neg, mul_assoc a b b, ← mul_assoc, h1, zero_mul,
    neg_zero]

private theorem mul_mul_of_anticomm_right (h1 : c * a + a * c = d) (h2 : c * b = -(b * c)) :
    c * (a * b) = a * b * c + d * b := by
  rw [← mul_assoc, eq_sub_of_add_eq h1, sub_mul, mul_assoc a c b, h2, mul_neg, sub_neg_eq_add,
    ← mul_assoc, add_comm]

private theorem mul_mul_of_anticomm_left (h1 : c * a = -(a * c)) (h2 : c * b + b * c = d) :
    c * (a * b) = a * b * c + -(a * d) := by
  rw [← mul_assoc, h1, neg_mul, mul_assoc, eq_sub_of_add_eq h2, mul_sub, ← mul_assoc, neg_sub,
    sub_eq_add_neg]

end Ring

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

omit [DecidableEq p] [DecidableEq q] in
/-- The operator `K(W) = Σ_{ij} W_{ij} a†_i b†_j` for two sets of modes. -/
def pairing (W : Matrix p q ℂ) : Module.End ℂ (Fock (p ⊕ q)) :=
  ∑ i, ∑ j, W i j • (cdag (inl i) * cdag (inr j))

/-- `Λ(M ⊕ N) K(W) = K(M W Nᵀ) Λ(M ⊕ N)`. -/
theorem secondQ_mul_pairing (M : Matrix p p ℂ) (N : Matrix q q ℂ) (W : Matrix p q ℂ) :
    secondQ (Matrix.fromBlocks M 0 0 N) * pairing W =
      pairing (M * W * N.transpose) * secondQ (Matrix.fromBlocks M 0 0 N) := by
  have hl (i : p) : secondQ (Matrix.fromBlocks M 0 0 N) * cdag (inl i) =
      (∑ i', M i' i • cdag (inl i')) * secondQ (Matrix.fromBlocks M 0 0 N) := by
    rw [secondQ_mul_cdag, Fintype.sum_sum_type]
    simp
  have hr (j : q) : secondQ (Matrix.fromBlocks M 0 0 N) * cdag (inr j) =
      (∑ j', N j' j • cdag (inr j')) * secondQ (Matrix.fromBlocks M 0 0 N) := by
    rw [secondQ_mul_cdag, Fintype.sum_sum_type]
    simp
  have h : pairing (M * W * N.transpose) =
      ∑ i, ∑ j, W i j • ((∑ i', M i' i • cdag (inl i')) * ∑ j', N j' j • cdag (inr j')) := by
    simp only [pairing, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_smul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    symm
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  rw [h, pairing, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, ← mul_assoc, hl, mul_assoc, hr, ← mul_assoc, smul_mul_assoc]

private theorem cdag_mul_cdag {n : Type*} [DecidableEq n] (a b : n) :
    cdag a * cdag b = -(cdag b * cdag a) :=
  eq_neg_of_add_eq_zero_left (cdag_cdag a b)

private theorem commute_pair {n : Type*} [DecidableEq n] (a b e : n) :
    Commute (cdag a * cdag b) (cdag e) :=
  mul_mul_comm_of_anticomm (cdag_mul_cdag a e) (cdag_mul_cdag b e)

theorem isNilpotent_pairing (W : Matrix p q ℂ) : IsNilpotent (pairing W) := by
  have hc (i i' : p) (j j' : q) : Commute (W i j • (cdag (inl i) * cdag (inr j)))
      (W i' j' • (cdag (inl i' : p ⊕ q) * cdag (inr j'))) :=
    (((commute_pair _ _ _).mul_right (commute_pair _ _ _)).smul_left _).smul_right _
  have h0 (i : p) (j : q) : IsNilpotent (W i j • (cdag (inl i : p ⊕ q) * cdag (inr j))) := by
    refine ⟨2, ?_⟩
    have h1 : (cdag (inl i : p ⊕ q) * cdag (inl i) : Module.End ℂ (Fock (p ⊕ q))) = 0 := by
      have := cdag_cdag (inl i : p ⊕ q) (inl i)
      rw [← two_smul ℂ] at this
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    rw [pow_two, smul_mul_smul_comm, mul_mul_self_of_anticomm h1 (cdag_mul_cdag _ _), smul_zero]
  exact Commute.isNilpotent_sum (fun i _ ↦ Commute.isNilpotent_sum (fun j _ ↦ h0 i j)
    fun j j' _ _ ↦ hc i i j j') fun i i' _ _ ↦
      Commute.sum_right _ _ _ fun j' _ ↦ Commute.sum_left _ _ _ fun j _ ↦ hc i i' j j'

/-- `Λ(M ⊕ N) exp(K(W)) = exp(K(M W Nᵀ)) Λ(M ⊕ N)`. -/
theorem secondQ_mul_exp_pairing (M : Matrix p p ℂ) (N : Matrix q q ℂ) (W : Matrix p q ℂ) :
    secondQ (Matrix.fromBlocks M 0 0 N) * IsNilpotent.exp (pairing W) =
      IsNilpotent.exp (pairing (M * W * N.transpose)) * secondQ (Matrix.fromBlocks M 0 0 N) := by
  obtain ⟨k, hk⟩ := isNilpotent_pairing W
  obtain ⟨l, hl⟩ := isNilpotent_pairing (M * W * N.transpose)
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl), Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h : SemiconjBy (secondQ (Matrix.fromBlocks M 0 0 N)) (pairing W)
      (pairing (M * W * N.transpose)) := secondQ_mul_pairing M N W
  rw [mul_smul_comm, smul_mul_assoc, (h.pow_right m).eq]

/-- **`Λ(M ⊕ N) exp(K(W)) |Ω⟩ = exp(K(M W Nᵀ)) |Ω⟩`.** -/
theorem secondQ_exp_pairing (M : Matrix p p ℂ) (N : Matrix q q ℂ) (W : Matrix p q ℂ) :
    secondQ (Matrix.fromBlocks M 0 0 N) (IsNilpotent.exp (pairing W) 1) =
      IsNilpotent.exp (pairing (M * W * N.transpose)) 1 := by
  have h := LinearMap.congr_fun (secondQ_mul_exp_pairing M N W) 1
  rwa [Module.End.mul_apply, Module.End.mul_apply, secondQ_apply_one] at h

/-- The operator `B` commutes with `K`, and `[C, K] = B`; then `C exp(K) = exp(K) (C + B)`. -/
private theorem mul_exp_of_commutator {A : Type*} [Ring A] [Algebra ℚ A] {C K B : A}
    (hK : IsNilpotent K) (hB : C * K = K * C + B) (hKB : Commute K B) :
    C * IsNilpotent.exp K = IsNilpotent.exp K * (C + B) := by
  obtain ⟨k, hk⟩ := hK
  have hpow (m : ℕ) : C * K ^ m = K ^ m * C + m • (K ^ (m - 1) * B) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mul_assoc, hB, add_mul, mul_assoc K C, ih]
      rcases m with _ | m
      · simp
      · have h1 : B * K ^ (m + 1) = K ^ (m + 1) * B := ((hKB.pow_left (m + 1)).eq).symm
        rw [h1]
        simp only [Nat.add_sub_cancel, mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ']
        rw [add_assoc, ← succ_nsmul]
  rw [mul_add]
  conv_lhs => rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk), Finset.mul_sum]
  simp only [mul_smul_comm, hpow, smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk), Finset.sum_mul]
    simp only [smul_mul_assoc]
  · rw [IsNilpotent.exp_eq_sum hk, Finset.sum_range_succ', Finset.sum_mul]
    simp only [zero_smul, smul_zero, add_zero, Nat.add_sub_cancel, smul_mul_assoc]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- The coefficient of the vacuum. -/
private def vac {n : Type*} : Fock n →ₗ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv.toLinearMap

private theorem vac_cdag {n : Type*} [DecidableEq n] (a : n) (x : Fock n) :
    vac (cdag a x) = 0 := by
  simp [vac, cdag_apply, ExteriorAlgebra.algebraMapInv]

private theorem vac_exp_pairing (W : Matrix p q ℂ) (x : Fock (p ⊕ q)) :
    vac (IsNilpotent.exp (pairing W) x) = vac x := by
  have h (y : Fock (p ⊕ q)) : vac (pairing W y) = 0 := by
    simp [pairing, LinearMap.sum_apply, vac_cdag]
  obtain ⟨k, hk⟩ := isNilpotent_pairing W
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk), Finset.sum_range_succ',
    LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Finset.sum_eq_zero, zero_add]
  · simp
  · intro m _
    rw [LinearMap.smul_apply, pow_succ', Module.End.mul_apply]
    exact (map_rat_smul vac _ _).trans (by rw [h, smul_zero])

private theorem c_inl_mul_pairing (W : Matrix p q ℂ) (i : p) :
    c (inl i) * pairing W = pairing W * c (inl i) + ∑ j, W i j • cdag (inr j) := by
  have h (i' : p) (j : q) : c (inl i : p ⊕ q) * (cdag (inl i') * cdag (inr j)) =
      cdag (inl i') * cdag (inr j) * c (inl i) + if i = i' then cdag (inr j) else 0 := by
    have h1 := c_cdag (inl i : p ⊕ q) (inl i')
    have h2 : c (inl i : p ⊕ q) * cdag (inr j) = -(cdag (inr j) * c (inl i)) :=
      eq_neg_of_add_eq_zero_left (by rw [c_cdag, ite_eq_right inl_ne_inr])
    rw [mul_mul_of_anticomm_right h1 h2]
    simp only [inl.injEq, ite_mul, one_mul, zero_mul]
  simp only [pairing, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, h, smul_add, smul_mul_assoc,
    Finset.sum_add_distrib, smul_ite, smul_zero]
  congr 1
  rw [Finset.sum_comm]
  simp

private theorem c_inr_mul_pairing (W : Matrix p q ℂ) (j : q) :
    c (inr j) * pairing W = pairing W * c (inr j) + -∑ i, W i j • cdag (inl i) := by
  have h (i : p) (j' : q) : c (inr j : p ⊕ q) * (cdag (inl i) * cdag (inr j')) =
      cdag (inl i) * cdag (inr j') * c (inr j) + if j = j' then -cdag (inl i) else 0 := by
    have h1 := c_cdag (inr j : p ⊕ q) (inr j')
    have h2 : c (inr j : p ⊕ q) * cdag (inl i) = -(cdag (inl i) * c (inr j)) :=
      eq_neg_of_add_eq_zero_left (by rw [c_cdag, ite_eq_right inr_ne_inl])
    rw [mul_mul_of_anticomm_left h2 h1]
    simp only [inr.injEq, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp
  simp only [pairing, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, h, smul_add, smul_mul_assoc,
    Finset.sum_add_distrib, smul_ite, smul_zero, smul_neg, ← Finset.sum_neg_distrib]
  simp

private theorem commute_pairing_cdag (W : Matrix p q ℂ) (e : p ⊕ q) :
    Commute (pairing W) (cdag e) :=
  Commute.sum_left _ _ _ fun _ _ ↦ Commute.sum_left _ _ _ fun _ _ ↦
    (commute_pair _ _ _).smul_left _

/-- **The coefficient of `a†_i b†_j` in `exp(K(W)) |Ω⟩` is `W_{ij}`.** -/
private theorem vac_c_c_exp_pairing (W : Matrix p q ℂ) (i : p) (j : q) :
    vac (c (inr j) (c (inl i) (IsNilpotent.exp (pairing W) 1))) = W i j := by
  have h1 := mul_exp_of_commutator (isNilpotent_pairing W) (c_inl_mul_pairing W i)
    (Commute.sum_right _ _ _ fun j _ ↦ (commute_pairing_cdag W _).smul_right _)
  have h2 := mul_exp_of_commutator (isNilpotent_pairing W) (c_inr_mul_pairing W j)
    (Commute.sum_right _ _ _ fun j _ ↦ (commute_pairing_cdag W _).smul_right _).neg_right
  have h3 := LinearMap.congr_fun h1 1
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply, c_one, zero_add] at h3
  have h4 := LinearMap.congr_fun h2 ((∑ j, W i j • cdag (inr j)) 1)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h4
  rw [h3, h4, vac_exp_pairing]
  have h1 : vac (1 : Fock (p ⊕ q)) = 1 := by simp [vac]
  simp [LinearMap.sum_apply, vac_cdag, c_cdag_apply, apply_ite vac, h1]

/-- **The state `exp(K(W)) |Ω⟩` determines `W`.** -/
theorem exp_pairing_injective :
    Function.Injective fun W : Matrix p q ℂ ↦
      (IsNilpotent.exp (pairing W) (1 : Fock (p ⊕ q)) : Fock (p ⊕ q)) := by
  intro W W' h
  ext i j
  have := congrArg (fun x ↦ vac (c (inr j) (c (inl i) x))) h
  simpa only [vac_c_c_exp_pairing] using this

/-- **The state `exp(K(W)) |Ω⟩` is invariant under `(M, N)` if and only if `M W Nᵀ = W`.** -/
theorem secondQ_exp_pairing_eq_self_iff (M : Matrix p p ℂ) (N : Matrix q q ℂ)
    (W : Matrix p q ℂ) :
    secondQ (Matrix.fromBlocks M 0 0 N) (IsNilpotent.exp (pairing W) 1) =
        IsNilpotent.exp (pairing W) 1 ↔
      M * W * N.transpose = W := by
  rw [secondQ_exp_pairing]
  exact exp_pairing_injective.eq_iff

/-- The state `exp(K(W)) |Ω⟩` is invariant under the phases `e^{iα w}` of the charges `w` if and
only if `e^{iα(w_i + w'_j)} = 1` for all pairs of modes coupled by `W`. -/
theorem phase_exp_pairing_eq_self_iff (w : p → ℝ) (w' : q → ℝ) (W : Matrix p q ℂ) (α : ℝ) :
    secondQ (Matrix.fromBlocks (Matrix.diagonal fun i ↦ Complex.exp ((α * w i : ℝ) * Complex.I))
        0 0 (Matrix.diagonal fun j ↦ Complex.exp ((α * w' j : ℝ) * Complex.I)))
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
theorem forall_phase_exp_pairing_eq_self_iff (w : p → ℝ) (w' : q → ℝ) (W : Matrix p q ℂ) :
    (∀ α : ℝ, secondQ (Matrix.fromBlocks
        (Matrix.diagonal fun i ↦ Complex.exp ((α * w i : ℝ) * Complex.I)) 0 0
        (Matrix.diagonal fun j ↦ Complex.exp ((α * w' j : ℝ) * Complex.I)))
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

end FermionFock

end LGT

end
