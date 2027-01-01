/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.Violation
import LGTLean.Models.Z2Stark.PowerProtection

/-!
# Weights that protect the gauge symmetry, in place of the noncompliant sequence

Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2, protect the `ℤ₂`
gauge theory on an open chain by `V Σ_j c_j (W_j - 1)`. For their sequence
`c_j = (6 (-1)^j + 5) / 11` there are states in the target sector `G_j = 1` whose violation is at
least a constant at times of the order `V`, however large `V` is
(`LGT.Z2Pseudogenerator.exists_le_violation`). This file proves that with the bounded periodic
weights `c_j = 5^{j mod P}` and the same Hamiltonian and error the violation of **every** state in
the target sector is at most
```
2 (C (V^{1/q} / V + |t| / V^k))²,    P ≥ q k + 1,
```
for all times, where `C` depends on `k`, `q` and the parameters, but not on the length of the chain
(`LGT.Z2Pseudogenerator.exists_violation_le_powerWeight`). For `k = 2` and `q = 2` the period is
five.

## Main definitions

* `LGT.Z2Pseudogenerator.faultyWith` — the faulty theory with arbitrary weights.

## Main results

* `LGT.Z2Pseudogenerator.exists_violation_le_powerWeight`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ} [NeZero L]

/-- The faulty theory `H₀ + λ H₁ + V Σ_j c_j (W_j - 1)` with arbitrary weights `c_j`. -/
def faultyWith (c : Fin L → ℝ) (J h α₁ α₂ α₃ α₄ lam V : ℝ) : Matrix (Config L) (Config L) ℂ :=
  total L J h α₁ α₂ α₃ α₄ lam + V • diagonalReal fun b ↦ ∑ j, c j * ((pseudoVal j b : ℝ) - 1)

/-- With the sequence of the source this is the faulty theory of the source. -/
theorem faultyWith_sequence (J h α₁ α₂ α₃ α₄ lam V : ℝ) :
    faultyWith (fun j : Fin L ↦ (sequence j : ℝ) / 11) J h α₁ α₂ α₃ α₄ lam V =
      faulty L J h α₁ α₂ α₃ α₄ lam V := by
  rw [faultyWith, faulty, total]
  congr 3
  funext b
  rw [protection, protectionVal, Int.cast_sum, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The term of `H₀ + λ H₁` on the bond `j`, with the field of the link `j`. -/
def chainTerm (J h α₁ α₂ α₃ α₄ lam : ℝ) (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  (if j ∈ Z2Stark.openBonds L then (J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) +
    (lam : ℂ) • (errorHop α₁ α₂ j + (errorHop α₁ α₂ j)ᴴ +
      ((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)) * tauZ j) else 0) - (h : ℂ) • tauX j

variable (J h α₁ α₂ α₃ α₄ lam : ℝ)

theorem sum_chainTerm : ∑ j : Fin L, chainTerm J h α₁ α₂ α₃ α₄ lam j =
    total L J h α₁ α₂ α₃ α₄ lam := by
  rw [total, hamiltonian, errorTerm, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [chainTerm, Z2Stark.openBonds, mem_filter, mem_univ, true_and]
  split_ifs
  · abel
  · simp

/-- A bound for the terms that does not depend on the length of the chain. -/
def termBound : ℝ :=
  4 * |J| + |lam| * (4 * (|α₁| + |α₂|) + 2 * (|α₃| + |α₄|)) + |h|

theorem norm_chainTerm_le (j : Fin L) :
    ‖chainTerm J h α₁ α₂ α₃ α₄ lam j‖ ≤ termBound J h α₁ α₂ α₃ α₄ lam := by
  have hr : ∀ (x : ℝ) (A : Matrix (Config L) (Config L) ℂ), ‖(x : ℂ) • A‖ = |x| * ‖A‖ :=
    fun x A ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hs : ∀ (A : Matrix (Config L) (Config L) ℂ), ‖A + Aᴴ‖ ≤ 2 * ‖A‖ := fun A ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    linarith
  have h1 : ‖(J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ)‖ ≤ 4 * |J| := by
    rw [hr]
    have := (hs _).trans (mul_le_mul_of_nonneg_left
      ((Z2Stark.norm_hopWith_le j (tauZ j)).trans (Z2Stark.norm_tauZ_le j)) zero_le_two)
    nlinarith [abs_nonneg J]
  have h3 : ‖((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)) * tauZ j‖ ≤
      2 * (|α₃| + |α₄|) := by
    have e1 : ‖(α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)‖ ≤ |α₃| + |α₄| := by
      refine (norm_sub_le _ _).trans ?_
      rw [hr, hr]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Z2Stark.norm_number_le _))
        (mul_le_of_le_one_right (abs_nonneg _) (Z2Stark.norm_number_le _))
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul e1 (Z2Stark.norm_tauZ_le j) (norm_nonneg _) (by positivity)
  have h4 : ‖(lam : ℂ) • (errorHop α₁ α₂ j + (errorHop α₁ α₂ j)ᴴ +
      ((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)) * tauZ j)‖ ≤
      |lam| * (4 * (|α₁| + |α₂|) + 2 * (|α₃| + |α₄|)) := by
    rw [hr]
    gcongr
    refine (norm_add_le _ _).trans ?_
    linarith [hs (errorHop α₁ α₂ j), Z2Stark.norm_errorHop_le α₁ α₂ j]
  have h5 : ‖(h : ℂ) • tauX j‖ ≤ |h| := by
    rw [hr]
    exact mul_le_of_le_one_right (abs_nonneg _) (Z2Stark.norm_tauX_le j)
  rw [chainTerm, termBound]
  refine (norm_sub_le _ _).trans (add_le_add ?_ h5)
  split_ifs
  · exact (norm_add_le _ _).trans (add_le_add h1 h4)
  · rw [norm_zero]
    positivity

theorem isSelfAdjoint_chainTerm (j : Fin L) :
    IsSelfAdjoint (chainTerm J h α₁ α₂ α₃ α₄ lam j) := by
  have hs : ∀ (x : ℝ) {A : Matrix (Config L) (Config L) ℂ}, A.IsHermitian →
      ((x : ℂ) • A).IsHermitian := fun x A hA ↦ by
    rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.IsHermitian.sub ?_ (hs _ (isHermitian_tauX j))
  split_ifs
  · refine (hs _ (Matrix.isHermitian_add_transpose_self _)).add (hs _
      ((Matrix.isHermitian_add_transpose_self _).add ?_))
    have h1 := (hs α₃ (isHermitian_number j)).sub (hs α₄ (isHermitian_number (j + 1)))
    rw [Matrix.IsHermitian, conjTranspose_mul, h1.eq, (isHermitian_tauZ j).eq]
    exact (((commute_number_tauZ j j).smul_left _).sub_left
      ((commute_number_tauZ (j + 1) j).smul_left _)).eq.symm
  · exact Matrix.isHermitian_zero

theorem chainTerm_mem {j : Fin L} (hj : j ∈ Z2Stark.openBonds L) :
    chainTerm J h α₁ α₂ α₃ α₄ lam j ∈ (spinNet L).region (termSupport j) := by
  have h1 : (.inr j : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have h2 : (.inl j : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have h3 : (.inl (j + 1) : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have a1 := Z2Stark.hopWith_add_mem (Z2Stark.tauZ_mem h1)
    (by rw [(isHermitian_tauZ j).eq]; exact Z2Stark.tauZ_mem h1)
  have a3 := Z2Stark.errorHop_mem α₁ α₂ j
  rw [chainTerm, ite_eq_left hj]
  exact sub_mem (add_mem (Subalgebra.smul_mem _ (add_mem a1.1 a1.2) _) (Subalgebra.smul_mem _
    (add_mem (add_mem a3.1 a3.2) (mul_mem (sub_mem
      (Subalgebra.smul_mem _ (Z2Stark.number_mem h2) _)
      (Subalgebra.smul_mem _ (Z2Stark.number_mem h3) _)) (Z2Stark.tauZ_mem h1))) _))
    (Subalgebra.smul_mem _ (Z2Stark.tauX_mem h1) _)

theorem intDiagonal_pseudoVal_mem (j : Fin L) :
    intDiagonal (pseudoVal j) ∈ (spinNet L).region (gaussSupport j) := by
  have h : intDiagonal (pseudoVal j) =
      (if (j : ℕ) = 0 then 1 else tauX (j - 1)) * tauX j + (2 : ℂ) • number j := by
    split_ifs with hj
    · rw [one_mul, intDiagonal, tauX, number, ← diagonal_smul, diagonal_add]
      congr 1
      funext b
      rw [pseudoVal, linkProduct, ite_eq_left hj, Pi.smul_apply, smul_eq_mul]
      cases b.1 j <;> cases b.2 j <;> simp [sgn] <;> norm_num
    · rw [intDiagonal, tauX, tauX, number, diagonal_mul_diagonal, ← diagonal_smul, diagonal_add]
      congr 1
      funext b
      rw [pseudoVal, linkProduct, ite_eq_right hj, Pi.smul_apply, smul_eq_mul]
      cases b.1 (j - 1) <;> cases b.1 j <;> cases b.2 j <;> simp [sgn] <;> norm_num
  rw [h]
  refine add_mem (mul_mem ?_ (Z2Stark.tauX_mem (by simp [gaussSupport])))
    (Subalgebra.smul_mem _ (Z2Stark.number_mem (by simp [gaussSupport])) _)
  split_ifs
  · exact one_mem _
  · exact Z2Stark.tauX_mem (by simp [gaussSupport])

/-- The projection onto the states with `W_j = 1`, which is `G_j = 1`. -/
def targetProj (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  diagonal fun b ↦ if pseudoVal j b = 1 then 1 else 0

/-- **The violation is small if the projections onto `W_j = 1` are almost conserved**, for a state
in the target sector. -/
theorem violation_le {H : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian) {ψ : Config L → ℂ}
    (hψ : ‖toLp 2 ψ‖ = 1) (hG : ∀ b, ψ b ≠ 0 → ∀ j, gaussVal j b = 1) {t ε : ℝ}
    (hε : ∀ j, ‖flow H t (targetProj j) - targetProj j‖ ≤ ε) : violation H ψ t ≤ 2 * ε ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set χ := exp ((-t) • (Complex.I • H)) *ᵥ ψ with hχ
  have hχ1 : ∑ b, ‖χ b‖ ^ 2 = 1 := by
    have h2 : ‖toLp 2 χ‖ = 1 := by
      rw [hχ, norm_toLp_mulVec_of_mem_unitary (exp_smul_I_smul_mem_unitary hH (-t)), hψ]
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
    exact h2
  -- the violation at one site
  have h1 : ∀ j, ∑ b : Config L, (1 - (gaussVal j b : ℝ)) * ‖χ b‖ ^ 2 ≤ 2 * ε ^ 2 := fun j ↦ by
    have hP' : targetProj j *ᵥ ψ = ψ := by
      funext b
      rw [targetProj, mulVec_diagonal]
      by_cases hb : ψ b = 0
      · simp [hb]
      · rw [ite_eq_left ((pseudoVal_eq_one_iff j b).mpr (hG b hb j)), one_mul]
    have h2 := (Z2Stark.norm_evolved_sub_le hH hP' t).trans
      (mul_le_mul_of_nonneg_right (hε j) (norm_nonneg _))
    rw [hψ, mul_one] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun b _ ↦ sq_nonneg _)] at h3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 zero_le_two)
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    simp only [Pi.sub_apply, targetProj, mulVec_diagonal]
    by_cases hb : pseudoVal j b = 1
    · rw [(pseudoVal_eq_one_iff j b).mp hb]
      simp [hb]
    · have h4 : -1 ≤ gaussVal j b := by
        rw [gaussVal_eq]
        cases b.2 j <;> cases prevLink j b <;> cases b.1 j <;> decide
      have h5 : (-1 : ℝ) ≤ gaussVal j b := by exact_mod_cast h4
      rw [ite_eq_right hb, zero_mul, sub_zero]
      gcongr
      linarith
  have h2 : violation H ψ t = (1 / L) * ∑ j, ∑ b : Config L,
      (1 - (gaussVal j b : ℝ)) * ‖χ b‖ ^ 2 := by
    rw [violation, ← hχ, sum_comm]
    simp only [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sub_mul, ← mul_sum, hχ1]
    field_simp
  rw [h2]
  calc (1 / (L : ℝ)) * ∑ j, ∑ b : Config L, (1 - (gaussVal j b : ℝ)) * ‖χ b‖ ^ 2
      ≤ (1 / (L : ℝ)) * ∑ _j : Fin L, 2 * ε ^ 2 := by gcongr with j; exact h1 j
    _ = 2 * ε ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **The violation with bounded periodic weights.** For `k ≥ 1`, `q ≥ 2` and all parameters there
are `C` and `V₀` such that for the weights `c_j = 5^{j mod P}` with any period `P ≥ q k + 1`, on
every open chain with `L ≥ 2` sites, for all `V ≥ V₀`, every normalized state `ψ` in the target
sector `G_j = 1` and every time `t` the violation is at most `2 (C (V^{1/q} / V + |t| / V^k))²`. The
constants do not depend on `L`. -/
theorem exists_violation_le_powerWeight {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {P : ℕ}, q * k + 1 ≤ P →
      ∀ (V : ℝ), V₀ ≤ V → ∀ ψ : Config L → ℂ, ‖toLp 2 ψ‖ = 1 →
      (∀ b, ψ b ≠ 0 → ∀ j, gaussVal j b = 1) → ∀ t : ℝ,
      violation (faultyWith (fun j ↦ Z2Stark.powerWeight P j) J h α₁ α₂ α₃ α₄ lam V) ψ t ≤
        2 * (C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)) ^ 2 := by
  obtain ⟨C, V₀, hC, hV₀, hmain⟩ := Z2Stark.exists_norm_flow_sub_le_of_terms hk hq
    (show 0 ≤ termBound J h α₁ α₂ α₃ α₄ lam by rw [termBound]; positivity)
  refine ⟨C, V₀, hC, hV₀, fun {L} _ hL {P} hP V hV ψ hψ hG t ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
  set H := faultyWith (fun j : Fin L ↦ (Z2Stark.powerWeight P j : ℝ)) J h α₁ α₂ α₃ α₄ lam V with hHd
  have hH : H.IsHermitian := by
    refine (isHermitian_total L J h α₁ α₂ α₃ α₄ lam).add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]
  set ε := C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)
  -- the projections onto `W_j = 1` are almost conserved
  have hQ : ∀ j, ‖flow H t (targetProj j) - targetProj j‖ ≤ ε := fun j ↦ by
    have h1 := hmain hL hP (B := Z2Stark.openBonds L) (Or.inr rfl)
      (Y := chainTerm J h α₁ α₂ α₃ α₄ lam) (w := pseudoVal)
      (fun j hj ↦ chainTerm_mem J h α₁ α₂ α₃ α₄ lam hj) (fun j hj ↦ ?_)
      (isSelfAdjoint_chainTerm J h α₁ α₂ α₃ α₄ lam) (norm_chainTerm_le J h α₁ α₂ α₃ α₄ lam)
      intDiagonal_pseudoVal_mem (fun u b b' ↦ ?_)
      (Z2Stark.diagonal_mem_adjoin (pseudoVal_mem j) 1) V hV t
    · have h2 : V • ∑ u, (Z2Stark.powerWeight P u : ℝ) • intDiagonal (pseudoVal u) +
          ∑ j, chainTerm J h α₁ α₂ α₃ α₄ lam j -
            ((V * ∑ u : Fin L, (Z2Stark.powerWeight P u : ℝ) : ℝ) : ℂ) • 1 = H := by
        have h3 : (diagonalReal fun b : Config L ↦
            ∑ j, (Z2Stark.powerWeight P j : ℝ) * ((pseudoVal j b : ℝ) - 1)) =
              ∑ u, (Z2Stark.powerWeight P u : ℝ) • intDiagonal (pseudoVal u) -
                ((∑ u : Fin L, (Z2Stark.powerWeight P u : ℝ) : ℝ) : ℂ) • 1 := by
          ext b b'
          rw [Matrix.sub_apply, Matrix.sum_apply, diagonalReal, diagonal_apply]
          simp only [Matrix.smul_apply, intDiagonal, diagonal_apply, Matrix.one_apply]
          split_ifs
          · simp only [mul_sub, mul_one, sum_sub_distrib]
            push_cast
            simp [Complex.real_smul]
          · simp
        rw [hHd, faultyWith, h3, sum_chainTerm, smul_sub, Complex.ofReal_mul, ← smul_smul,
          Complex.coe_smul V]
        abel
      rw [← h2, Z2Stark.flow_sub_const]
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC ?_) (by positivity))
      exact Z2Stark.norm_diagonal_le fun b ↦ by split_ifs <;> simp
    · have h2 : chainTerm J h α₁ α₂ α₃ α₄ lam j = -((h : ℂ) • tauX j) := by
        rw [chainTerm, ite_eq_right hj, zero_sub]
      rw [h2]
      refine ⟨neg_mem (Subalgebra.smul_mem _ (Z2Stark.tauX_mem (mem_singleton_self _)) _),
        fun u ↦ ((Commute.smul_left ?_ _).neg_left)⟩
      rw [commute_iff_eq, tauX, intDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp only [mul_comm]
    · rcases pseudoVal_mem u b with e | e | e <;> rcases pseudoVal_mem u b' with e' | e' | e' <;>
        rw [e, e'] <;> norm_num
  exact violation_le hH hψ hG hQ

end Z2Pseudogenerator

end LGT

end
