/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.Defs

/-!
# A noncompliant sequence of local pseudogenerators on three sites does not protect

Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2, protect the `ℤ₂`
gauge theory on an open chain by `V Σ_j c_j (W_j - 1)` with local pseudogenerators `W_j`. For the
sequence `c_j = (6 (-1)^j + 5) / 11`, which is not compliant, they find by exact diagonalization
that the violation caused by the local error `λ H₁` has a plateau of the order `λ² / V²` "persisting
over indefinite times at large enough `V`", and write that the protection "works for generic initial
states within a gauge-invariant sector".

For the same Hamiltonian, error and sequence, on `L = 3` sites with two bosons, this file proves the
opposite. The sequence has the same value at the sites `1` and `3`. A configuration with
`G₁ = G₃ = -1` has `W₁ + W₃ = 2`, so that the protection term does not see it. There is a state in
the target sector with the same energy, a superposition of two product states in which the hops to
the third product state cancel (`LGT.Z2Pseudogenerator.darkVec`). The error couples the two in
second order with the strength `λ² / V`.

* `LGT.Z2Pseudogenerator.exists_le_violation`: starting from this state, the violation and its mean
  over the time are at least a constant at the time `s V`, however large `V` is.
* `LGT.Z2Pseudogenerator.exists_le_meanViolation_product`: for every large `V` this holds for one of
  the two product states.

Both hold for all `J`, `h`, `λ ≠ 0` and `α₁, …, α₄` for which the constant
`LGT.Z2Pseudogenerator.coupling` does not vanish.

The numerical results of the source are for `L = 6` sites with three bosons, and are not
contradicted. See `docs/paper-gaps/hhsahg21_pseudogenerator_sequence.tex`.

## Main definitions

* `LGT.Z2Pseudogenerator.darkVec`, `LGT.Z2Pseudogenerator.coupling`.

## Main results

* `LGT.Z2Pseudogenerator.star_violated_dotProduct_secondOrder`.
* `LGT.Z2Pseudogenerator.exists_le_violation`,
  `LGT.Z2Pseudogenerator.exists_le_meanViolation_product`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLink Z2Staircase

/-! ### The configurations -/

/-- Bosons on the first two sites, in the target sector. -/
def leftConfig : Config 3 := (![false, true, true], ![true, true, false])

/-- Bosons on the last two sites, in the target sector. -/
def rightConfig : Config 3 := (![true, false, true], ![false, true, true])

/-- Bosons on the two outer sites, in the target sector. -/
def outerConfig : Config 3 := (![false, false, true], ![true, false, true])

/-- Bosons on the first two sites, with `G = -1` on the two outer sites. -/
def violatedConfig : Config 3 := (![true, false, true], ![true, true, false])

/-- The three intermediate configurations of the transition. -/
def midConfig : Fin 3 → Config 3 :=
  ![(![true, true, true], ![true, true, false]), (![false, false, true], ![true, true, false]),
    (![true, false, true], ![true, false, true])]

/-- The wave function that is `1` at one configuration. -/
def basisFun (c : Config 3) : Config 3 → ℤ := fun b ↦ if b = c then 1 else 0

theorem gaussVal_target : ∀ j, gaussVal j leftConfig = 1 ∧ gaussVal j rightConfig = 1 ∧
    gaussVal j outerConfig = 1 := by decide +kernel

theorem sum_gaussVal_violated : ∑ j, gaussVal j violatedConfig = -1 := by decide +kernel

theorem protectionVal_eq : protectionVal leftConfig = 0 ∧ protectionVal rightConfig = 0 ∧
    protectionVal violatedConfig = 0 ∧ protectionVal (midConfig 0) = 20 ∧
    protectionVal (midConfig 1) = 24 ∧ protectionVal (midConfig 2) = -24 := by decide +kernel

/-! ### The matrix elements -/

theorem partAct_left_level : ∀ b, protectionVal b = 0 → partAct (basisFun leftConfig) b =
    if b = leftConfig then ![0, 1, 0, 0, 0, 0] else
      if b = outerConfig then ![1, 0, -1, 1, 0, 0] else 0 := by decide +kernel

theorem partAct_right_level : ∀ b, protectionVal b = 0 → partAct (basisFun rightConfig) b =
    if b = rightConfig then ![0, 1, 0, 0, 0, 0] else
      if b = outerConfig then ![1, 0, 1, -1, 0, 0] else 0 := by decide +kernel

theorem partAct_violated_level : ∀ b, protectionVal b = 0 →
    partAct (basisFun violatedConfig) b =
      if b = violatedConfig then ![0, 1, 0, 0, 0, 0] else 0 := by decide +kernel

theorem partAct_mid : (partAct (basisFun leftConfig) (midConfig 0) = ![0, 0, 0, 0, 1, -1] ∧
    partAct (basisFun leftConfig) (midConfig 1) = ![0, 0, 0, 0, 1, 0] ∧
    partAct (basisFun leftConfig) (midConfig 2) = 0) ∧
    (partAct (basisFun rightConfig) (midConfig 0) = 0 ∧
    partAct (basisFun rightConfig) (midConfig 1) = 0 ∧
    partAct (basisFun rightConfig) (midConfig 2) = ![0, 0, 1, 1, 0, 0]) ∧
    partAct (basisFun violatedConfig) (midConfig 0) = ![0, 0, 0, 0, 1, 0] ∧
    partAct (basisFun violatedConfig) (midConfig 1) = ![0, 0, 0, 0, 1, -1] ∧
    partAct (basisFun violatedConfig) (midConfig 2) = ![0, 0, -1, -1, 0, 0] := by decide +kernel

theorem partAct_eq_zero_or : ∀ b, (∀ k, b ≠ midConfig k) → protectionVal b = 0 ∨
    partAct (basisFun violatedConfig) b = 0 ∨
      (partAct (basisFun leftConfig) b = 0 ∧ partAct (basisFun rightConfig) b = 0) := by
  decide +kernel

theorem midConfig_injective : Function.Injective midConfig := by decide +kernel

section Resonance

variable (J h α₁ α₂ α₃ α₄ lam : ℝ)

/-- `H₀ + λ H₁` on three sites. -/
def total : Matrix (Config 3) (Config 3) ℂ :=
  hamiltonian 3 J h + (lam : ℂ) • errorTerm 3 α₁ α₂ α₃ α₄

theorem isHermitian_total : (total J h α₁ α₂ α₃ α₄ lam).IsHermitian := by
  refine (isHermitian_hamiltonian J h).add ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_errorTerm α₁ α₂ α₃ α₄).eq,
    Complex.star_def, Complex.conj_ofReal]

theorem total_apply (b c : Config 3) : total J h α₁ α₂ α₃ α₄ lam b c =
    (combine J h α₁ α₂ α₃ α₄ lam (partAct (basisFun c) b) : ℂ) := by
  rw [← total_mulVec, ← total]
  have h1 : toC (basisFun c) = Pi.single c 1 := by
    funext a
    simp [toC, basisFun, Pi.single_apply]
  rw [h1, mulVec_single_one]
  rfl

theorem combine_zero : combine J h α₁ α₂ α₃ α₄ lam 0 = 0 := by simp [combine]

/-- The amplitude of the hop from `leftConfig` to `outerConfig`. -/
def ampLeft (J α₁ α₂ lam : ℝ) : ℝ := J - lam * (α₁ - α₂) / 2

/-- The amplitude of the hop from `rightConfig` to `outerConfig`. -/
def ampRight (J α₁ α₂ lam : ℝ) : ℝ := J + lam * (α₁ - α₂) / 2

/-- **The initial state**, not normalized: the superposition of `leftConfig` and `rightConfig` for
which the hops to `outerConfig` cancel. -/
def darkVec (J α₁ α₂ lam : ℝ) : Config 3 → ℂ :=
  (ampRight J α₁ α₂ lam : ℂ) • Pi.single leftConfig 1 -
    (ampLeft J α₁ α₂ lam : ℂ) • Pi.single rightConfig 1

/-- The part of `H₀ + λ H₁` that commutes with the protection. -/
def blockPart : Matrix (Config 3) (Config 3) ℂ :=
  levelPart protection (total J h α₁ α₂ α₃ α₄ lam)

/-- The part of `H₀ + λ H₁` that changes the protection. -/
def offPart : Matrix (Config 3) (Config 3) ℂ :=
  total J h α₁ α₂ α₃ α₄ lam - blockPart J h α₁ α₂ α₃ α₄ lam

theorem blockPart_add_offPart :
    blockPart J h α₁ α₂ α₃ α₄ lam + offPart J h α₁ α₂ α₃ α₄ lam =
      total J h α₁ α₂ α₃ α₄ lam := add_sub_cancel _ _

theorem levelPart_offPart : levelPart protection (offPart J h α₁ α₂ α₃ α₄ lam) = 0 := by
  rw [offPart, levelPart_sub, blockPart, levelPart_of_commute (commute_levelPart _ _), sub_self]

theorem protection_eq_iff {b c : Config 3} :
    protection b = protection c ↔ protectionVal b = protectionVal c := by
  rw [protection, protection, div_left_inj₀ (by norm_num)]
  exact Int.cast_inj

theorem blockPart_apply {b c : Config 3} (hc : protectionVal c = 0) :
    blockPart J h α₁ α₂ α₃ α₄ lam b c = if protectionVal b = 0 then
      (combine J h α₁ α₂ α₃ α₄ lam (partAct (basisFun c) b) : ℂ) else 0 := by
  rw [blockPart, levelPart, of_apply, ← total_apply]
  simp only [protection_eq_iff, hc]

theorem offPart_apply {b c : Config 3} (hc : protectionVal c = 0) :
    offPart J h α₁ α₂ α₃ α₄ lam b c = if protectionVal b = 0 then 0 else
      (combine J h α₁ α₂ α₃ α₄ lam (partAct (basisFun c) b) : ℂ) := by
  rw [offPart, Matrix.sub_apply, blockPart_apply J h α₁ α₂ α₃ α₄ lam hc, total_apply]
  split_ifs <;> simp

theorem leftConfig_ne : leftConfig ≠ outerConfig ∧ rightConfig ≠ outerConfig ∧
    leftConfig ≠ rightConfig ∧ violatedConfig ≠ leftConfig ∧ violatedConfig ≠ rightConfig := by
  decide +kernel

private theorem mulVec_darkVec (M : Matrix (Config 3) (Config 3) ℂ) (b : Config 3) :
    (M *ᵥ darkVec J α₁ α₂ lam) b = ampRight J α₁ α₂ lam * M b leftConfig -
      ampLeft J α₁ α₂ lam * M b rightConfig := by
  rw [darkVec, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
  rfl

theorem darkVec_apply (b : Config 3) : darkVec J α₁ α₂ lam b =
    ampRight J α₁ α₂ lam * (if b = leftConfig then 1 else 0) -
      ampLeft J α₁ α₂ lam * (if b = rightConfig then 1 else 0) := by
  simp [darkVec, Pi.single_apply]

/-- **The superposition is an eigenvector** of the part that commutes with the protection. -/
theorem blockPart_mulVec_darkVec : blockPart J h α₁ α₂ α₃ α₄ lam *ᵥ darkVec J α₁ α₂ lam =
    ((-h : ℝ) : ℂ) • darkVec J α₁ α₂ lam := by
  obtain ⟨pl, pr, -⟩ := protectionVal_eq
  obtain ⟨n1, n2, n3, -⟩ := leftConfig_ne
  funext b
  rw [mulVec_darkVec, blockPart_apply _ _ _ _ _ _ _ pl, blockPart_apply _ _ _ _ _ _ _ pr,
    Pi.smul_apply, darkVec_apply, smul_eq_mul]
  by_cases hb : protectionVal b = 0
  · rw [ite_eq_left hb, ite_eq_left hb, partAct_left_level b hb, partAct_right_level b hb]
    by_cases b1 : b = leftConfig
    · subst b1
      simp [n1, n3, combine]
      ring
    by_cases b2 : b = rightConfig
    · subst b2
      simp [n2, n3.symm, combine]
      ring
    by_cases b3 : b = outerConfig
    · subst b3
      simp [n1.symm, n2.symm, combine, ampLeft, ampRight]
      ring
    simp [b1, b2, b3, combine]
  · have b1 : b ≠ leftConfig := fun e ↦ hb (e ▸ pl)
    have b2 : b ≠ rightConfig := fun e ↦ hb (e ▸ pr)
    simp [hb, b1, b2]

/-- **The configuration that violates Gauss's law has the same energy.** -/
theorem blockPart_mulVec_violated : blockPart J h α₁ α₂ α₃ α₄ lam *ᵥ Pi.single violatedConfig 1 =
    ((-h : ℝ) : ℂ) • Pi.single violatedConfig 1 := by
  obtain ⟨-, -, pv, -⟩ := protectionVal_eq
  funext b
  rw [mulVec_single_one, Matrix.col_apply, blockPart_apply _ _ _ _ _ _ _ pv, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hb : protectionVal b = 0
  · rw [ite_eq_left hb, partAct_violated_level b hb]
    by_cases b1 : b = violatedConfig <;> simp [b1, combine]
  · have b1 : b ≠ violatedConfig := fun e ↦ hb (e ▸ pv)
    simp [hb, b1]

/-- The constant of the transition. -/
def coupling (J α₁ α₂ α₃ α₄ lam : ℝ) : ℝ :=
  44 * α₃ * (α₃ - α₄) * ampRight J α₁ α₂ lam - 5 * (α₁ + α₂) ^ 2 * ampLeft J α₁ α₂ lam

/-- **The amplitude of second order** between the two states. -/
theorem star_violated_dotProduct_secondOrder :
    star (Pi.single violatedConfig 1 : Config 3 → ℂ) ⬝ᵥ (offPart J h α₁ α₂ α₃ α₄ lam *
      levelPrimitive protection (offPart J h α₁ α₂ α₃ α₄ lam)) *ᵥ darkVec J α₁ α₂ lam =
        ((-(11 / 480 * lam ^ 2 * coupling J α₁ α₂ α₃ α₄ lam) : ℝ) : ℂ) := by
  obtain ⟨pl, pr, pv, p0, p1, p2⟩ := protectionVal_eq
  obtain ⟨⟨a0, a1, a2⟩, ⟨r0, r1, r2⟩, v0, v1, v2⟩ := partAct_mid
  set E := offPart J h α₁ α₂ α₃ α₄ lam with hE
  have hEh : E.IsHermitian := (isHermitian_total J h α₁ α₂ α₃ α₄ lam).sub
    (isHermitian_levelPart (isHermitian_total J h α₁ α₂ α₃ α₄ lam))
  have hoff : ∀ b c, protectionVal c = 0 → E b c = if protectionVal b = 0 then 0 else
      (combine J h α₁ α₂ α₃ α₄ lam (partAct (basisFun c) b) : ℂ) := fun b c hc ↦
    offPart_apply J h α₁ α₂ α₃ α₄ lam hc
  have hsym : ∀ b, E violatedConfig b = if protectionVal b = 0 then 0 else
      (combine J h α₁ α₂ α₃ α₄ lam (partAct (basisFun violatedConfig) b) : ℂ) := fun b ↦ by
    rw [← hEh.apply, hoff _ _ pv]
    split_ifs
    · simp
    · rw [Complex.star_def, Complex.conj_ofReal]
  have hS : ∀ b c, protectionVal c = 0 → levelPrimitive protection E b c =
      E b c / ((-(protectionVal b : ℝ) / 11 : ℝ) : ℂ) := fun b c hc ↦ by
    rw [levelPrimitive, of_apply, protection, protection, hc]
    congr 2
    push_cast
    ring
  rw [← Pi.single_star, star_one, single_one_dotProduct, ← mulVec_mulVec, mulVec, dotProduct]
  -- only the three intermediate configurations contribute
  rw [← sum_subset (subset_univ (univ.image midConfig)) fun b _ hb ↦ by
    have hb' : ∀ k, b ≠ midConfig k := fun k e ↦
      hb (mem_image.mpr ⟨k, mem_univ k, e.symm⟩)
    rw [mulVec_darkVec, hS b _ pl, hS b _ pr, hsym, hoff _ _ pl, hoff _ _ pr]
    rcases partAct_eq_zero_or b hb' with h1 | h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, combine_zero]
    · simp [h1, h2, combine_zero]]
  rw [sum_image fun a _ b _ e ↦ midConfig_injective e, Fin.sum_univ_three]
  simp only [mulVec_darkVec, hS _ _ pl, hS _ _ pr, hsym, hoff _ _ pl, hoff _ _ pr, p0, p1, p2, a0,
    a1, a2, r0, r1, r2, v0, v1, v2, combine_zero]
  simp [combine, coupling, ampLeft, ampRight]
  ring

/-! ### The violation -/

theorem faulty_eq (V : ℝ) : faulty 3 J h α₁ α₂ α₃ α₄ lam V =
    blockPart J h α₁ α₂ α₃ α₄ lam + offPart J h α₁ α₂ α₃ α₄ lam +
      V • diagonalReal protection := by
  rw [blockPart_add_offPart]
  rfl

theorem isHermitian_faulty (V : ℝ) : (faulty 3 J h α₁ α₂ α₃ α₄ lam V).IsHermitian := by
  refine (isHermitian_total J h α₁ α₂ α₃ α₄ lam).add ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]

theorem sum_gaussVal_le : ∀ b : Config 3, ∑ j, gaussVal j b ≤ 3 := by decide +kernel

/-- The violation is at least `4/3` of the probability of `violatedConfig`. -/
theorem le_violation {H : Matrix (Config 3) (Config 3) ℂ} (hH : H.IsHermitian) {ψ : Config 3 → ℂ}
    (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) :
    4 / 3 * ‖(exp ((-t) • (Complex.I • H)) *ᵥ ψ) violatedConfig‖ ^ 2 ≤ violation H ψ t := by
  set χ := exp ((-t) • (Complex.I • H)) *ᵥ ψ with hχ
  have h1 : ∑ b, ‖χ b‖ ^ 2 = 1 := by
    have h2 : ‖toLp 2 χ‖ = 1 := by
      rw [hχ, norm_toLp_mulVec_of_mem_unitary (exp_smul_I_smul_mem_unitary hH (-t)), hψ]
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
    exact h2
  have h2 : violation H ψ t = ∑ b, (1 - (1 / 3) * ∑ j, (gaussVal j b : ℝ)) * ‖χ b‖ ^ 2 := by
    rw [violation, ← hχ]
    simp only [sub_mul, one_mul, sum_sub_distrib, h1, mul_assoc, ← mul_sum]
    norm_num
  have h3 : ∀ b, 0 ≤ (1 - (1 / 3) * ∑ j, (gaussVal j b : ℝ)) * ‖χ b‖ ^ 2 := fun b ↦ by
    have h4 : ((∑ j, gaussVal j b : ℤ) : ℝ) ≤ 3 := by exact_mod_cast sum_gaussVal_le b
    push_cast at h4
    exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [h2]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun b _ ↦ h3 b) (mem_univ violatedConfig))
  have h4 : ((∑ j, gaussVal j violatedConfig : ℤ) : ℝ) = -1 := by
    exact_mod_cast sum_gaussVal_violated
  push_cast at h4
  rw [h4]
  norm_num

theorem violation_nonneg {H : Matrix (Config 3) (Config 3) ℂ} (hH : H.IsHermitian)
    {ψ : Config 3 → ℂ} (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) : 0 ≤ violation H ψ t :=
  le_trans (by positivity) (le_violation hH hψ t)

theorem continuous_violation (H : Matrix (Config 3) (Config 3) ℂ) (ψ : Config 3 → ℂ) :
    Continuous (violation H ψ) := by
  have h1 : Continuous fun t : ℝ ↦ exp ((-t) • (Complex.I • H)) := by
    have h := (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t).continuousAt)
    exact h.comp continuous_neg
  unfold violation
  refine continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun b _ ↦
    continuous_const.mul (Continuous.pow (Continuous.norm ?_) 2)))
  exact (continuous_apply b).comp (h1.matrix_mulVec continuous_const)

variable {J h α₁ α₂ α₃ α₄ lam}

/-- The amplitude at the violated configuration does not tend to zero for `V → ∞`, at the times
between `s V / 2` and `s V`. -/
theorem exists_le_norm_amplitude (hκ : coupling J α₁ α₂ α₃ α₄ lam ≠ 0) (hlam : lam ≠ 0) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t ∈ Set.Icc (s * V / 2) (s * V),
      a ≤ ‖(exp ((-t) • (Complex.I • faulty 3 J h α₁ α₂ α₃ α₄ lam V)) *ᵥ
        darkVec J α₁ α₂ lam) violatedConfig‖ := by
  obtain ⟨pl, pr, pv, -⟩ := protectionVal_eq
  obtain ⟨-, -, -, n4, n5⟩ := leftConfig_ne
  have hd : ∀ c : Config 3, protectionVal c = 0 → protection c = 0 := fun c hc ↦ by
    simp [protection, hc]
  have e1 : diagonalReal protection *ᵥ darkVec J α₁ α₂ lam =
      ((0 : ℝ) : ℂ) • darkVec J α₁ α₂ lam := by
    funext b
    rw [diagonalReal, mulVec_diagonal, Pi.smul_apply, darkVec_apply]
    by_cases b1 : b = leftConfig
    · simp [b1, hd _ pl]
    by_cases b2 : b = rightConfig
    · simp [b2, hd _ pr]
    simp [b1, b2]
  have e2 : diagonalReal protection *ᵥ (Pi.single violatedConfig 1 : Config 3 → ℂ) =
      ((0 : ℝ) : ℂ) • Pi.single violatedConfig 1 := by
    funext b
    rw [diagonalReal, mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
    by_cases b1 : b = violatedConfig
    · simp [b1, hd _ pv]
    simp [b1]
  have e3 : star (Pi.single violatedConfig 1 : Config 3 → ℂ) ⬝ᵥ darkVec J α₁ α₂ lam = 0 := by
    rw [← Pi.single_star, star_one, single_one_dotProduct, darkVec_apply]
    simp [n4, n5]
  obtain ⟨C, hC, hb⟩ := exists_le_norm_transition (H₀ := blockPart J h α₁ α₂ α₃ α₄ lam)
    (E := offPart J h α₁ α₂ α₃ α₄ lam)
    (isHermitian_levelPart (isHermitian_total J h α₁ α₂ α₃ α₄ lam)) (commute_levelPart _ _)
    ((isHermitian_total J h α₁ α₂ α₃ α₄ lam).sub
      (isHermitian_levelPart (isHermitian_total J h α₁ α₂ α₃ α₄ lam)))
    (levelPart_offPart J h α₁ α₂ α₃ α₄ lam) (blockPart_mulVec_darkVec J h α₁ α₂ α₃ α₄ lam)
    (blockPart_mulVec_violated J h α₁ α₂ α₃ α₄ lam) e1 e2 e3
  rw [star_violated_dotProduct_secondOrder] at hb
  set A := ‖((-(11 / 480 * lam ^ 2 * coupling J α₁ α₂ α₃ α₄ lam) : ℝ) : ℂ)‖ with hA
  have hA0 : 0 < A := by
    rw [hA, Complex.norm_real, norm_pos_iff, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)) hκ
  generalize ‖toLp 2 ((offPart J h α₁ α₂ α₃ α₄ lam * levelPrimitive protection
    (offPart J h α₁ α₂ α₃ α₄ lam)) *ᵥ (Pi.single violatedConfig 1 : Config 3 → ℂ))‖ *
      ‖toLp 2 ((offPart J h α₁ α₂ α₃ α₄ lam * levelPrimitive protection
        (offPart J h α₁ α₂ α₃ α₄ lam)) *ᵥ darkVec J α₁ α₂ lam)‖ = K at hb
  let s : ℝ := A / (4 * (|K| + 1))
  have hs : 0 < s := by positivity
  have hsK : s * |K| ≤ A / 4 := by
    simp only [s]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg K]
  refine ⟨s, s * A / 8, 1 + 8 * C * (1 + s) / (s * A), hs, by positivity,
    le_add_of_nonneg_right (by positivity), fun V hV t ht ↦ ?_⟩
  have hV1 : 1 ≤ V := le_trans (le_add_of_nonneg_right (by positivity)) hV
  have hV0 : 0 < V := one_pos.trans_le hV1
  have h1 := hb V hV1 t
  rw [← faulty_eq, ← Pi.single_star, star_one, single_one_dotProduct] at h1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  rw [abs_of_nonneg ht0] at h1
  set x := t / V with hx
  have x1 : s / 2 ≤ x := by
    rw [hx, le_div_iff₀ hV0]
    linarith [ht.1]
  have x2 : x ≤ s := by
    rw [hx, div_le_iff₀ hV0]
    exact ht.2
  have x0 : 0 ≤ x := le_trans (by positivity) x1
  have h2 : x ^ 2 * K ≤ x * (A / 4) := by
    have h3 : x * K ≤ A / 4 := (mul_le_mul_of_nonneg_left (le_abs_self K) x0).trans
      ((mul_le_mul_of_nonneg_right x2 (abs_nonneg K)).trans hsK)
    calc x ^ 2 * K = x * (x * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 x0
  have h3 : C * (1 / V + t / V ^ 2) ≤ s * A / 8 := by
    have h4 : 8 * C * (1 + s) / (s * A) ≤ V := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    have h5 : 1 / V + t / V ^ 2 = (1 + x) / V := by
      rw [hx]
      field_simp
    rw [h5, ← mul_div_assoc, div_le_iff₀ hV0]
    nlinarith
  nlinarith

/-- The norm of `darkVec`. -/
theorem norm_darkVec_pos (hκ : coupling J α₁ α₂ α₃ α₄ lam ≠ 0) :
    0 < ‖toLp 2 (darkVec J α₁ α₂ lam)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hκ ?_
  have h1 : darkVec J α₁ α₂ lam = 0 := congrArg ofLp h0
  obtain ⟨-, -, n3, -⟩ := leftConfig_ne
  have a1 := congrFun h1 leftConfig
  have a2 := congrFun h1 rightConfig
  rw [darkVec_apply] at a1 a2
  simp only [n3, ite_true, ite_false, mul_one, mul_zero, sub_zero, Pi.zero_apply,
    Complex.ofReal_eq_zero] at a1
  simp only [n3.symm, ite_true, ite_false, mul_one, mul_zero, zero_sub, Pi.zero_apply,
    neg_eq_zero, Complex.ofReal_eq_zero] at a2
  rw [coupling, a1, a2]
  ring

/-- **The protection fails at times of the order `V`, for a state in the target sector.** Let
`L = 3`, `λ ≠ 0` and let the constant `coupling` not vanish. There is a normalized state `ψ` with
`G_j = 1` for all `j` and there are constants `s, c > 0` such that for all large `V` the violation
is at least `c` at all times between `s V / 2` and `s V`, and so its mean over `[0, s V]` is at
least `c / 2`. So the violation is not of the order `λ² / V²` for indefinite times, however large
`V` is. -/
theorem exists_le_violation (hκ : coupling J α₁ α₂ α₃ α₄ lam ≠ 0) (hlam : lam ≠ 0) :
    ∃ ψ : Config 3 → ℂ, ‖toLp 2 ψ‖ = 1 ∧ (∀ b, ψ b ≠ 0 → ∀ j, gaussVal j b = 1) ∧
      ∃ s c V₀ : ℝ, 0 < s ∧ 0 < c ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
        (∀ t ∈ Set.Icc (s * V / 2) (s * V), c ≤ violation (faulty 3 J h α₁ α₂ α₃ α₄ lam V) ψ t) ∧
          c / 2 ≤ meanViolation (faulty 3 J h α₁ α₂ α₃ α₄ lam V) ψ (s * V) := by
  obtain ⟨s, a, V₀, hs, ha, hV₀, h1⟩ := exists_le_norm_amplitude (h := h) hκ hlam
  set N := ‖toLp 2 (darkVec J α₁ α₂ lam)‖
  have hN : 0 < N := norm_darkVec_pos hκ
  have hψ : ‖toLp 2 ((N⁻¹ : ℂ) • darkVec J α₁ α₂ lam)‖ = 1 := by
    rw [toLp_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le,
      inv_mul_cancel₀ hN.ne']
  refine ⟨(N⁻¹ : ℂ) • darkVec J α₁ α₂ lam, hψ, fun b hb j ↦ ?_, s, 4 / 3 * (N⁻¹ * a) ^ 2, V₀, hs,
    by positivity, hV₀, fun V hV ↦ ?_⟩
  · by_cases b1 : b = leftConfig
    · exact b1 ▸ (gaussVal_target j).1
    by_cases b2 : b = rightConfig
    · exact b2 ▸ (gaussVal_target j).2.1
    refine absurd ?_ hb
    rw [Pi.smul_apply, darkVec_apply]
    simp [b1, b2]
  have hH := isHermitian_faulty J h α₁ α₂ α₃ α₄ lam V
  have h2 : ∀ t ∈ Set.Icc (s * V / 2) (s * V), 4 / 3 * (N⁻¹ * a) ^ 2 ≤
      violation (faulty 3 J h α₁ α₂ α₃ α₄ lam V) ((N⁻¹ : ℂ) • darkVec J α₁ α₂ lam) t :=
    fun t ht ↦ by
    refine le_trans ?_ (le_violation hH hψ t)
    rw [mulVec_smul, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hN.le]
    have := h1 V hV t ht
    gcongr
  exact ⟨h2, half_le_mean (continuous_violation _ _) (violation_nonneg hH hψ)
    (mul_pos hs (one_pos.trans_le (hV₀.trans hV))) h2⟩

/-- **Product states.** Under the assumptions of `exists_le_violation` there are constants
`s, c > 0` such that for all large `V` the mean of the violation over `[0, s V]` is at least `c` for
one of the two product states `leftConfig` and `rightConfig`, with bosons on two neighbouring
sites. -/
theorem exists_le_meanViolation_product (hκ : coupling J α₁ α₂ α₃ α₄ lam ≠ 0) (hlam : lam ≠ 0) :
    ∃ s c V₀ : ℝ, 0 < s ∧ 0 < c ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      c ≤ meanViolation (faulty 3 J h α₁ α₂ α₃ α₄ lam V) (Pi.single leftConfig 1) (s * V) ∨
      c ≤ meanViolation (faulty 3 J h α₁ α₂ α₃ α₄ lam V) (Pi.single rightConfig 1) (s * V) := by
  obtain ⟨s, a, V₀, hs, ha, hV₀, h1⟩ := exists_le_norm_amplitude (h := h) hκ hlam
  set r := |ampRight J α₁ α₂ lam| + |ampLeft J α₁ α₂ lam| + 1 with hr
  have hr0 : 0 < r := by positivity
  refine ⟨s, (a / r) ^ 2 / 8, V₀, hs, by positivity, hV₀, fun V hV ↦ ?_⟩
  have hH := isHermitian_faulty J h α₁ α₂ α₃ α₄ lam V
  have hsV : 0 < s * V := mul_pos hs (one_pos.trans_le (hV₀.trans hV))
  set H := faulty 3 J h α₁ α₂ α₃ α₄ lam V
  have hn : ∀ c : Config 3, ‖toLp 2 (Pi.single c 1 : Config 3 → ℂ)‖ = 1 := fun c ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have h2 : ∀ t ∈ Set.Icc (s * V / 2) (s * V), (a / r) ^ 2 / 2 ≤
      violation H (Pi.single leftConfig 1) t + violation H (Pi.single rightConfig 1) t :=
    fun t ht ↦ by
    have h3 := h1 V hV t ht
    set U := exp ((-t) • (Complex.I • H))
    have h4 := le_violation hH (hn leftConfig) t
    have h5 := le_violation hH (hn rightConfig) t
    set p := ‖(U *ᵥ (Pi.single leftConfig 1 : Config 3 → ℂ)) violatedConfig‖
    set q := ‖(U *ᵥ (Pi.single rightConfig 1 : Config 3 → ℂ)) violatedConfig‖
    have hp : 0 ≤ p := norm_nonneg _
    have hq : 0 ≤ q := norm_nonneg _
    have h6 : a ≤ r * (p + q) := by
      refine h3.trans ?_
      rw [darkVec, mulVec_sub, mulVec_smul, mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      change |ampRight J α₁ α₂ lam| * p + |ampLeft J α₁ α₂ lam| * q ≤ _
      rw [hr]
      nlinarith [abs_nonneg (ampRight J α₁ α₂ lam), abs_nonneg (ampLeft J α₁ α₂ lam),
        mul_nonneg (abs_nonneg (ampRight J α₁ α₂ lam)) hq,
        mul_nonneg (abs_nonneg (ampLeft J α₁ α₂ lam)) hp]
    have h7 : a / r ≤ p + q := by
      rw [div_le_iff₀ hr0]
      linarith
    have h8 := pow_le_pow_left₀ (by positivity) h7 2
    nlinarith [sq_nonneg (p - q)]
  have h3 := half_le_mean ((continuous_violation H (Pi.single leftConfig 1)).add
    (continuous_violation H (Pi.single rightConfig 1)))
    (fun t ↦ add_nonneg (violation_nonneg hH (hn _) t) (violation_nonneg hH (hn _) t)) hsV h2
  simp only [Pi.add_apply] at h3
  rw [intervalIntegral.integral_add ((continuous_violation H _).intervalIntegrable _ _)
    ((continuous_violation H _).intervalIntegrable _ _), mul_add] at h3
  change _ ≤ meanViolation H _ _ + meanViolation H _ _ at h3
  by_contra! hlt
  linarith [hlt.1, hlt.2]

end Resonance

end Z2Pseudogenerator

end LGT

end
