/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkRing.NoncompliantProtection
import LGTLean.Models.QuantumLinkRing.NoncompliantResonance

/-!
# Linear gauge protection with the noncompliant sequence `c_j = (-1)^{j+1}`: proofs

The definitions and the statements repeat those of `Challenge.lean`. The library writes the spin
operators as matrices of partial maps of the configurations; the lemmas below identify the two
forms. The proofs are `LGT.QuantumLinkRing.exists_noncompliant_protection` and
`LGT.QuantumLinkRing.exists_le_gaugeViolation`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

namespace LGTComparator.NoncompliantProtection

/-! ### The model -/

/-- The configurations of the spins on the ring, `true` for spin up: the first component gives the
spins of the links, where the link `j` joins the sites `j` and `j + 1`, and the second one those of
the matter. -/
abbrev Config (L : ℕ) : Type := (Fin L → Bool) × (Fin L → Bool)

/-- The operators on the states of the ring, as matrices. -/
abbrev Operator (L : ℕ) : Type := Matrix (Config L) (Config L) ℂ

variable {L : ℕ}

/-- The operator `σ⁺_j` of the matter at the site `j`: `|↓⟩ ↦ |↑⟩`, `|↑⟩ ↦ 0`. -/
def matterPlus (j : Fin L) : Operator L :=
  Matrix.of fun a b ↦ if b.2 j = false ∧ a = (b.1, Function.update b.2 j true) then 1 else 0

/-- The operator `σ⁻_j`, the adjoint of `σ⁺_j`. -/
def matterMinus (j : Fin L) : Operator L := (matterPlus j)ᴴ

/-- The operator `σᶻ_j`, with the values `±1`. -/
def matterZ (j : Fin L) : Operator L := Matrix.diagonal fun b ↦ if b.2 j = true then 1 else -1

/-- The operator `s⁺` of the link `j`: `|↓⟩ ↦ |↑⟩`, `|↑⟩ ↦ 0`. -/
def linkPlus (j : Fin L) : Operator L :=
  Matrix.of fun a b ↦ if b.1 j = false ∧ a = (Function.update b.1 j true, b.2) then 1 else 0

/-- The operator `s⁻` of the link `j`, the adjoint of `s⁺`. -/
def linkMinus (j : Fin L) : Operator L := (linkPlus j)ᴴ

/-- The operator `sᶻ` of the link `j`, with the values `±1/2`. -/
noncomputable def linkZ (j : Fin L) : Operator L :=
  Matrix.diagonal fun b ↦ if b.1 j = true then 1 / 2 else -1 / 2

/-- The operator `sˣ = (s⁺ + s⁻) / 2` of the link `j`. -/
noncomputable def linkX (j : Fin L) : Operator L := (1 / 2 : ℂ) • (linkPlus j + linkMinus j)

/-- `√(S (S + 1))` for `S = 1/2`. -/
noncomputable def spinNorm : ℝ := √(1 / 2 * (1 / 2 + 1))

section

variable [NeZero L]

/-- The pair creation or annihilation `σ⁻_j s⁺_{j,j+1} σ⁻_{j+1}`. -/
def pairTerm (j : Fin L) : Operator L := matterMinus j * linkPlus j * matterMinus (j + 1)

variable (L) in
/-- **The gauge-invariant Hamiltonian** `H₀`. Source: arXiv:2104.07040v1, `eq:H0`. -/
noncomputable def idealHamiltonian (J a μ g : ℝ) : Operator L :=
  ∑ j : Fin L, (((-J / (2 * a * spinNorm) : ℝ) : ℂ) • (pairTerm j + (pairTerm j)ᴴ) +
    ((μ / 2 : ℝ) : ℂ) • matterZ j + ((g ^ 2 * a / 2 : ℝ) : ℂ) • linkZ j ^ 2)

/-- **The generator** `G_j = ((-1)^j / 2) [2 (sᶻ_{j-1,j} + sᶻ_{j,j+1}) + σᶻ_j + 1]` of Gauss's law.
Source: arXiv:2104.07040v1, `eq:Gj`. -/
noncomputable def gaussOperator (j : Fin L) : Operator L :=
  ((-1) ^ (j : ℕ) / 2 : ℂ) • ((2 : ℂ) • (linkZ (j - 1) + linkZ j) + matterZ j + 1)

variable (L) in
/-- **The gauge-breaking error** `H₁`. Source: arXiv:2104.07040v1, `eq:error`. -/
noncomputable def errorTerm : Operator L :=
  ∑ j : Fin L, (matterMinus j * matterMinus (j + 1) + matterPlus j * matterPlus (j + 1) +
    ((2 / spinNorm : ℝ) : ℂ) • linkX j)

variable (L) in
/-- **The Hamiltonian** `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j`.
Source: arXiv:2104.07040v1, `eq:faulty` and `eq:LinearProtection`. -/
noncomputable def hamiltonian (J a μ g lam V : ℝ) : Operator L :=
  idealHamiltonian L J a μ g + (lam : ℂ) • errorTerm L +
    (V : ℂ) • ∑ j : Fin L, ((-1) ^ ((j : ℕ) + 1) : ℂ) • gaussOperator j

/-- The time evolution `e^{iHt} A e^{-iHt}` of an observable. -/
noncomputable def evolve (H : Operator L) (t : ℝ) (A : Operator L) : Operator L :=
  NormedSpace.exp ((Complex.I * t) • H) * A * NormedSpace.exp (-(Complex.I * t) • H)

/-- A state satisfies Gauss's law: `G_j ψ = 0` for every site `j`. -/
def IsGaugeInvariant (ψ : Config L → ℂ) : Prop := ∀ j, gaussOperator j *ᵥ ψ = 0

/-- A state is normalized. -/
def IsNormalized (ψ : Config L → ℂ) : Prop := star ψ ⬝ᵥ ψ = 1

/-- The gauge violation `L⁻¹ Σ_j ⟨ψ| e^{iHt} G_j² e^{-iHt} |ψ⟩` at the time `t`. -/
noncomputable def violation (H : Operator L) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  (1 / L) * ∑ j : Fin L, (star ψ ⬝ᵥ evolve H t (gaussOperator j ^ 2) *ᵥ ψ).re

/-- **The gauge violation** `ε(t)` of the source, the mean over the times up to `t`.
Source: arXiv:2104.07040v1, `eq:violation`. -/
noncomputable def meanViolation (H : Operator L) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  (1 / t) * ∫ s in (0 : ℝ)..t, violation H ψ s

end

/-! ### Comparison with the library -/

section Bridge

variable {L : ℕ}

theorem matterPlus_eq (j : Fin L) : matterPlus j = LGT.QuantumLinkRing.matterMove j true := by
  ext a b
  rw [LGT.QuantumLinkRing.matterMove, LGT.QuantumLinkRing.moveMatrix, matterPlus, Matrix.of_apply,
    Matrix.of_apply, LGT.QuantumLinkRing.setMatter]
  cases b.2 j <;> simp [eq_comm]

theorem matterMinus_eq (j : Fin L) : matterMinus j = LGT.QuantumLinkRing.matterMove j false := by
  rw [matterMinus, matterPlus_eq, LGT.QuantumLinkRing.conjTranspose_matterMove, Bool.not_true]

theorem linkPlus_eq (j : Fin L) : linkPlus j = LGT.QuantumLinkRing.linkMove j true := by
  ext a b
  rw [LGT.QuantumLinkRing.linkMove, LGT.QuantumLinkRing.moveMatrix, linkPlus, Matrix.of_apply,
    Matrix.of_apply, LGT.QuantumLinkRing.setLink]
  cases b.1 j <;> simp [eq_comm]

theorem linkMinus_eq (j : Fin L) : linkMinus j = LGT.QuantumLinkRing.linkMove j false := by
  rw [linkMinus, linkPlus_eq, LGT.QuantumLinkRing.conjTranspose_linkMove, Bool.not_true]

variable [NeZero L]

theorem gaussOperator_eq (j : Fin L) : gaussOperator j = LGT.QuantumLinkRing.gaussOp j := rfl

theorem hamiltonian_eq (J a μ g lam V : ℝ) :
    hamiltonian L J a μ g lam V = LGT.QuantumLinkRing.faultyHamiltonian L J a μ g lam V := by
  have h1 : idealHamiltonian L J a μ g = LGT.QuantumLinkRing.hamiltonian L J a μ g := by
    simp only [idealHamiltonian, pairTerm, matterMinus_eq, linkPlus_eq]
    rfl
  have h2 : errorTerm L = LGT.QuantumLinkRing.errorTerm L := by
    simp only [errorTerm, matterMinus_eq, matterPlus_eq, linkX, linkMinus_eq, linkPlus_eq]
    rfl
  rw [hamiltonian, h1, h2, LGT.QuantumLinkRing.faultyHamiltonian, Complex.coe_smul]
  rfl

omit [NeZero L] in
theorem evolve_eq (H : Operator L) (t : ℝ) (A : Operator L) :
    evolve H t A = LGT.PeriodicAverage.flow H t A := by
  have h (s : ℝ) : (Complex.I * s) • H = s • (Complex.I • H) := by
    rw [mul_comm, mul_smul, Complex.coe_smul]
  rw [evolve, LGT.PeriodicAverage.flow, h, ← h (-t), Complex.ofReal_neg, mul_neg]

theorem violation_eq (H : Operator L) (ψ : Config L → ℂ) (t : ℝ) :
    violation H ψ t = LGT.QuantumLinkRing.gaugeViolation H ψ t := by
  simp only [violation, evolve_eq, pow_two]
  rfl

theorem meanViolation_eq (H : Operator L) (ψ : Config L → ℂ) (t : ℝ) :
    meanViolation H ψ t = LGT.QuantumLinkRing.meanGaugeViolation H ψ t := by
  simp only [meanViolation, violation_eq]
  rfl

omit [NeZero L] in
theorem isNormalized_iff (ψ : Config L → ℂ) : IsNormalized ψ ↔ ‖WithLp.toLp 2 ψ‖ = 1 := by
  have h : star ψ ⬝ᵥ ψ = ((‖WithLp.toLp 2 ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by simp [← Complex.conj_mul']
  rw [IsNormalized, h, Complex.ofReal_eq_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

end Bridge

/-! ### The theorems -/

/-- **Protection for times of the order `V`, uniformly in the volume.** For all parameters there are
constants `C` and `V₀` such that for every number `L` of sites, every `V ≥ V₀` and every time `t`
each generator `G_k` changes by at most `C (1 + |t|) / V` in the operator norm, and the violation of
every normalized gauge-invariant state is at most `C (1 + |t|) / V`. -/
theorem protection_up_to_order_V (J a μ g lam : ℝ) :
    ∃ C V₀ : ℝ, 0 < V₀ ∧ ∀ (L : ℕ) [NeZero L] (V : ℝ), V₀ ≤ V → ∀ t : ℝ,
      (∀ k : Fin L, ‖evolve (hamiltonian L J a μ g lam V) t (gaussOperator k) - gaussOperator k‖ ≤
        C * (1 + |t|) / V) ∧
      ∀ ψ : Config L → ℂ, IsGaugeInvariant ψ → IsNormalized ψ →
        violation (hamiltonian L J a μ g lam V) ψ t ≤ C * (1 + |t|) / V := by
  obtain ⟨C, V₀, -, hV₀, h⟩ :=
    LGT.QuantumLinkRing.exists_noncompliant_protection J a μ g lam
  refine ⟨C, V₀, hV₀, fun L _ V hV t ↦ ?_⟩
  simp only [hamiltonian_eq, evolve_eq, violation_eq, isNormalized_iff]
  exact h L V hV t

/-- **No protection beyond times of the order `V / λ²`.** On the ring with six sites there are a
normalized gauge-invariant state `ψ` and constants `s, c > 0`, none of which depends on a parameter,
such that for all parameters with `λ ≠ 0` and all large `V` the violation is at least `c` at all
times between `s V / (2 λ²)` and `s V / λ²`, and its mean `ε(t)` is at least `c / 2` at
`t = s V / λ²`. -/
theorem no_protection_beyond_order_V : ∃ (ψ : Config 6 → ℂ) (s c : ℝ),
    IsGaugeInvariant ψ ∧ IsNormalized ψ ∧ 0 < s ∧ 0 < c ∧
      ∀ J a μ g lam : ℝ, lam ≠ 0 → ∃ V₀ : ℝ, ∀ V, V₀ ≤ V →
        (∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
          c ≤ violation (hamiltonian 6 J a μ g lam V) ψ t) ∧
        c / 2 ≤ meanViolation (hamiltonian 6 J a μ g lam V) ψ (s * V / lam ^ 2) := by
  obtain ⟨s, c, hs, hc, h⟩ := LGT.QuantumLinkRing.exists_le_gaugeViolation
  refine ⟨LGT.QuantumLinkRing.resonantState, s, c,
    LGT.QuantumLinkRing.isGaugeInvariant_resonantState,
    (isNormalized_iff _).2 LGT.QuantumLinkRing.norm_resonantState, hs, hc,
    fun J a μ g lam hlam ↦ ?_⟩
  obtain ⟨V₀, -, h⟩ := h J a μ g lam hlam
  simp only [hamiltonian_eq, violation_eq, meanViolation_eq]
  exact ⟨V₀, h⟩

end LGTComparator.NoncompliantProtection
