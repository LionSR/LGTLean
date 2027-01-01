/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear gauge protection with the noncompliant sequence `c_j = (-1)^{j+1}`

Van Damme, Lang, Hauke and Halimeh, arXiv:2104.07040v1, study a `U(1)` quantum link model with
matter on a ring of `L` sites. A small error `λ H₁` breaks the gauge symmetry, and the term
`V Σ_j c_j G_j`, linear in the generators `G_j` of Gauss's law, protects it. For the noncompliant
sequence `c_j = (-1)^{j+1}` the source says that "no analytic proof of a renormalized gauge theory
up to a timescale exponential in `V` exists".

For the link spin `1/2` two statements on `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j` are given:

* the gauge symmetry is protected for times of the order `V`, uniformly in the volume;
* for `L = 6` there is one gauge-invariant state for which the violation is of order one at a time
  of the order `V / λ²`, for all large `V`. So there is no protection for longer times that holds
  for all gauge-invariant initial states.

**Scope.** The source has an arbitrary link spin `S`; here `S = 1/2`. The second statement is about
the worst case over the initial states; the initial product state used in the numerics of the source
is not covered. The sites are `0, …, L - 1`, where `0` is the site `L` of the source. The sign
`(-1)^j` is well defined on the ring for even `L`.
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

/-! ### The statements -/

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
  sorry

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
  sorry

end LGTComparator.NoncompliantProtection
