/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.Action
import LGTLean.Net.Leakage.SecondOrderResonance

/-!
# Protection of the `ℤ₂` gauge symmetry by local pseudogenerators

The model of Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2,
`manuscript.tex`, Section `sec:1DZ2LGT`: hard-core bosons on the sites `1, …, L` of an open chain
and `ℤ₂` gauge fields on the links,
```
H₀ = J Σ_{j<L} (a†_j τᶻ_{j,j+1} a_{j+1} + h.c.) - h Σ_j τˣ_{j,j+1},
G_j = (-1)^{n_j} τˣ_{j-1,j} τˣ_{j,j+1},
H₁ = Σ_{j<L} [ α₁ a†_j τ⁺_{j,j+1} a_{j+1} + α₂ a†_j τ⁻_{j,j+1} a_{j+1} + h.c.
               + (α₃ n_j - α₄ n_{j+1}) τᶻ_{j,j+1} ],
W_j = τˣ_{j-1,j} τˣ_{j,j+1} + 2 n_j.
```
The *local pseudogenerator* `W_j` (`eq:pseudoGen`, for the target value `g_j = 1`) has the value `1`
exactly where `G_j` has (`LGT.Z2Pseudogenerator.pseudoVal_eq_one_iff`). The protected faulty theory
is `H₀ + λ H₁ + V Σ_j c_j (W_j - 1)`, with the sequence `c_j = (6 (-1)^j + 5) / 11`, which is not
compliant.

The configurations are those of `LGT.QuantumLinkRing.Config`, as in
`LGTLean/Models/Z2Staircase/Defs.lean`: the links are written in the eigenbasis of `τˣ`. The site
`j` of the source is `j - 1` here, and the link `j` joins the sites `j` and `j + 1`. The source does
not say what `τˣ_{0,1}` in `G_1` is on the open chain with `L` links. Here it has the fixed
value `1`. No term of `H₀` or `H₁` acts on this link.

## Main definitions

* `LGT.Z2Pseudogenerator.hamiltonian`, `LGT.Z2Pseudogenerator.errorTerm`,
  `LGT.Z2Pseudogenerator.gaussVal`, `LGT.Z2Pseudogenerator.pseudoVal`,
  `LGT.Z2Pseudogenerator.sequence`, `LGT.Z2Pseudogenerator.faulty`,
  `LGT.Z2Pseudogenerator.violation`, `LGT.Z2Pseudogenerator.meanViolation`.

## Main results

* `LGT.Z2Pseudogenerator.pseudoVal_eq_one_iff`.
* `LGT.Z2Pseudogenerator.total_mulVec` — the action on integer wave functions.
-/

open Finset ManyBody Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ} [NeZero L]

/-- **The Hamiltonian `H₀`** on the open chain. -/
def hamiltonian (L : ℕ) [NeZero L] (J h : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, ((if (j : ℕ) + 1 < L then (J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ)
    else 0) - (h : ℂ) • tauX j)

/-- **The gauge-breaking error `H₁`.** Source: arXiv:2108.02203v2, `eq:H1`. -/
def errorTerm (L : ℕ) [NeZero L] (α₁ α₂ α₃ α₄ : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, if (j : ℕ) + 1 < L then errorHop α₁ α₂ j + (errorHop α₁ α₂ j)ᴴ +
    ((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)) * tauZ j else 0

/-- The product of `τˣ` on the two links of the site `j`; the link before the first site has the
value `1`. -/
def linkProduct (j : Fin L) (b : Config L) : ℤ :=
  (if (j : ℕ) = 0 then 1 else sgn (b.1 (j - 1))) * sgn (b.1 j)

/-- **The eigenvalue of the generator `G_j`.** Source: arXiv:2108.02203v2, `eq:Gj`. -/
def gaussVal (j : Fin L) (b : Config L) : ℤ := sgn (!b.2 j) * linkProduct j b

/-- **The eigenvalue of the local pseudogenerator `W_j`** for the target value `1`. Source:
arXiv:2108.02203v2, `eq:pseudoGen`. -/
def pseudoVal (j : Fin L) (b : Config L) : ℤ := linkProduct j b + 2 * (b.2 j).toNat

/-- **The defining property of a local pseudogenerator**: it has the target value exactly where the
generator has it. Source: arXiv:2108.02203v2, `eq:LPGdef`. -/
theorem pseudoVal_eq_one_iff (j : Fin L) (b : Config L) : pseudoVal j b = 1 ↔ gaussVal j b = 1 := by
  rw [pseudoVal, gaussVal, linkProduct]
  split_ifs
  · cases b.1 j <;> cases b.2 j <;> simp [sgn]
  · cases b.1 (j - 1) <;> cases b.1 j <;> cases b.2 j <;> simp [sgn]

/-- **The sequence of the source**, `c_j = (6 (-1)^j + 5) / 11` for `j = 1, …, L`, times `11`. -/
def sequence (j : Fin L) : ℤ := 6 * (-1) ^ ((j : ℕ) + 1) + 5

/-- `11 Σ_j c_j (W_j - 1)`. -/
def protectionVal (b : Config L) : ℤ := ∑ j, sequence j * (pseudoVal j b - 1)

/-- The value of the protection term `Σ_j c_j (W_j - 1)`. -/
def protection (b : Config L) : ℝ := (protectionVal b : ℝ) / 11

/-- **The faulty theory with protection**, `H₀ + λ H₁ + V Σ_j c_j (W_j - 1)`. -/
def faulty (L : ℕ) [NeZero L] (J h α₁ α₂ α₃ α₄ lam V : ℝ) : Matrix (Config L) (Config L) ℂ :=
  hamiltonian L J h + (lam : ℂ) • errorTerm L α₁ α₂ α₃ α₄ + V • diagonalReal protection

/-- **The gauge violation at the time `t`**, `1 - (1/L) Σ_j ⟨G_j⟩`. The source takes its mean over
the time (`eq:viol`). -/
def violation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  1 - (1 / L) * ∑ b, (∑ j, (gaussVal j b : ℝ)) * ‖(exp ((-t) • (Complex.I • H)) *ᵥ ψ) b‖ ^ 2

/-- **The mean of the gauge violation over `[0, T]`.** Source: arXiv:2108.02203v2, `eq:viol`. -/
def meanViolation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, violation H ψ t

omit [NeZero L] in
theorem commute_number_tauZ (j k : Fin L) : Commute (number j) (tauZ k) := by
  have h : ∀ v, Commute (number j) (linkMove k v) := fun v ↦ by
    rw [commute_iff_eq]
    ext a b
    rw [number, diagonal_mul, mul_diagonal, linkMove, moveMatrix, of_apply]
    by_cases h1 : setLink k v b = some a
    · have h2 : a.2 = b.2 := by
        rw [setLink] at h1
        split_ifs at h1
        rw [← Option.some.inj h1]
      rw [h2, mul_comm]
    · rw [ite_eq_right h1, mul_zero, zero_mul]
  exact (h true).add_right (h false)

omit [NeZero L] in
theorem isHermitian_number (j : Fin L) : (number j).IsHermitian := by
  rw [Matrix.IsHermitian, number, diagonal_conjTranspose]
  congr 1
  funext b
  rw [Pi.star_apply]
  split_ifs <;> simp

omit [NeZero L] in
theorem isHermitian_tauX (j : Fin L) : (tauX j).IsHermitian := by
  rw [Matrix.IsHermitian, tauX, diagonal_conjTranspose]
  congr 1
  funext b
  rw [Pi.star_apply]
  split_ifs <;> simp

omit [NeZero L] in
theorem isHermitian_tauZ (j : Fin L) : (tauZ j).IsHermitian := by
  rw [Matrix.IsHermitian, tauZ, conjTranspose_add, conjTranspose_linkMove, conjTranspose_linkMove,
    add_comm]
  rfl

omit [NeZero L] in
private theorem isHermitian_real_smul (x : ℝ) {A : Matrix (Config L) (Config L) ℂ}
    (hA : A.IsHermitian) : ((x : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_hamiltonian (J h : ℝ) : (hamiltonian L J h).IsHermitian := by
  rw [Matrix.IsHermitian, hamiltonian, conjTranspose_sum]
  refine sum_congr rfl fun j _ ↦ Matrix.IsHermitian.sub ?_ (isHermitian_real_smul h
    (isHermitian_tauX j))
  split_ifs
  · exact isHermitian_real_smul J (Matrix.isHermitian_add_transpose_self _)
  · exact Matrix.isHermitian_zero

theorem isHermitian_errorTerm (α₁ α₂ α₃ α₄ : ℝ) : (errorTerm L α₁ α₂ α₃ α₄).IsHermitian := by
  rw [Matrix.IsHermitian, errorTerm, conjTranspose_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have h : (if (j : ℕ) + 1 < L then errorHop α₁ α₂ j + (errorHop α₁ α₂ j)ᴴ +
      ((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)) * tauZ j else 0).IsHermitian := by
    split_ifs
    · refine (Matrix.isHermitian_add_transpose_self _).add ?_
      have h1 := (isHermitian_real_smul α₃ (isHermitian_number j)).sub
        (isHermitian_real_smul α₄ (isHermitian_number (j + 1)))
      rw [Matrix.IsHermitian, conjTranspose_mul, h1.eq, (isHermitian_tauZ j).eq]
      exact (((commute_number_tauZ j j).smul_left _).sub_left
        ((commute_number_tauZ (j + 1) j).smul_left _)).eq.symm
    · exact Matrix.isHermitian_zero
  exact h

/-! ### The action on integer wave functions -/

/-- The integer actions of the six parts of `H₀ + λ H₁`: the hopping, `Σ_j τˣ`, and the parts of
`α₁`, …, `α₄`, the first two of these with a factor `2`. -/
def partAct (g : Config L → ℤ) (a : Config L) : Fin 6 → ℤ
  | 0 => ∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (flipAct j) (flipAct j) g a else 0
  | 1 => fieldAct g a
  | 2 => ∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (pmAct j true) (pmAct j false) g a else 0
  | 3 => ∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (pmAct j false) (pmAct j true) g a else 0
  | 4 => ∑ j : Fin L, if (j : ℕ) + 1 < L ∧ a.2 j then flipAct j g a else 0
  | 5 => -∑ j : Fin L, if (j : ℕ) + 1 < L ∧ a.2 (j + 1) then flipAct j g a else 0

/-- The combination of the six parts with the parameters. -/
def combine (J h α₁ α₂ α₃ α₄ lam : ℝ) (v : Fin 6 → ℤ) : ℝ :=
  J * v 0 - h * v 1 + lam * (α₁ / 2 * v 2 + α₂ / 2 * v 3 + α₃ * v 4 + α₄ * v 5)

theorem hopWith_tauPM_mulVec (j : Fin L) (v : Bool) (g : Config L → ℤ) :
    (hopWith j (tauPM j v) + (hopWith j (tauPM j v))ᴴ) *ᵥ toC g =
      (1 / 2 : ℂ) • toC (pairAct j (pmAct j v) (pmAct j (!v)) g) := by
  have h1 : hopWith j (tauPM j v) = (1 / 2 : ℂ) • hopWith j ((2 : ℂ) • tauPM j v) := by
    rw [hopWith, hopWith, mul_smul_comm, smul_mul_assoc, smul_smul, one_div,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h2 : ((1 / 2 : ℂ) • hopWith j ((2 : ℂ) • tauPM j v))ᴴ =
      (1 / 2 : ℂ) • (hopWith j ((2 : ℂ) • tauPM j v))ᴴ := by
    rw [conjTranspose_smul]
    simp
  have h3 : ∀ g, ((2 : ℂ) • tauPM j v)ᴴ *ᵥ toC g = toC (pmAct j (!v) g) := fun g ↦ by
    rw [conjTranspose_smul, conjTranspose_tauPM, ← two_smul_tauPM_mulVec j (!v)]
    simp
  rw [h1, h2, ← smul_add, smul_mulVec, hopWith_add_mulVec (two_smul_tauPM_mulVec j v) h3]

/-- **The Hamiltonian with the error on an integer wave function.** -/
theorem total_mulVec (J h α₁ α₂ α₃ α₄ lam : ℝ) (g : Config L → ℤ) (a : Config L) :
    ((hamiltonian L J h + (lam : ℂ) • errorTerm L α₁ α₂ α₃ α₄) *ᵥ toC g) a =
      (combine J h α₁ α₂ α₃ α₄ lam (partAct g a) : ℂ) := by
  have h0 : ∀ j : Fin L, (((if (j : ℕ) + 1 < L then
      (J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) else 0) - (h : ℂ) • tauX j) *ᵥ
        toC g) a =
      J * ((if (j : ℕ) + 1 < L then pairAct j (flipAct j) (flipAct j) g a else 0 : ℤ) : ℂ) -
        h * ((sgn (a.1 j) * g a : ℤ) : ℂ) := fun j ↦ by
    rw [sub_mulVec, smul_mulVec, tauX_mulVec]
    split_ifs
    · rw [smul_mulVec, hopWith_add_mulVec (tauZ_mulVec j)
        (by rw [(isHermitian_tauZ j).eq]; exact tauZ_mulVec j)]
      rfl
    · rw [zero_mulVec, Int.cast_zero, mul_zero]
      rfl
  have h1 : ∀ j : Fin L, ((if (j : ℕ) + 1 < L then errorHop α₁ α₂ j + (errorHop α₁ α₂ j)ᴴ +
      ((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1)) * tauZ j else 0) *ᵥ toC g) a =
      α₁ / 2 * ((if (j : ℕ) + 1 < L then pairAct j (pmAct j true) (pmAct j false) g a
          else 0 : ℤ) : ℂ) +
        α₂ / 2 * ((if (j : ℕ) + 1 < L then pairAct j (pmAct j false) (pmAct j true) g a
          else 0 : ℤ) : ℂ) +
        α₃ * ((if (j : ℕ) + 1 < L ∧ a.2 j then flipAct j g a else 0 : ℤ) : ℂ) -
        α₄ * ((if (j : ℕ) + 1 < L ∧ a.2 (j + 1) then flipAct j g a else 0 : ℤ) : ℂ) := fun j ↦ by
    by_cases hj : (j : ℕ) + 1 < L
    · have e : errorHop α₁ α₂ j + (errorHop α₁ α₂ j)ᴴ =
          (α₁ : ℂ) • (hopWith j (tauPM j true) + (hopWith j (tauPM j true))ᴴ) +
            (α₂ : ℂ) • (hopWith j (tauPM j false) + (hopWith j (tauPM j false))ᴴ) := by
        rw [errorHop, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_ofReal]
        module
      simp only [hj, ite_true, true_and]
      rw [e, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hopWith_tauPM_mulVec,
        hopWith_tauPM_mulVec, ← mulVec_mulVec, tauZ_mulVec, sub_mulVec, smul_mulVec, smul_mulVec,
        number, number]
      simp only [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, Pi.sub_apply, toC, smul_eq_mul,
        Bool.not_true, Bool.not_false]
      split_ifs <;> push_cast <;> ring
    · simp [hj]
  rw [add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, hamiltonian, errorTerm, sum_mulVec,
    sum_mulVec, Finset.sum_apply, Finset.sum_apply, sum_congr rfl fun j _ ↦ h0 j,
    sum_congr rfl fun j _ ↦ h1 j]
  have p0 : (∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (flipAct j) (flipAct j) g a else 0) =
    partAct g a 0 := rfl
  have p1 : ∑ j : Fin L, sgn (a.1 j) * g a = partAct g a 1 := (sum_mul _ _ _).symm
  have p2 : (∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (pmAct j true) (pmAct j false) g a
    else 0) = partAct g a 2 := rfl
  have p3 : (∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (pmAct j false) (pmAct j true) g a
    else 0) = partAct g a 3 := rfl
  have p4 : (∑ j : Fin L, if (j : ℕ) + 1 < L ∧ a.2 j then flipAct j g a else 0) =
    partAct g a 4 := rfl
  have p5 : (∑ j : Fin L, if (j : ℕ) + 1 < L ∧ a.2 (j + 1) then flipAct j g a else 0) =
    -partAct g a 5 := (neg_neg _).symm
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, smul_eq_mul, ← Int.cast_sum, combine, p0,
    p1, p2, p3, p4, p5]
  push_cast
  ring

end Z2Pseudogenerator

end LGT

end
