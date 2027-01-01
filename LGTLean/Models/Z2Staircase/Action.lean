/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.Defs

/-!
# The action of the operators of the `ℤ₂` gauge theory on integer wave functions

The hopping term, the field term and the four parts of the gauge-breaking error of
`LGTLean/Models/Z2Staircase/Defs.lean` have integer matrix elements, up to a factor `1/2`. This file
writes their action on a wave function with integer values as a function that the kernel can
evaluate (`LGT.Z2Staircase.hamiltonian_mulVec`, `LGT.Z2Staircase.errorTerm_mulVec`).

## Main definitions

* `LGT.Z2Staircase.hopAct`, `LGT.Z2Staircase.fieldAct`, `LGT.Z2Staircase.errorAct`.

## Main results

* `LGT.Z2Staircase.hamiltonian_mulVec`, `LGT.Z2Staircase.errorTerm_mulVec`.
-/

open Finset ManyBody Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLinkRing

variable {L : ℕ}

/-- A wave function with integer values as a complex one. -/
def toC (g : Config L → ℤ) : Config L → ℂ := fun a ↦ (g a : ℂ)

/-! ### The moves -/

/-- The action of `matterMove j v`. -/
def matterAct (j : Fin L) (v : Bool) (g : Config L → ℤ) (a : Config L) : ℤ :=
  if a.2 j = v then g (a.1, Function.update a.2 j (!v)) else 0

/-- The action of `τᶻ`. -/
def flipAct (j : Fin L) (g : Config L → ℤ) (a : Config L) : ℤ :=
  g (Function.update a.1 j (!a.1 j), a.2)

/-- The eigenvalue of `τˣ`. -/
def sgn : Bool → ℤ
  | true => 1
  | false => -1

theorem sgn_not (x : Bool) : sgn (!x) = -sgn x := by cases x <;> rfl

/-- The action of `2 τ^±`. -/
def pmAct (j : Fin L) (v : Bool) (g : Config L → ℤ) (a : Config L) : ℤ :=
  sgn (a.1 j) * g a + sgn v * flipAct j (fun c ↦ sgn (c.1 j) * g c) a

theorem moveMatrix_mulVec_toC {f h : Config L → Option (Config L)}
    (hf : ∀ a b, f b = some a ↔ h a = some b) (g : Config L → ℤ) (a : Config L) :
    (moveMatrix f *ᵥ toC g) a = (((h a).elim 0 g : ℤ) : ℂ) := by
  rw [mulVec, dotProduct]
  simp only [moveMatrix, of_apply, hf, ite_mul, one_mul, zero_mul]
  cases h a with
  | none => simp
  | some c => simp [toC]

theorem matterMove_mulVec (j : Fin L) (v : Bool) (g : Config L → ℤ) :
    matterMove j v *ᵥ toC g = toC (matterAct j v g) := by
  funext a
  rw [matterMove, moveMatrix_mulVec_toC fun a b ↦ setMatter_eq_some_iff j v a b, toC, matterAct,
    setMatter]
  cases v <;> cases a.2 j <;> simp

theorem tauZ_mulVec (j : Fin L) (g : Config L → ℤ) : tauZ j *ᵥ toC g = toC (flipAct j g) := by
  funext a
  rw [tauZ, add_mulVec, Pi.add_apply, linkMove, linkMove,
    moveMatrix_mulVec_toC fun a b ↦ setLink_eq_some_iff j true a b,
    moveMatrix_mulVec_toC fun a b ↦ setLink_eq_some_iff j false a b, toC, flipAct, setLink, setLink]
  cases h : a.1 j <;> simp

theorem tauX_mulVec (j : Fin L) (g : Config L → ℤ) :
    tauX j *ᵥ toC g = toC fun a ↦ sgn (a.1 j) * g a := by
  funext a
  rw [tauX, mulVec_diagonal, toC, toC]
  cases a.1 j <;> simp [sgn]

theorem two_smul_tauPM_mulVec (j : Fin L) (v : Bool) (g : Config L → ℤ) :
    ((2 : ℂ) • tauPM j v) *ᵥ toC g = toC (pmAct j v g) := by
  rw [tauPM, smul_smul, mul_one_div_cancel two_ne_zero, one_smul, add_mulVec, smul_mulVec,
    ← mulVec_mulVec, tauX_mulVec, tauZ_mulVec]
  funext a
  simp only [toC, pmAct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases v <;> simp [sgn]

theorem conjTranspose_tauPM (j : Fin L) (v : Bool) : (tauPM j v)ᴴ = tauPM j (!v) := by
  have hX : (tauX j)ᴴ = tauX j := by
    rw [tauX, diagonal_conjTranspose]
    congr 1
    funext b
    rw [Pi.star_apply]
    split_ifs <;> simp
  have hZ : (tauZ j)ᴴ = tauZ j := by
    rw [tauZ, conjTranspose_add, conjTranspose_linkMove, conjTranspose_linkMove, add_comm]
    rfl
  have hXZ : tauX j * tauZ j = -(tauZ j * tauX j) := by
    refine Matrix.ext_of_mulVec_single fun c ↦ ?_
    have h : (Pi.single c 1 : Config L → ℂ) = toC fun a ↦ if a = c then 1 else 0 := by
      funext a
      simp [toC, Pi.single_apply]
    rw [h, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, tauZ_mulVec, tauX_mulVec, tauX_mulVec,
      tauZ_mulVec]
    funext a
    simp only [toC, flipAct, Pi.neg_apply, Function.update_self]
    cases a.1 j <;> simp only [sgn, Bool.not_true, Bool.not_false] <;> split_ifs <;> simp
  rw [tauPM, tauPM, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    hX, hZ, hXZ]
  cases v <;> simp

/-! ### The Hamiltonian and the error -/

variable [NeZero L]

/-- The action of `a†_j X a_{j+1} + a†_{j+1} Y a_j`, for actions `X`, `Y` on the link. -/
def pairAct (j : Fin L) (X Y : (Config L → ℤ) → Config L → ℤ) (g : Config L → ℤ)
    (a : Config L) : ℤ :=
  matterAct j true (X (matterAct (j + 1) false g)) a +
    matterAct (j + 1) true (Y (matterAct j false g)) a

theorem hopWith_add_mulVec {j : Fin L} {M : Matrix (Config L) (Config L) ℂ}
    {X Y : (Config L → ℤ) → Config L → ℤ} (hX : ∀ g, M *ᵥ toC g = toC (X g))
    (hY : ∀ g, Mᴴ *ᵥ toC g = toC (Y g)) (g : Config L → ℤ) :
    (hopWith j M + (hopWith j M)ᴴ) *ᵥ toC g = toC (pairAct j X Y g) := by
  rw [hopWith, conjTranspose_mul, conjTranspose_mul, conjTranspose_matterMove,
    conjTranspose_matterMove, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, matterMove_mulVec, hX, matterMove_mulVec, Bool.not_true, matterMove_mulVec, hY,
    Bool.not_false, matterMove_mulVec]
  funext a
  simp [toC, pairAct]

/-- The action of the hopping term `Σ_j (a†_j τᶻ a_{j+1} + h.c.)`. -/
def hopAct (g : Config L → ℤ) (a : Config L) : ℤ :=
  ∑ j : Fin L, pairAct j (flipAct j) (flipAct j) g a

/-- The action of `Σ_j τˣ_{j,j+1}`. -/
def fieldAct (g : Config L → ℤ) (a : Config L) : ℤ := (∑ j : Fin L, sgn (a.1 j)) * g a

/-- The actions of the four parts of the error, those of `c₁` and `c₂` with a factor `2`. -/
def errorAct : Fin 4 → (Config L → ℤ) → Config L → ℤ
  | 0 => fun g a ↦ ∑ j : Fin L, pairAct j (pmAct j true) (pmAct j false) g a
  | 1 => fun g a ↦ ∑ j : Fin L, pairAct j (pmAct j false) (pmAct j true) g a
  | 2 => fun g a ↦ ∑ j : Fin L, if a.2 j then flipAct j g a else 0
  | 3 => fun g a ↦ -∑ j : Fin L, if a.2 j then flipAct (j - 1) g a else 0

/-- The Hamiltonian `H₀` on an integer wave function. -/
theorem hamiltonian_mulVec (Ja Jf : ℝ) (g : Config L → ℤ) (a : Config L) :
    (hamiltonian L Ja Jf *ᵥ toC g) a = Ja * (hopAct g a : ℂ) - Jf * (fieldAct g a : ℂ) := by
  have hZ : ∀ j : Fin L, (tauZ j)ᴴ = tauZ j := fun j ↦ by
    rw [tauZ, conjTranspose_add, conjTranspose_linkMove, conjTranspose_linkMove, add_comm]
    rfl
  rw [hamiltonian, sum_mulVec, Finset.sum_apply]
  have h : ∀ j : Fin L, (((Ja : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) -
      (Jf : ℂ) • tauX j) *ᵥ toC g) a = Ja * (pairAct j (flipAct j) (flipAct j) g a : ℂ) -
        Jf * ((sgn (a.1 j) * g a : ℤ) : ℂ) := fun j ↦ by
    rw [sub_mulVec, smul_mulVec, smul_mulVec,
      hopWith_add_mulVec (tauZ_mulVec j) (by rw [hZ]; exact tauZ_mulVec j), tauX_mulVec]
    rfl
  rw [sum_congr rfl fun j _ ↦ h j, sum_sub_distrib, ← mul_sum, ← mul_sum, hopAct, fieldAct, sum_mul]
  push_cast
  rfl

/-- The error `H₁` on an integer wave function. -/
theorem errorTerm_mulVec (c₁ c₂ c₃ c₄ : ℝ) (g : Config L → ℤ) (a : Config L) :
    (errorTerm L c₁ c₂ c₃ c₄ *ᵥ toC g) a = c₁ / 2 * (errorAct 0 g a : ℂ) +
      c₂ / 2 * (errorAct 1 g a : ℂ) + c₃ * (errorAct 2 g a : ℂ) + c₄ * (errorAct 3 g a : ℂ) := by
  have hpm : ∀ (j : Fin L) (v : Bool), (hopWith j (tauPM j v) + (hopWith j (tauPM j v))ᴴ) *ᵥ toC g =
      (1 / 2 : ℂ) • toC (pairAct j (pmAct j v) (pmAct j (!v)) g) := fun j v ↦ by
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
  rw [errorTerm, sum_mulVec, Finset.sum_apply]
  have h : ∀ j : Fin L, ((errorHop c₁ c₂ j + (errorHop c₁ c₂ j)ᴴ +
      number j * ((c₃ : ℂ) • tauZ j - (c₄ : ℂ) • tauZ (j - 1))) *ᵥ toC g) a =
      c₁ / 2 * (pairAct j (pmAct j true) (pmAct j false) g a : ℂ) +
        c₂ / 2 * (pairAct j (pmAct j false) (pmAct j true) g a : ℂ) +
        c₃ * ((if a.2 j then flipAct j g a else 0 : ℤ) : ℂ) -
        c₄ * ((if a.2 j then flipAct (j - 1) g a else 0 : ℤ) : ℂ) := fun j ↦ by
    have h1 : errorHop c₁ c₂ j + (errorHop c₁ c₂ j)ᴴ =
        (c₁ : ℂ) • (hopWith j (tauPM j true) + (hopWith j (tauPM j true))ᴴ) +
          (c₂ : ℂ) • (hopWith j (tauPM j false) + (hopWith j (tauPM j false))ᴴ) := by
      rw [errorHop, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal]
      module
    rw [h1, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hpm, hpm, ← mulVec_mulVec,
      sub_mulVec, smul_mulVec, smul_mulVec, tauZ_mulVec, tauZ_mulVec, number]
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, Pi.sub_apply, toC, smul_eq_mul,
      Bool.not_true, Bool.not_false]
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl fun j _ ↦ h j]
  simp only [errorAct, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  push_cast
  ring

end Z2Staircase

end LGT

end
