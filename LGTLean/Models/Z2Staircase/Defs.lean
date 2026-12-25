/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.Defs
import LGTLean.Net.Leakage.OddObservable

/-!
# The `ℤ₂` gauge theory with hard-core bosons on a ring and its gauge-breaking error

This file writes down the model of Halimeh and Hauke, arXiv:2004.07254v2: hard-core bosons `a_j` on
the sites of a ring and a spin with the Pauli matrices `τ` on every link, with
```
H₀ = Σ_j [ J_a (a†_j τᶻ_{j,j+1} a_{j+1} + h.c.) - J_f τˣ_{j,j+1} ],
G_j = 1 - (-1)^j τˣ_{j-1,j} e^{iπ n_j} τˣ_{j,j+1},
H₁ = Σ_j [ c₁ a†_j τ⁺_{j,j+1} a_{j+1} + c₂ a†_j τ⁻_{j,j+1} a_{j+1} + h.c.
           + n_j (c₃ τᶻ_{j,j+1} - c₄ τᶻ_{j-1,j}) ]
```
(`eq:H0`, `eq:Gauss`, `eq:H1` of `prethPRB.tex`), with arbitrary real `c₁, …, c₄`. The configurations
are those of `LGT.QuantumLink.Config`: the links are written in the eigenbasis of `τˣ`, where `true`
is the eigenvalue `1`, and `true` at a site is an occupied site. The sites are `0, …, L - 1`, where
`0` is the site `L` of the source, and `L` is even.

**The translation by one site** commutes with `H₀` and with `H₁`, and because of the sign `(-1)^j` it
exchanges the two eigenvalues `0` and `2` of the generators: `S G_j = (2 - G_{j+1}) S`
(`LGT.Z2Staircase.translation_mul_gaussOp`). The source notes the symmetry of the spectra of `H₀`
between the sectors.

## Main definitions

* `LGT.Z2Staircase.hamiltonian`, `LGT.Z2Staircase.errorTerm`, `LGT.Z2Staircase.gaussOp`.
* `LGT.Z2Staircase.translation`.

## Main results

* `LGT.Z2Staircase.commute_translation_total`, `LGT.Z2Staircase.translation_mul_gaussOp`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLink

variable {L : ℕ}

/-! ### The operators -/

/-- `τˣ` on the link `j`. -/
def tauX (j : Fin L) : Matrix (Config L) (Config L) ℂ := diagonal fun b ↦ if b.1 j then 1 else -1

/-- `τᶻ` on the link `j`, which exchanges the two eigenvectors of `τˣ`. -/
def tauZ (j : Fin L) : Matrix (Config L) (Config L) ℂ := linkMove j true + linkMove j false

/-- `τ^±= (τˣ ± i τʸ) / 2` with `i τʸ = τᶻ τˣ`, the sign `+` for `true`. -/
def tauPM (j : Fin L) (v : Bool) : Matrix (Config L) (Config L) ℂ :=
  (1 / 2 : ℂ) • (tauX j + (if v then 1 else -1 : ℂ) • (tauZ j * tauX j))

/-- The occupation of the site `j`. -/
def number (j : Fin L) : Matrix (Config L) (Config L) ℂ := diagonal fun b ↦ if b.2 j then 1 else 0

/-- The parity `e^{iπ n_j}`. -/
def sitePar (j : Fin L) : Matrix (Config L) (Config L) ℂ := diagonal fun b ↦ if b.2 j then -1 else 1

variable [NeZero L]

/-- The hopping `a†_j X a_{j+1}` with an operator `X` on the link. -/
def hopWith (j : Fin L) (X : Matrix (Config L) (Config L) ℂ) : Matrix (Config L) (Config L) ℂ :=
  matterMove j true * X * matterMove (j + 1) false

/-- **The Hamiltonian `H₀`.** Source: arXiv:2004.07254v2, `eq:H0`. -/
def hamiltonian (L : ℕ) [NeZero L] (Ja Jf : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, ((Ja : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) - (Jf : ℂ) • tauX j)

/-- **The generator of the gauge transformations at `j`.** Source: arXiv:2004.07254v2,
`eq:Gauss`. -/
def gaussOp (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  1 - ((-1) ^ (j : ℕ) : ℂ) • (tauX (j - 1) * sitePar j * tauX j)

/-- The assisted hops of the error on the link `j`. -/
def errorHop (c₁ c₂ : ℝ) (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  (c₁ : ℂ) • hopWith j (tauPM j true) + (c₂ : ℂ) • hopWith j (tauPM j false)

/-- **The gauge-breaking error `H₁`.** Source: arXiv:2004.07254v2, `eq:H1`. -/
def errorTerm (L : ℕ) [NeZero L] (c₁ c₂ c₃ c₄ : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, (errorHop c₁ c₂ j + (errorHop c₁ c₂ j)ᴴ +
    number j * ((c₃ : ℂ) • tauZ j - (c₄ : ℂ) • tauZ (j - 1)))

/-! ### The translation by one site -/

/-- The translation of a configuration by one site. -/
def shift : Config L ≃ Config L where
  toFun b := (fun l ↦ b.1 (l - 1), fun j ↦ b.2 (j - 1))
  invFun b := (fun l ↦ b.1 (l + 1), fun j ↦ b.2 (j + 1))
  left_inv b := by simp
  right_inv b := by simp

/-- The translation by one site as a matrix. -/
def translation (L : ℕ) [NeZero L] : Matrix (Config L) (Config L) ℂ :=
  moveMatrix fun b ↦ some (shift b)

theorem conjTranspose_translation :
    (translation L)ᴴ = moveMatrix fun b : Config L ↦ some (shift.symm b) :=
  conjTranspose_moveMatrix fun a b ↦ by
    rw [Option.some_inj, Option.some_inj, Equiv.symm_apply_eq]
    exact eq_comm

theorem translation_mem_unitary : translation L ∈ unitary (Matrix (Config L) (Config L) ℂ) := by
  have h1 : (moveMatrix fun b : Config L ↦ some b) = 1 := by
    ext a b
    rw [moveMatrix, of_apply, Matrix.one_apply]
    simp [eq_comm]
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_translation, translation,
    moveMatrix_mul, moveMatrix_mul]
  simp only [Option.bind_some, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact ⟨h1, h1⟩

private theorem update_shift (f : Fin L → Bool) (j : Fin L) (v : Bool) :
    (fun l ↦ Function.update f j v (l - 1)) = Function.update (fun l ↦ f (l - 1)) (j + 1) v := by
  funext l
  by_cases h : l = j + 1
  · subst h
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne fun e ↦ h (sub_eq_iff_eq_add.mp e)]

private theorem translation_mul_moveMatrix {f g : Config L → Option (Config L)}
    (h : ∀ b, (f b).map shift = g (shift b)) :
    translation L * moveMatrix f = moveMatrix g * translation L := by
  rw [translation, moveMatrix_mul, moveMatrix_mul]
  refine congrArg _ (funext fun b ↦ ?_)
  rw [Option.bind_some, ← h]
  cases f b <;> rfl

theorem translation_mul_matterMove (j : Fin L) (v : Bool) :
    translation L * matterMove j v = matterMove (j + 1) v * translation L :=
  translation_mul_moveMatrix fun b ↦ by
    simp only [setMatter, shift, Equiv.coe_fn_mk, add_sub_cancel_right]
    split_ifs
    · rfl
    · simp [update_shift]

theorem translation_mul_linkMove (j : Fin L) (v : Bool) :
    translation L * linkMove j v = linkMove (j + 1) v * translation L :=
  translation_mul_moveMatrix fun b ↦ by
    simp only [setLink, shift, Equiv.coe_fn_mk, add_sub_cancel_right]
    split_ifs
    · rfl
    · simp [update_shift]

theorem translation_mul_diagonal {d d' : Config L → ℂ} (h : ∀ b, d b = d' (shift b)) :
    translation L * diagonal d = diagonal d' * translation L := by
  ext a b
  rw [mul_diagonal, diagonal_mul, translation, moveMatrix, of_apply]
  split_ifs with h1
  · rw [h, Option.some.inj h1, mul_comm]
  · simp

theorem translation_mul_tauX (j : Fin L) :
    translation L * tauX j = tauX (j + 1) * translation L :=
  translation_mul_diagonal fun b ↦ by simp [shift]

theorem translation_mul_tauZ (j : Fin L) :
    translation L * tauZ j = tauZ (j + 1) * translation L := by
  rw [tauZ, tauZ, mul_add, add_mul, translation_mul_linkMove, translation_mul_linkMove]

theorem translation_mul_number (j : Fin L) :
    translation L * number j = number (j + 1) * translation L :=
  translation_mul_diagonal fun b ↦ by simp [shift]

theorem translation_mul_sitePar (j : Fin L) :
    translation L * sitePar j = sitePar (j + 1) * translation L :=
  translation_mul_diagonal fun b ↦ by simp [shift]

/-- Products of translated operators. -/
private theorem translation_mul_mul {X X' Y Y' : Matrix (Config L) (Config L) ℂ}
    (hX : translation L * X = X' * translation L) (hY : translation L * Y = Y' * translation L) :
    translation L * (X * Y) = X' * Y' * translation L := by
  rw [← mul_assoc, hX, mul_assoc, hY, mul_assoc]

/-- Adjoints of translated operators. -/
private theorem translation_mul_conjTranspose {X X' : Matrix (Config L) (Config L) ℂ}
    (hX : translation L * X = X' * translation L) :
    translation L * Xᴴ = X'ᴴ * translation L := by
  have hU := Unitary.mem_iff.mp (translation_mem_unitary (L := L))
  rw [star_eq_conjTranspose] at hU
  have h1 := congrArg conjTranspose hX
  rw [conjTranspose_mul, conjTranspose_mul] at h1
  calc translation L * Xᴴ = translation L * (Xᴴ * (translation L)ᴴ) * translation L := by
        rw [mul_assoc, mul_assoc, hU.1, mul_one]
    _ = _ := by rw [h1, ← mul_assoc, hU.2, one_mul]

theorem translation_mul_tauPM (j : Fin L) (v : Bool) :
    translation L * tauPM j v = tauPM (j + 1) v * translation L := by
  rw [tauPM, tauPM, mul_smul_comm, mul_add, translation_mul_tauX, mul_smul_comm,
    translation_mul_mul (translation_mul_tauZ j) (translation_mul_tauX j), smul_mul_assoc, add_mul,
    smul_mul_assoc]

theorem translation_mul_hopWith (j : Fin L) {X X' : Matrix (Config L) (Config L) ℂ}
    (hX : translation L * X = X' * translation L) :
    translation L * hopWith j X = hopWith (j + 1) X' * translation L :=
  translation_mul_mul (translation_mul_mul (translation_mul_matterMove j true) hX)
    (translation_mul_matterMove (j + 1) false)

/-- **The Hamiltonian is invariant under the translation by one site.** -/
theorem commute_translation_hamiltonian (Ja Jf : ℝ) :
    Commute (translation L) (hamiltonian L Ja Jf) := by
  rw [commute_iff_eq, hamiltonian, mul_sum, sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight 1) fun j : Fin L ↦ _ * translation L]
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 := translation_mul_hopWith j (translation_mul_tauZ j)
  rw [mul_sub, mul_smul_comm, mul_add, h1, translation_mul_conjTranspose h1, mul_smul_comm,
    translation_mul_tauX, Equiv.coe_addRight, sub_mul, smul_mul_assoc, add_mul, smul_mul_assoc]

/-- **The error is invariant under the translation by one site.** -/
theorem commute_translation_errorTerm (c₁ c₂ c₃ c₄ : ℝ) :
    Commute (translation L) (errorTerm L c₁ c₂ c₃ c₄) := by
  rw [commute_iff_eq, errorTerm, mul_sum, sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight 1) fun j : Fin L ↦ _ * translation L]
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 : translation L * errorHop c₁ c₂ j = errorHop c₁ c₂ (j + 1) * translation L := by
    rw [errorHop, errorHop, mul_add, mul_smul_comm, mul_smul_comm,
      translation_mul_hopWith j (translation_mul_tauPM j true),
      translation_mul_hopWith j (translation_mul_tauPM j false), add_mul, smul_mul_assoc,
      smul_mul_assoc]
  have h2 : translation L * tauZ (j - 1) = tauZ (j + 1 - 1) * translation L := by
    rw [translation_mul_tauZ, sub_add_cancel, add_sub_cancel_right]
  have h3 : translation L * ((c₃ : ℂ) • tauZ j - (c₄ : ℂ) • tauZ (j - 1)) =
      ((c₃ : ℂ) • tauZ (j + 1) - (c₄ : ℂ) • tauZ (j + 1 - 1)) * translation L := by
    rw [mul_sub, mul_smul_comm, mul_smul_comm, h2, translation_mul_tauZ, sub_mul, smul_mul_assoc,
      smul_mul_assoc]
  rw [mul_add, mul_add, h1, translation_mul_conjTranspose h1,
    translation_mul_mul (translation_mul_number j) h3, Equiv.coe_addRight, add_mul, add_mul]

theorem commute_translation_total (Ja Jf c₁ c₂ c₃ c₄ lam : ℝ) :
    Commute (translation L) (hamiltonian L Ja Jf + (lam : ℂ) • errorTerm L c₁ c₂ c₃ c₄) :=
  (commute_translation_hamiltonian Ja Jf).add_right
    ((commute_translation_errorTerm c₁ c₂ c₃ c₄).smul_right _)

omit [NeZero L] in
/-- The sign `(-1)^j` alternates around a ring of even length. -/
theorem neg_one_pow_add_one [NeZero L] (hL : Even L) (j : Fin L) :
    ((-1) ^ ((j + 1 : Fin L) : ℕ) : ℂ) = -(-1) ^ (j : ℕ) := by
  have h1 : ((j + 1 : Fin L) : ℕ) = ((j : ℕ) + 1) % L := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have h2 : ∀ n, ((-1) ^ (n % L) : ℂ) = (-1) ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n L, pow_add, pow_mul, hL.neg_one_pow, one_pow, one_mul]
  rw [h1, h2, pow_succ]
  ring

/-- **The translation exchanges the two eigenvalues of the generators**:
`S G_j = (2 - G_{j+1}) S`. -/
theorem translation_mul_gaussOp (hL : Even L) (j : Fin L) :
    translation L * gaussOp j = (2 - gaussOp (j + 1)) * translation L := by
  have h2 : translation L * tauX (j - 1) = tauX (j + 1 - 1) * translation L := by
    rw [translation_mul_tauX, sub_add_cancel, add_sub_cancel_right]
  rw [gaussOp, gaussOp, mul_sub, mul_one, mul_smul_comm,
    translation_mul_mul (translation_mul_mul h2 (translation_mul_sitePar j)) (translation_mul_tauX j),
    neg_one_pow_add_one hL, sub_mul, sub_mul, two_mul, one_mul, smul_mul_assoc, neg_smul]
  abel

end Z2Staircase

end LGT

end
