/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import QICLean.Algebra.SpinCover.Basic

/-!
# The two-colour fermion site in spin language

The Jordan–Wigner transformation of Steinhardt used by Kühn, Zohar, Cirac and Bañuls maps the
two colours `r, g` of a staggered fermion site to two spins, the spin up `|↑⟩` (index `0`)
being the occupied state:
`ψ_{r,n} = i [Π_{l<n} (iσ^z_{r,l})(iσ^z_{g,l})] σ^-_{r,n}`,
`ψ_{g,n} = -[Π_{l<n} (iσ^z_{r,l})(iσ^z_{g,l})] σ^z_{r,n} σ^-_{g,n}`.
The string element of a site is `(iσ^z_r)(iσ^z_g) = -σ^z_r σ^z_g`. This file proves, on the
four-dimensional space of one site:

* the on-site operators `ψ_r = i σ^-_r`, `ψ_g = -σ^z_r σ^-_g` satisfy the canonical
  anticommutation relations and anticommute with the string element, which squares to one;
* `ψ†_a ψ_a = (σ^z_a + 1)/2`, the form of the mass term;
* the charges `Q^α = ½ ψ† σ^α ψ` have the spin forms of the source, and
  `(Q^α)² = ⅛(1 - σ^z_r σ^z_g)` for every `α`;
* for a hop between neighbouring sites `n`, `n + 1`, where the strings of the sites before `n`
  cancel, the operator `ψ†_{a,n} ψ_{b,n+1}` is `(ψ†_a τ)_n ⊗ (ψ_b)_{n+1}`, and these are the four
  spin terms of the Hamiltonian of the source (`hop_rr`, `hop_rg`, `hop_gr`, `hop_gg`).

The reduction of `ψ†_x ψ_y` to `(ψ†τ)_x ψ_y` for neighbouring sites is
`LGT.GaugeSystem.jwCreation_mul_jwAnnihilation_of_covBy`.

Source: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, appendix `app:spin_formulation`
(lines 243–277), the transformation `jordan_wigner_trafo` and the spin Hamiltonian.

## Main definitions

* `LGT.SpinSite.ψr`, `LGT.SpinSite.ψg`, `LGT.SpinSite.τ`, `LGT.SpinSite.charge`.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace SpinSite

/-- The space of one site: two spins, `r` first. -/
abbrev Idx := Fin 2 × Fin 2

/-- `σ^+ = |↑⟩⟨↓|`. -/
def σp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `σ^- = |↓⟩⟨↑|`. -/
def σm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The on-site annihilation operator of the red fermion, `i σ^-_r`. -/
def ψr : Matrix Idx Idx ℂ := Complex.I • (σm ⊗ₖ 1)

/-- The on-site annihilation operator of the green fermion, `-σ^z_r σ^-_g`. -/
def ψg : Matrix Idx Idx ℂ := -(SpinCover.pauli 2 ⊗ₖ σm)

/-- The two colours. -/
def ψ : Fin 2 → Matrix Idx Idx ℂ := ![ψr, ψg]

/-- The string element `(iσ^z_r)(iσ^z_g) = -σ^z_r σ^z_g`. -/
def τ : Matrix Idx Idx ℂ := -(SpinCover.pauli 2 ⊗ₖ (SpinCover.pauli 2))

/-- The charge `Q^α = ½ Σ_{ab} ψ†_a σ^α_{ab} ψ_b`. -/
noncomputable def charge (α : Fin 3) : Matrix Idx Idx ℂ :=
  (1 / 2 : ℂ) • ∑ a, ∑ b, SpinCover.pauli α a b • ((ψ a)ᴴ * ψ b)

/-- Entrywise verification of identities of matrices on one site. -/
macro "site_ext" : tactic =>
  `(tactic| (ext ⟨i, j⟩ ⟨k, l⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    fin_cases l <;>
    simp [ψr, ψg, ψ, τ, σp, σm, SpinCover.pauli_two, SpinCover.pauli, charge, kroneckerMap_apply,
        Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, conjTranspose_apply,
      Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq, Complex.conj_I]) <;> (try norm_num)))

/-- **Canonical anticommutation relations**, `{ψ_a, ψ_b} = 0`. -/
theorem ψ_anticomm (a b : Fin 2) : ψ a * ψ b + ψ b * ψ a = 0 := by
  fin_cases a <;> fin_cases b <;> site_ext

/-- **Canonical anticommutation relations**, `{ψ_a, ψ†_b} = δ_{ab}`. -/
theorem ψ_anticomm_dag (a b : Fin 2) :
    ψ a * (ψ b)ᴴ + (ψ b)ᴴ * ψ a = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> site_ext

theorem τ_mul_self : τ * τ = 1 := by
  site_ext

/-- The string element anticommutes with the fermions of its site. -/
theorem τ_anticomm (a : Fin 2) : τ * ψ a = -(ψ a * τ) := by
  fin_cases a <;> site_ext

/-- **The mass term**: `ψ†_r ψ_r = (σ^z_r + 1)/2` and `ψ†_g ψ_g = (σ^z_g + 1)/2`. -/
theorem number_r : (ψ 0)ᴴ * ψ 0 = (1 / 2 : ℂ) • (SpinCover.pauli 2 ⊗ₖ 1 + 1) := by
  site_ext

theorem number_g : (ψ 1)ᴴ * ψ 1 = (1 / 2 : ℂ) • (1 ⊗ₖ (SpinCover.pauli 2) + 1) := by
  site_ext

/-- **The charges in spin language**: `Q^x = ½(-iσ^+_r σ^-_g + iσ^-_r σ^+_g)`,
`Q^y = -½(σ^+_r σ^-_g + σ^-_r σ^+_g)`, `Q^z = ¼(σ^z_r - σ^z_g)`. -/
theorem charge_x : charge 0 = (1 / 2 : ℂ) • (-Complex.I • (σp ⊗ₖ σm) + Complex.I • (σm ⊗ₖ σp)) := by
  site_ext

theorem charge_y : charge 1 = -(1 / 2 : ℂ) • (σp ⊗ₖ σm + σm ⊗ₖ σp) := by
  site_ext

theorem charge_z :
    charge 2 = (1 / 4 : ℂ) • (SpinCover.pauli 2 ⊗ₖ 1 - 1 ⊗ₖ (SpinCover.pauli 2)) := by
  site_ext

/-- **`(Q^α)² = ⅛(1 - σ^z_r σ^z_g)` for every `α`**. Source: arXiv:1505.04441, appendix
`app:spin_formulation`. -/
theorem charge_sq (α : Fin 3) : charge α * charge α = (1 / 8 : ℂ) • (1
    - SpinCover.pauli 2 ⊗ₖ (SpinCover.pauli 2)) := by
  fin_cases α
  · change charge 0 * charge 0 = _
    rw [charge_x]
    site_ext
  · change charge 1 * charge 1 = _
    rw [charge_y]
    site_ext
  · change charge 2 * charge 2 = _
    rw [charge_z]
    site_ext

/-- The factor at the first site of a hop: `ψ†_r τ = -i σ^+_r σ^z_g`. -/
theorem dag_r_mul_τ : (ψ 0)ᴴ * τ = -Complex.I • (σp ⊗ₖ (SpinCover.pauli 2)) := by
  site_ext

/-- The factor at the first site of a hop: `ψ†_g τ = -σ^+_g`. -/
theorem dag_g_mul_τ : (ψ 1)ᴴ * τ = (-1 : ℂ) • (1 ⊗ₖ σp) := by
  site_ext

/-- The factor at the second site of a hop: `ψ_g = -σ^z_r σ^-_g`. -/
theorem ψ_g : ψ 1 = (-1 : ℂ) • (SpinCover.pauli 2 ⊗ₖ σm) := by
  site_ext

/-- The factor at the second site of a hop: `ψ_r = i σ^-_r`. -/
theorem ψ_r : ψ 0 = Complex.I • (σm ⊗ₖ 1) := rfl

/-- **The hopping terms in spin language**: `ψ†_{a,n} ψ_{b,n+1} = (ψ†_a τ)_n ⊗ (ψ_b)_{n+1}` is
`σ^+_{r,n} σ^z_{g,n} σ^-_{r,n+1}` for `r → r`. Source: arXiv:1505.04441, the spin Hamiltonian
of `app:spin_formulation`. -/
theorem hop_rr : ((ψ 0)ᴴ * τ) ⊗ₖ ψ 0 = (σp ⊗ₖ (SpinCover.pauli 2)) ⊗ₖ (σm ⊗ₖ 1) := by
  rw [dag_r_mul_τ, ψ_r, smul_kronecker, kronecker_smul, smul_smul]
  simp

/-- `i σ^+_{r,n} σ^z_{g,n} σ^z_{r,n+1} σ^-_{g,n+1}` for `r → g`. -/
theorem hop_rg : ((ψ 0)ᴴ * τ) ⊗ₖ ψ 1 = Complex.I •
    ((σp ⊗ₖ (SpinCover.pauli 2)) ⊗ₖ (SpinCover.pauli 2 ⊗ₖ σm)) := by
  rw [dag_r_mul_τ, ψ_g, smul_kronecker, kronecker_smul, smul_smul]
  simp

/-- `-i σ^+_{g,n} σ^-_{r,n+1}` for `g → r`. -/
theorem hop_gr : ((ψ 1)ᴴ * τ) ⊗ₖ ψ 0 = -Complex.I • ((1 ⊗ₖ σp) ⊗ₖ (σm ⊗ₖ 1)) := by
  rw [dag_g_mul_τ, ψ_r, smul_kronecker, kronecker_smul, smul_smul]
  simp

/-- `σ^+_{g,n} σ^z_{r,n+1} σ^-_{g,n+1}` for `g → g`. -/
theorem hop_gg : ((ψ 1)ᴴ * τ) ⊗ₖ ψ 1 = (1 ⊗ₖ σp) ⊗ₖ (SpinCover.pauli 2 ⊗ₖ σm) := by
  rw [dag_g_mul_τ, ψ_g, smul_kronecker, kronecker_smul, smul_smul]
  simp

end SpinSite

end LGT
