/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColourSinglet.Flux
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Hamiltonian in the colour-singlet basis: coefficients and penalties

In the colour-singlet basis of Sala, Shi, Kühn, Bañuls, Demler and Cirac the mass and
colour-electric term `W₀` is diagonal, `μ Σ_k (-1)^k n_k + Σ_k j_k (j_k + 1)` with the flux
`j_k = j_0 + Σ_{l ≤ k} q_l` determined by the configuration, and the hopping term has the matrix
elements of the table of the source. This file proves:

* the diagonal of `W₀` on a configuration, with the electric energy `Σ_k j_k (j_k + 1)` written
  through twice the fluxes;
* the matrix elements `(-1)^{j_k - j_{k-1} - ½} √((2j_k + 1)/(2j_{k-1} + 1))` of the table are the
  constants `c⁺_{k-1} = √((2j + 2)/(2j + 1))` for `j_k = j_{k-1} + ½` and
  `c⁻_{k-1} = -√(2j/(2j + 1))` for `j_k = j_{k-1} - ½` of the operator form of the hopping term;
* the penalties vanish exactly on the intended sectors: `P₁ = λ₁ Σ_k Θ(-j_k)` on the physical
  configurations (`j_k ≥ 0`), `P₂ = λ₂ (Σ_k n_k - N)²` on those with `N` fermions, and
  `P₃ = λ₃ (Σ_k q_k)²` on those with `j_N = j_0`.

The isometry `M_loc` that reconstructs the full state, and the derivation of the table from the
Clebsch–Gordan coefficients, are not formalized here.

Source: arXiv:1707.06434v2, appendix `app:hamiltonian` (lines 381–449, equations
`mass_flux_operator_dimless_newbasis` and `hopping_dimless_newbasis`) and appendix
`app:penalties` (lines 451–470).

## Main definitions

* `LGT.ColourSinglet.reducedW0` — the diagonal of `W₀`.
* `LGT.ColourSinglet.tableCoeff`, `LGT.ColourSinglet.cPlus`, `LGT.ColourSinglet.cMinus`.
* `LGT.ColourSinglet.penalty₁`, `LGT.ColourSinglet.penalty₂`, `LGT.ColourSinglet.penalty₃`.
-/

namespace LGT

namespace ColourSinglet

open Finset

variable {N : ℕ}

/-- The diagonal of `W₀ = μ Σ_k (-1)^k n_k + Σ_{k=1}^{N-1} j_k (j_k + 1)` on a configuration, with
the sites numbered from `1` as in the source and `j_k = twiceFlux k / 2`.
Source: arXiv:1707.06434v2, `mass_flux_operator_dimless_newbasis`. -/
noncomputable def reducedW0 (μ : ℝ) (twiceJ₀ : ℤ) (α : Configuration N) : ℝ :=
  μ * ∑ k : Fin N, (-1 : ℝ) ^ ((k : ℕ) + 1) * (α k).occupation +
    ∑ k ∈ Finset.Ioo 0 N, ((twiceFlux twiceJ₀ α k : ℝ) / 2) * ((twiceFlux twiceJ₀ α k : ℝ) / 2 + 1)

/-- The electric energy of a link is `j(j + 1) = ((2j + 1)² - 1)/4`, so that `W₀` is the mass
term plus `Σ_k ((2j_k + 1)² - 1)/4`. -/
theorem reducedW0_eq (μ : ℝ) (twiceJ₀ : ℤ) (α : Configuration N) :
    reducedW0 μ twiceJ₀ α = μ * ∑ k : Fin N, (-1 : ℝ) ^ ((k : ℕ) + 1) * (α k).occupation +
      ∑ k ∈ Finset.Ioo 0 N, (((twiceFlux twiceJ₀ α k : ℝ) + 1) ^ 2 - 1) / 4 := by
  unfold reducedW0
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `c⁺ = √((2j + 2)/(2j + 1))` in terms of `t = 2j`. Source: arXiv:1707.06434v2, lines 446–448. -/
noncomputable def cPlus (t : ℤ) : ℝ :=
  Real.sqrt (((t : ℝ) + 2) / ((t : ℝ) + 1))

/-- `c⁻ = -√(2j/(2j + 1))` in terms of `t = 2j`. Source: arXiv:1707.06434v2, lines 446–448. -/
noncomputable def cMinus (t : ℤ) : ℝ :=
  -Real.sqrt ((t : ℝ) / ((t : ℝ) + 1))

/-- The matrix element of the table, `(-1)^{j_k - j_{k-1} - ½} √((2j_k + 1)/(2j_{k-1} + 1))`, in
terms of `t = 2j_{k-1}` and `t' = 2j_k` with `t' - t = ±1`.
Source: arXiv:1707.06434v2, `tab:transitions_no_gauge`. -/
noncomputable def tableCoeff (t t' : ℤ) : ℝ :=
  (if t' = t + 1 then 1 else -1) * Real.sqrt (((t' : ℝ) + 1) / ((t : ℝ) + 1))

/-- **The table and the operator form agree**: for `j_k = j_{k-1} + ½` the matrix element is
`c⁺_{k-1}`. -/
theorem tableCoeff_add_one (t : ℤ) : tableCoeff t (t + 1) = cPlus t := by
  unfold tableCoeff cPlus
  simp only [ite_true, one_mul, Int.cast_add, Int.cast_one]
  congr 1
  ring

/-- **The table and the operator form agree**: for `j_k = j_{k-1} - ½` the matrix element is
`c⁻_{k-1}`. -/
theorem tableCoeff_sub_one (t : ℤ) : tableCoeff t (t - 1) = cMinus t := by
  unfold tableCoeff cMinus
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  simp only [Int.cast_sub, Int.cast_one, sub_add_cancel, neg_one_mul]

/-- The penalty `P₁ = lam₁ Σ_{k=1}^N Θ(-j_k)`, with `Θ(x) = 1` for `x > 0` and `0` otherwise.
Source: arXiv:1707.06434v2, lines 453–456. -/
noncomputable def penalty₁ (lam₁ : ℝ) (twiceJ₀ : ℤ) (α : Configuration N) : ℝ :=
  lam₁ * ∑ k ∈ Finset.Icc 1 N, if twiceFlux twiceJ₀ α k < 0 then 1 else 0

/-- **`P₁` vanishes exactly on the physical configurations**, for `j_0 ≥ 0` and `lam₁ > 0`. -/
theorem penalty₁_eq_zero_iff {lam₁ : ℝ} (hlam : 0 < lam₁) {twiceJ₀ : ℤ} (h₀ : 0 ≤ twiceJ₀)
    (α : Configuration N) : penalty₁ lam₁ twiceJ₀ α = 0 ↔ IsPhysical twiceJ₀ α := by
  unfold penalty₁ IsPhysical
  rw [mul_eq_zero, or_iff_right hlam.ne', Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ by split_ifs <;> norm_num)]
  constructor
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using h₀
    · have := h k (Finset.mem_Icc.mpr ⟨hk0, hk⟩)
      split_ifs at this with h'
      · norm_num at this
      · exact not_lt.mp h'
  · intro h k hk
    simp [not_lt.mpr (h k (Finset.mem_Icc.mp hk).2)]

/-- The penalty `P₂ = lam₂ (Σ_k n_k - N)²`. Source: arXiv:1707.06434v2, lines 459–462. -/
noncomputable def penalty₂ (lam₂ : ℝ) (α : Configuration N) : ℝ :=
  lam₂ * ((∑ k, ((α k).occupation : ℝ)) - N) ^ 2

/-- **`P₂` vanishes exactly on the configurations with `N` fermions**, for `lam₂ ≠ 0`. -/
theorem penalty₂_eq_zero_iff {lam₂ : ℝ} (hlam : lam₂ ≠ 0) (α : Configuration N) :
    penalty₂ lam₂ α = 0 ↔ ∑ k, (α k).occupation = N := by
  unfold penalty₂
  rw [mul_eq_zero, or_iff_right hlam, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- The penalty `P₃ = lam₃ (Σ_k q_k)²`. Source: arXiv:1707.06434v2, lines 465–468. -/
noncomputable def penalty₃ (lam₃ : ℝ) (α : Configuration N) : ℝ :=
  lam₃ * ((∑ k, ((α k).twiceCharge : ℝ)) / 2) ^ 2

/-- **`P₃` vanishes exactly on the configurations with `j_N = j_0`**, for `lam₃ ≠ 0`. -/
theorem penalty₃_eq_zero_iff {lam₃ : ℝ} (hlam : lam₃ ≠ 0) (twiceJ₀ : ℤ) (α : Configuration N) :
    penalty₃ lam₃ α = 0 ↔ twiceFlux twiceJ₀ α N = twiceJ₀ := by
  unfold penalty₃
  rw [mul_eq_zero, or_iff_right hlam, pow_eq_zero_iff two_ne_zero, div_eq_zero_iff,
    or_iff_left two_ne_zero, twiceFlux, add_eq_left]
  have : (Finset.univ.filter fun p : Fin N ↦ p.val < N) = Finset.univ := by
    ext p
    simp
  rw [this]
  exact_mod_cast Iff.rfl

end ColourSinglet

end LGT
