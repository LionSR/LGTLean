/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpinOneExchange
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The rates of the exchange of atoms that give an `XXZ` interaction

For the exchange matrix `h` of `LGTLean.Realization.SpinOneExchange` with the rates and energies

`t_± = ¼ √(U₀ (24λ - 5ε)(ε + 24λ)/(6ε))`, `t₀ = Ω √(3 U₀ (24λ - 5ε)/(2ε (ε + 24λ)))`,
`U₂ = (¼ - 6λ/ε) U₀`, `δ = -12λ - ε`,

the part of `h` symmetric under the exchange of the two sites, together with one sixth of the
local term `(δ/2) S_z²` of each site, is, for an unordered pair of sites,

`2λ S_z S_z' + Ω (S_x S_x' + S_y S_y') + 2K`

with an explicit remainder `K` (`LGT.SpinOneBoson.halfPair_eq`). The remainder is not of the order
`ε` alone: up to `O(ε)`, `2K = Ω²/(4λ) (2 - S_z² - S_z'²)`
(`LGT.SpinOneBoson.norm_remainder_sub_le`).

The interaction energy `U₀ + U₂` of two atoms with total spin two is negative
(`LGT.SpinOneBoson.quintetEnergy_neg`): the states with one atom on every site are not the ground
states of the interaction.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 148–173.
-/

namespace LGT

namespace SpinOneBoson

open scoped Kronecker

/-- The rate `t_±`. Source: arXiv:1204.6574, line 157. -/
noncomputable def ratePM (U₀ l ε : ℝ) : ℝ :=
  1 / 4 * √(U₀ * (24 * l - 5 * ε) * (ε + 24 * l) / (6 * ε))

/-- The rate `t₀` of the diagonal links. Source: arXiv:1204.6574, line 159. -/
noncomputable def rateZero (U₀ l ε Ω : ℝ) : ℝ :=
  Ω * √(3 * U₀ * (24 * l - 5 * ε) / (2 * ε * (ε + 24 * l)))

/-- The rates of the three components, in the order `m = -1, 0, 1`. -/
noncomputable def rates (U₀ l ε Ω : ℝ) : Fin 3 → ℝ :=
  ![ratePM U₀ l ε, rateZero U₀ l ε Ω, ratePM U₀ l ε]

/-- The spin-dependent interaction `U₂ = z U₀`, `z = ¼ - 6λ/ε`. Source: arXiv:1204.6574,
line 163. -/
noncomputable def spinEnergy (U₀ l ε : ℝ) : ℝ :=
  (1 / 4 - 6 * l / ε) * U₀

variable {U₀ l ε : ℝ} (Ω : ℝ)

theorem quintetEnergy_eq (hε : 0 < ε) :
    U₀ + spinEnergy U₀ l ε = -(U₀ * (24 * l - 5 * ε) / (4 * ε)) := by
  rw [spinEnergy]
  field_simp
  ring

/-- **Two atoms with total spin two have a negative interaction energy.** -/
theorem quintetEnergy_neg (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    U₀ + spinEnergy U₀ l ε < 0 := by
  rw [quintetEnergy_eq hε, neg_lt_zero]
  have := sub_pos.mpr hl
  positivity

theorem singletEnergy_eq (hε : 0 < ε) :
    U₀ - 2 * spinEnergy U₀ l ε = U₀ * (24 * l + ε) / (2 * ε) := by
  rw [spinEnergy]
  field_simp
  ring

theorem singletEnergy_pos (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    0 < U₀ - 2 * spinEnergy U₀ l ε := by
  rw [singletEnergy_eq hε]
  have : 0 < l := by linarith
  positivity

theorem ratePM_mul_self (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    ratePM U₀ l ε * ratePM U₀ l ε =
      U₀ * (24 * l - 5 * ε) * (ε + 24 * l) / (96 * ε) := by
  have h1 := sub_pos.mpr hl
  have h2 : 0 < l := by linarith
  rw [ratePM, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  field_simp
  norm_num

theorem rateZero_mul_self (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    rateZero U₀ l ε Ω * rateZero U₀ l ε Ω =
      Ω ^ 2 * (3 * U₀ * (24 * l - 5 * ε) / (2 * ε * (ε + 24 * l))) := by
  have h1 := sub_pos.mpr hl
  have h2 : 0 < l := by linarith
  rw [rateZero, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  ring

theorem ratePM_mul_rateZero (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    ratePM U₀ l ε * rateZero U₀ l ε Ω = Ω * (U₀ * (24 * l - 5 * ε) / (8 * ε)) := by
  have h1 := sub_pos.mpr hl
  have h2 : 0 < l := by linarith
  have h3 : √(U₀ * (24 * l - 5 * ε) * (ε + 24 * l) / (6 * ε)) *
      √(3 * U₀ * (24 * l - 5 * ε) / (2 * ε * (ε + 24 * l))) =
        U₀ * (24 * l - 5 * ε) / (2 * ε) := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)]
    field_simp
    norm_num
  rw [ratePM, rateZero, show ∀ a b c d : ℝ, a * b * (c * d) = a * c * (b * d) by intros; ring, h3]
  ring

/-- The products of the rates. -/
noncomputable def rateProducts (U₀ l ε Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := U₀ * (24 * l - 5 * ε) * (ε + 24 * l) / (96 * ε)
  let z := Ω ^ 2 * (3 * U₀ * (24 * l - 5 * ε) / (2 * ε * (ε + 24 * l)))
  let m := Ω * (U₀ * (24 * l - 5 * ε) / (8 * ε))
  !![p, m, p; m, z, m; p, m, p]

theorem rates_mul_rates (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) (a b : Fin 3) :
    rates U₀ l ε Ω a * rates U₀ l ε Ω b = rateProducts U₀ l ε Ω a b := by
  have hp := ratePM_mul_self hU hε hl
  have hz := rateZero_mul_self Ω hU hε hl
  have hm := ratePM_mul_rateZero Ω hU hε hl
  have hm' := (mul_comm _ _).trans hm
  fin_cases a <;> fin_cases b <;> first | exact hp | exact hz | exact hm | exact hm'

/-- One half of the exchange matrix and of its image under the exchange of the two sites. -/
noncomputable def symmetrized (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1 / 2 : ℂ) • (M + M.submatrix Prod.swap Prod.swap)

/-- The matrix of `S_x S_x' + S_y S_y' = ½ (S₊ S₋' + S₋ S₊')`. -/
noncomputable def planar : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1 / 2 : ℂ) • (spinP ⊗ₖ spinM + spinM ⊗ₖ spinP)

/-- The matrix of `S_z² + S_z'²`. -/
noncomputable def squares : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (spinZ * spinZ) ⊗ₖ 1 + 1 ⊗ₖ (spinZ * spinZ)

/-- **The remainder** `K`, for one half of an unordered pair. -/
noncomputable def remainder (l ε Ω : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  fun a c ↦ (match a, c with
    | (0, 2), (2, 0) | (2, 0), (0, 2) => ε / 12
    | (0, 1), (0, 1) | (1, 0), (1, 0) | (2, 1), (2, 1) | (1, 2), (1, 2) =>
        -ε / 48 + 3 * Ω ^ 2 / (ε + 24 * l)
    | (1, 1), (1, 1) => Ω ^ 2 * (144 * l + 18 * ε) / (ε + 24 * l) ^ 2
    | (1, 1), (0, 2) | (1, 1), (2, 0) | (0, 2), (1, 1) | (2, 0), (1, 1) =>
        -(Ω * ε / (ε + 24 * l))
    | _, _ => 0 : ℝ)

/-- The entries of `LGT.SpinOneBoson.halfPair_eq` in the row of `(a, b)`. -/
private def RowEq (U₀ l ε Ω : ℝ) (a : Fin 3) : Prop :=
  ∀ b c d, (symmetrized (exchangeMatrix (rates U₀ l ε Ω)
      ((-(4 * ε / (U₀ * (24 * l - 5 * ε))) : ℝ) : ℂ) ((2 * ε / (U₀ * (24 * l + ε)) : ℝ) : ℂ)) +
      ((-12 * l - ε) / 24 : ℂ) • squares) (a, b) (c, d) =
    ((l : ℂ) • (spinZ ⊗ₖ spinZ) + (Ω / 2 : ℂ) • planar + remainder l ε Ω) (a, b) (c, d)

private theorem rowEq_zero (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    RowEq U₀ l ε Ω 0 := by
  have h1 := sub_pos.mpr hl
  have h2 : 0 < l := by linarith
  have hU' : (U₀ : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h1' : (24 * l - 5 * ε : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h3' : (24 * l + ε : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 24 * l + ε).ne'
  have h4' : (ε + 24 * l : ℂ) ≠ 0 := by rwa [add_comm]
  intro b c d
  simp only [symmetrized, exchangeMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, ← Complex.ofReal_mul, rates_mul_rates Ω hU hε hl, Prod.swap,
    smul_eq_mul, squares, planar, Matrix.kroneckerMap_apply]
  fin_cases c <;> fin_cases b <;> fin_cases d <;>
    simp [rateProducts, singletAmp, spinZ, spinP, spinM, remainder, sq_two_mul_sq_two,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

private theorem rowEq_one (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    RowEq U₀ l ε Ω 1 := by
  have h1 := sub_pos.mpr hl
  have h2 : 0 < l := by linarith
  have hU' : (U₀ : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h1' : (24 * l - 5 * ε : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h3' : (24 * l + ε : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 24 * l + ε).ne'
  have h4' : (ε + 24 * l : ℂ) ≠ 0 := by rwa [add_comm]
  intro b c d
  simp only [symmetrized, exchangeMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, ← Complex.ofReal_mul, rates_mul_rates Ω hU hε hl, Prod.swap,
    smul_eq_mul, squares, planar, Matrix.kroneckerMap_apply]
  fin_cases c <;> fin_cases b <;> fin_cases d <;>
    simp [rateProducts, singletAmp, spinZ, spinP, spinM, remainder, sq_two_mul_sq_two,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

private theorem rowEq_two (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    RowEq U₀ l ε Ω 2 := by
  have h1 := sub_pos.mpr hl
  have h2 : 0 < l := by linarith
  have hU' : (U₀ : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h1' : (24 * l - 5 * ε : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h3' : (24 * l + ε : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 24 * l + ε).ne'
  have h4' : (ε + 24 * l : ℂ) ≠ 0 := by rwa [add_comm]
  intro b c d
  simp only [symmetrized, exchangeMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, ← Complex.ofReal_mul, rates_mul_rates Ω hU hε hl, Prod.swap,
    smul_eq_mul, squares, planar, Matrix.kroneckerMap_apply]
  fin_cases c <;> fin_cases b <;> fin_cases d <;>
    simp [rateProducts, singletAmp, spinZ, spinP, spinM, remainder, sq_two_mul_sq_two,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- **The exchange with the printed parameters.** One half of the claim for an unordered pair,
including one twelfth of `(δ/2) S_z²` of each of the two sites, with the exact remainder.
Source: arXiv:1204.6574, lines 148–173. -/
theorem halfPair_eq (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) :
    symmetrized (exchangeMatrix (rates U₀ l ε Ω) ((U₀ : ℂ) + (spinEnergy U₀ l ε : ℂ))⁻¹
        ((U₀ : ℂ) - 2 * (spinEnergy U₀ l ε : ℂ))⁻¹) + ((-12 * l - ε) / 24 : ℂ) • squares =
      (l : ℂ) • (spinZ ⊗ₖ spinZ) + (Ω / 2 : ℂ) • planar + remainder l ε Ω := by
  have hr2 : ((U₀ : ℂ) + (spinEnergy U₀ l ε : ℂ))⁻¹ =
      ((-(4 * ε / (U₀ * (24 * l - 5 * ε))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, quintetEnergy_eq hε, ← Complex.ofReal_inv, inv_neg, inv_div]
  have hr0 : ((U₀ : ℂ) - 2 * (spinEnergy U₀ l ε : ℂ))⁻¹ =
      ((2 * ε / (U₀ * (24 * l + ε)) : ℝ) : ℂ) := by
    rw [← inv_div, ← singletEnergy_eq hε]
    push_cast
    rfl
  rw [hr2, hr0]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a
  exacts [rowEq_zero Ω hU hε hl b c d, rowEq_one Ω hU hε hl b c d, rowEq_two Ω hU hε hl b c d]

/-- The entries of the part of the order `ε` of the remainder. -/
private noncomputable def small (l ε Ω : ℝ) (a c : Fin 3 × Fin 3) : ℝ :=
  match a, c with
  | (0, 2), (2, 0) | (2, 0), (0, 2) => ε / 12
  | (0, 1), (0, 1) | (1, 0), (1, 0) | (2, 1), (2, 1) | (1, 2), (1, 2) =>
      -ε / 48 + 3 * Ω ^ 2 / (ε + 24 * l) - Ω ^ 2 / (8 * l)
  | (1, 1), (1, 1) => Ω ^ 2 * (144 * l + 18 * ε) / (ε + 24 * l) ^ 2 - Ω ^ 2 / (8 * l) * 2
  | (1, 1), (0, 2) | (1, 1), (2, 0) | (0, 2), (1, 1) | (2, 0), (1, 1) =>
      -(Ω * ε / (ε + 24 * l))
  | _, _ => 0

private theorem remainder_sub_eq (a c : Fin 3 × Fin 3) :
    (remainder l ε Ω - (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 - squares)) a c =
      (small l ε Ω a c : ℂ) := by
  obtain ⟨a, b⟩ := a
  obtain ⟨c, d⟩ := c
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, squares,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases d <;>
    simp [spinZ, remainder, small, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- **The remainder up to the order `ε`**, for `0 < ε ≤ λ` and `|Ω| ≤ λ`: it is
`Ω²/(8λ) (2 - S_z² - S_z'²)`. -/
theorem norm_remainder_sub_le (hε : 0 < ε) (hl : ε ≤ l) (hΩ : |Ω| ≤ l)
    (a c : Fin 3 × Fin 3) :
    ‖(remainder l ε Ω - (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 - squares)) a c‖ ≤ ε := by
  have h2 : 0 < l := hε.trans_le hl
  have hΩ2 : Ω ^ 2 ≤ l ^ 2 := sq_le_sq' (neg_le_of_abs_le hΩ) (le_of_abs_le hΩ)
  have key : ∀ x : ℝ, |x| ≤ ε → ‖(x : ℂ)‖ ≤ ε := fun x hx ↦ by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have e1 : |ε / 12| ≤ ε := by rw [abs_of_pos (by positivity)]; linarith
  have e2 : |-(Ω * ε / (ε + 24 * l))| ≤ ε := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hε, abs_of_pos (by positivity : 0 < ε + 24 * l),
      div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg Ω]
  have e3 : |-ε / 48 + 3 * Ω ^ 2 / (ε + 24 * l) - Ω ^ 2 / (8 * l)| ≤ ε := by
    have h3 : -ε / 48 + 3 * Ω ^ 2 / (ε + 24 * l) - Ω ^ 2 / (8 * l) =
        -(ε / 48) - Ω ^ 2 * ε / (8 * l * (ε + 24 * l)) := by
      field_simp
      ring
    have h4 : Ω ^ 2 * ε / (8 * l * (ε + 24 * l)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_le_mul_of_nonneg_right hΩ2 hε.le, mul_pos hε h2, mul_pos hε (mul_pos hε h2)]
    have h5 : 0 ≤ Ω ^ 2 * ε / (8 * l * (ε + 24 * l)) := by positivity
    rw [h3, abs_le]
    constructor <;> linarith
  have e4 : |Ω ^ 2 * (144 * l + 18 * ε) / (ε + 24 * l) ^ 2 - Ω ^ 2 / (8 * l) * 2| ≤ ε := by
    have h3 : Ω ^ 2 * (144 * l + 18 * ε) / (ε + 24 * l) ^ 2 - Ω ^ 2 / (8 * l) * 2 =
        Ω ^ 2 * ε * (24 * l - ε) / (4 * l * (ε + 24 * l) ^ 2) := by
      field_simp
      ring
    have h4 : 0 ≤ 24 * l - ε := by linarith
    rw [h3, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h5 : Ω ^ 2 * ε * (24 * l - ε) ≤ l ^ 2 * ε * (24 * l) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hΩ2 hε.le) (by linarith) h4 (by positivity)
    nlinarith [mul_pos hε h2, mul_pos (mul_pos hε h2) h2, mul_pos (mul_pos hε h2) hε,
      mul_pos (mul_pos (mul_pos hε h2) h2) h2]
  rw [remainder_sub_eq]
  refine key _ ?_
  unfold small
  split
  all_goals first | exact e1 | exact e2 | exact e3 | exact e4 | (rw [abs_zero]; exact hε.le)

end SpinOneBoson

end LGT
