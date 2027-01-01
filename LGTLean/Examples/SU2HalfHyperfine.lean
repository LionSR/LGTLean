/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Half
import Mathlib.Data.Matrix.Basis

/-!
# Example: the hyperfine realization of the `SU(2)` link at `J_max = ½`

The review proposes to realize the five states of the `SU(2)` link truncated at `J_max = ½` by
the five hyperfine levels `m_F ∈ {-2, …, 2}` of one bosonic atom with `F = 2`. On the
single-atom states `b†_m b_n` is the operator `|m⟩⟨n|`, and the atomic scattering produces the
matrix of operators
`M = (1/√2) [[b†₂ b₀ + b†₀ b₋₂, -b†₁ b₀ + b†₀ b₋₁], [-b†₋₁ b₀ + b†₀ b₁, b†₀ b₂ + b†₋₂ b₀]]`.
With the relabelling of the atomic levels as link states,

* even links: `|±2⟩ = |½, ±½, ±½⟩`, `|±1⟩ = -|½, ±½, ∓½⟩`, `|0⟩ = |0⟩`,
* odd links: `|±2⟩ = |½, ∓½, ∓½⟩`, `|±1⟩ = |½, ±½, ∓½⟩`, `|0⟩ = |0⟩`,

the source states `M = U` on even links and `M† = U` on odd links, with `U` the truncated link
variable. This file proves both, for the link variable `LGT.SU2Half.U` of the library, with the
index `0` of a `2 × 2` matrix standing for `m = +½`.

The atomic level `m_F = k - 2` is the coordinate `k : Fin 5`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 2323–2347 (the matrix `M`, the
mappings `M1` and `M2`, and `M = U`, `M† = U`). The coefficient of the interaction printed
there, which is not formalized, is corrected in
`docs/paper-gaps/zcr16_hyperfine_hint_normalization.tex`.

## Main results

* `LGT.SU2HalfHyperfine.even_intertwines` — `M_{ab}` is `U_{ab}` under the even relabelling.
* `LGT.SU2HalfHyperfine.odd_intertwines` — `(M†)_{ab}` is `U_{ab}` under the odd relabelling.
-/

open Matrix LGT.SU2Half

noncomputable section

namespace LGT

namespace SU2HalfHyperfine

/-- The single-atom operator `|m⟩⟨n|` with `m = i - 2`, `n = j - 2`. -/
abbrev ketBra (i j : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  single i j 1

/-- The matrix of operators `M` produced by the atomic scattering. Source: arXiv:1503.02312v2,
lines 2323–2328. -/
def M : Fin 2 → Fin 2 → Matrix (Fin 5) (Fin 5) ℂ :=
  ![![c • (ketBra 4 2 + ketBra 2 0), c • (-ketBra 3 2 + ketBra 2 1)],
    ![c • (-ketBra 1 2 + ketBra 2 3), c • (ketBra 2 4 + ketBra 0 2)]]

/-- The relabelling of the atomic levels as link states on even links (`M1`):
`|2⟩ ↦ |½, ½, ½⟩`, `|-2⟩ ↦ |½, -½, -½⟩`, `|1⟩ ↦ -|½, ½, -½⟩`, `|-1⟩ ↦ -|½, -½, ½⟩`,
`|0⟩ ↦ |0⟩`. -/
def evenMap (v : Fin 5 → ℂ) : Space :=
  (v 2, !![v 4, -v 3; -v 1, v 0])

/-- The relabelling on odd links (`M2`): `|2⟩ ↦ |½, -½, -½⟩`, `|-2⟩ ↦ |½, ½, ½⟩`,
`|1⟩ ↦ |½, ½, -½⟩`, `|-1⟩ ↦ |½, -½, ½⟩`, `|0⟩ ↦ |0⟩`. -/
def oddMap (v : Fin 5 → ℂ) : Space :=
  (v 2, !![v 0, v 3; v 1, v 4])

/-- **`M = U` on even links**: under the relabelling `M1`, the atomic operator `M_{ab}` acts as
the truncated link variable `U_{ab}`. Source: arXiv:1503.02312v2, lines 2347–2348. -/
theorem even_intertwines (a b : Fin 2) (v : Fin 5 → ℂ) :
    evenMap (M a b *ᵥ v) = U a b (evenMap v) := by
  fin_cases a <;> fin_cases b <;> refine Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
  all_goals try (fin_cases i <;> fin_cases j)
  all_goals
    simp [M, evenMap, ε, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply]

/-- **`M† = U` on odd links**: under the relabelling `M2`, the atomic operator
`(M†)_{ab} = (M_{ba})†` acts as `U_{ab}`. Source: arXiv:1503.02312v2, lines 2347–2348. -/
theorem odd_intertwines (a b : Fin 2) (v : Fin 5 → ℂ) :
    oddMap ((M b a)ᴴ *ᵥ v) = U a b (oddMap v) := by
  have hc : starRingEnd ℂ c = c := by simp [c]
  fin_cases a <;> fin_cases b <;> refine Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
  all_goals try (fin_cases i <;> fin_cases j)
  all_goals
    simp [M, oddMap, ε, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply, Matrix.conjTranspose_apply, hc]

end SU2HalfHyperfine

end LGT

end
