/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OptimalSupport
import LGTLean.Models.SU3Vertex.AccuracyPlan

/-!
# The number of naive kets sufficient in all sectors of a given dimension

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `g = Q.ground s (n + 1) t` be the zero mode of the seventh Casimir operator
`C_T = (T_A T_B)† T_A T_B` in the sector with `n + 2` kets. The predicate `Suffices n ε r` says:
for every sector of dimension `n + 2` there are at most `r` of its naive kets and a nonzero
complex combination `y` of them with

  `|⟨y, g⟩|² / (‖g‖² ‖y‖²) ≥ 1 - ε`.

The kets and the coefficients may depend on the sector. The file gives bounds for such `r` from
both sides.

* Upper bound: `r = min (n + 2) (2 ⌈√((n + 3) log(2/ε))⌉ + 3)` suffices for `0 < ε < 1`, and for
  `ε = 2⁻ᵇ`, `b ≥ 1`, so does the integer `binarySupport n b`.
* Lower bound: if `r` suffices and `ε > 0`, then
  `r ≥ min ((n + 1)/4) √((n + 1) log(1/(4 ε)) / 12)`. It comes from the single sector with equal
  legs and excess `t = 4 (n + 1)²` (`OptimalSupport.lean`).

The two bounds are compared in `SupportComparison.lean`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.Suffices` — the predicate.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.suffices_radius`,
  `LGT.SU3Vertex.LoopChart.LoopChain.suffices_binary` — the upper bounds.
* `LGT.SU3Vertex.LoopChart.LoopChain.Suffices.lower`,
  `LGT.SU3Vertex.LoopChart.LoopChain.Suffices.exponential` — the lower bound in two forms.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

/-- In every sector with `n + 2` naive kets some nonzero complex combination of at most `r` of
them has squared fidelity at least `1 - ε` with the zero mode of the seventh Casimir operator. The
kets and coefficients may depend on the sector. -/
def Suffices (n : ℕ) (ε : ℝ) (r : ℕ) : Prop :=
  ∀ (Q : LoopChain) (s : Bool) (t : ℕ),
    let x := Q.ground s (n + 1) t
    ∃ (S : Finset (Fin (n + 2))) (y : Fock), S.card ≤ r ∧
      y ∈ Submodule.span ℂ ((fun i : Fin (n + 2) ↦ exchange s (Q.state (n + 1) t i)) ''
        (↑S : Set (Fin (n + 2)))) ∧
      y ≠ 0 ∧ 1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)

variable {n r b : ℕ} {ε : ℝ}

/-- The condition for the sector with equal legs and excess `t = 4 (n + 1)²`. -/
theorem Suffices.test (h : Suffices n ε r) :
    let t := 4 * (n + 1) ^ 2
    let x := equalLegs.ground false (n + 1) t
    ∃ (S : Finset (Fin (n + 2))) (y : Fock), S.card ≤ r ∧
      y ∈ EqualLegs.subspace n t S ∧
      y ≠ 0 ∧ 1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) :=
  h equalLegs false _

/-- If `r` kets suffice at infidelity `ε > 0`, then
`r ≥ min ((n + 1)/4) √((n + 1) log(1/(4 ε)) / 12)`. -/
theorem Suffices.lower (h : Suffices n ε r) (he : 0 < ε) :
    min ((n + 1 : ℝ) / 4) (Real.sqrt ((n + 1 : ℝ) * (-Real.log (4 * ε)) / 12)) ≤ r := by
  obtain ⟨S, y, hs, hy, hn, hf⟩ := h.test
  exact (EqualLegs.support_lower _ _ S (EqualLegs.witness n) hy hn he hf).trans
    (Nat.cast_le.mpr hs)

/-- If `r` kets suffice at infidelity `ε` and `4 r ≤ n + 1`, then `exp(-12 r² / (n + 1)) / 4 ≤ ε`.
-/
theorem Suffices.exponential (h : Suffices n ε r) (hr : 4 * r ≤ n + 1) :
    Real.exp (-(12 * (r : ℝ) ^ 2 / (n + 1))) / 4 ≤ ε := by
  obtain ⟨S, y, hs, hy, hn, hf⟩ := h.test
  have hx := EqualLegs.sparse_lower _ _ S (EqualLegs.witness n) hy hn (by omega)
  refine le_trans (b := Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) / 4) ?_ ?_
  · gcongr
  · dsimp only at hx hf
    linarith only [hx, hf]

/-- A number of kets that suffices is positive. -/
theorem Suffices.positive (h : Suffices n ε r) : 0 < r := by
  by_contra! hz
  obtain ⟨S, y, hs, hy, hn, _⟩ := h.test
  rw [EqualLegs.subspace, Finset.card_eq_zero.mp (show S.card = 0 by omega)] at hy
  exact hn (by simpa using hy)

/-- The integer approximation `Q.integerState s n t w k S` of the zero mode is a combination of
the kets in the selected window. -/
theorem integerState_subspace (Q : LoopChain) (s : Bool) (n t w k S : ℕ) :
    Q.integerState s n t w k S ∈ Submodule.span ℂ
      ((fun i : Fin (n + 2) ↦ exchange s (Q.state (n + 1) t i)) ''
        (↑((Q.ratioData n t).selected w) : Set (Fin (n + 2)))) := by
  unfold integerState
  refine sum_mem fun i hi ↦ ?_
  rw [signedKet, InversePositive.alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

/-- For `0 < ε < 1` the number `min (n + 2) (2 ⌈√((n + 3) log(2/ε))⌉ + 3)` of kets suffices. -/
theorem suffices_radius (n : ℕ) (he : 0 < ε) (he' : ε < 1) :
    Suffices n ε (min (n + 2) (2 * radius n (ε / 2) + 3)) := by
  intro Q s t
  obtain ⟨hc, _, _, _, hn, hf⟩ := Q.integer_ground s n t he he' le_rfl le_rfl le_rfl
  exact ⟨_, _, hc, Q.integerState_subspace s n t _ _ _, hn, hf⟩

/-- For `b ≥ 1` the number `binarySupport n b` of kets suffices at infidelity `2⁻ᵇ`. -/
theorem suffices_binary (n : ℕ) (hb : 0 < b) :
    Suffices n (2 ^ b : ℝ)⁻¹ (binarySupport n b) := by
  intro Q s t
  obtain ⟨hc, _, _, _, hn, hf⟩ := plan_spec n b Q s t hb
  exact ⟨_, _, hc, Q.integerState_subspace s n t _ _ _, hn, hf⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
