/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopMatrix
import LGTLean.Models.SU3Vertex.BlockAction

/-!
# The five-diagonal matrices represent `T_A T_A†` and `T_B T_B†`

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`. The signed kets are `e_j = (-1) ^ j |x + j, y + n - j; t⟩`.

Let `T_s†` be the determinant of the irreducible creation operators of species `s` of a trivalent
`SU(3)` vertex (`tripleCreate s`), and `block s = T_s T_s†`. The matrix `M = Q.mat s n t` is given
by explicit integer entries on five diagonals, and `Q.scale s n t` is the product of the leg
factors. This file proves that it represents the operator in the signed kets: for `j ≤ n`

  `∑_i M_ij e_i = Q.scale s n t • T_s T_s† e_j`,

with `t` unpaired determinants in the kets for `s = false`, and `t + 1` for `s = true`
(`height s t`). The five-term action of `T_s T_s†` on a single ket could lead out of the chain at
its ends, but the corresponding coefficients vanish, because one of the residual counts `x i` and
one of the `y i` is zero.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.column_action`: the identity above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

/-- The coefficient of the ket with one circuit replaced vanishes if there is no complete circuit.
-/
theorem short_first {R : Type*} [CommRing R] (s : Bool) (t : ℕ)
    {x : Fin 3 → ℕ} (hx : ∃ i, x i = 0) (y : Fin 3 → ℕ) {j : ℕ} (hj : j < 1) :
    (firstEntry s (rise x j) y t : R) = 0 := by
  obtain ⟨i, hi⟩ := hx
  rw [show j = 0 by omega, rise_zero, firstEntry, volume_zero x hi, mul_zero]

/-- The coefficient of the ket with two circuits replaced vanishes if there are less than two
complete circuits. -/
theorem short_second {R : Type*} [CommRing R] {x : Fin 3 → ℕ} (hx : ∃ i, x i = 0)
    {j : ℕ} (hj : j < 2) : (secondSize (rise x j) : R) = 0 := by
  obtain ⟨i, hi⟩ := hx
  have he : (rise x j - 1) i = 0 := by
    change x i + j - 1 = 0
    omega
  rw [secondSize, volume_zero _ he, mul_zero]

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The combination of the signed kets with the coefficients in column `j` of the matrix is
`(-1) ^ j` times the five-term combination `fiveKets`. -/
theorem column_eq (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), (Q.mat s n t i j : ℂ) • alt ℂ (Q.state n (height s t)) i.val =
      (-1 : ℂ) ^ j.val • fiveKets s (rise Q.x j.val) (rise Q.y (n - j.val)) t := by
  let x := rise Q.x j.val
  let y := rise Q.y (n - j.val)
  let v := Q.state n (height s t)
  let w := fun a b ↦ ket (triangle a b) false (height s t)
  have hb (h : j.val < 1) : (firstEntry s x y t : ℂ) = 0 := short_first s t Q.hx y h
  have hc (h : j.val < 2) : (secondSize x : ℂ) = 0 := short_second Q.hx h
  have ha (h : n < j.val + 1) : (firstEntry s y x t : ℂ) = 0 :=
    short_first s t Q.hy x (by omega : n - j.val < 1)
  have he (h : n < j.val + 2) : (secondSize y : ℂ) = 0 :=
    short_second Q.hy (by omega : n - j.val < 2)
  have h₁ : (firstEntry s x y t : ℂ) • v (j.val - 1) =
      (firstEntry s x y t : ℂ) • w (x - 1) (y + 1) := by
    by_cases h : j.val < 1
    · rw [hb h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.x (by omega : 0 < j.val), ← rise_succ,
      show n - (j.val - 1) = n - j.val + 1 by omega]
  have h₂ : (secondSize x : ℂ) • v (j.val - 2) =
      (secondSize x : ℂ) • w (x - 1 - 1) (y + 1 + 1) := by
    by_cases h : j.val < 2
    · rw [hc h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.x (by omega : 0 < j.val), rise_pred Q.x (by omega : 0 < j.val - 1),
      ← rise_succ, ← rise_succ, Nat.sub_sub, show n - (j.val - 2) = n - j.val + 1 + 1 by omega]
  have h₃ : (firstEntry s y x t : ℂ) • v (j.val + 1) =
      (firstEntry s y x t : ℂ) • w (x + 1) (y - 1) := by
    by_cases h : n < j.val + 1
    · rw [ha h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.y (by omega : 0 < n - j.val), ← rise_succ, Nat.sub_sub]
  have h₄ : (secondSize y : ℂ) • v (j.val + 2) =
      (secondSize y : ℂ) • w (x + 1 + 1) (y - 1 - 1) := by
    by_cases h : n < j.val + 2
    · rw [he h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.y (by omega : 0 < n - j.val), rise_pred Q.y (by omega : 0 < n - j.val - 1),
      ← rise_succ, ← rise_succ, Nat.sub_sub, Nat.sub_sub]
  refine (fiveBand_column v j (center s x y t : ℂ) _ _ _ _ hb hc ha he).trans ?_
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- **The matrix represents `T_s T_s†`** in the signed kets of the chain, up to the factor
`Q.scale s n t`. -/
theorem column_action (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), (Q.mat s n t i j : ℂ) • alt ℂ (Q.state n (height s t)) i.val =
      (Q.scale s n t : ℂ) • block s (alt ℂ (Q.state n (height s t)) j.val) := by
  rw [column_eq, scale_eq Q s n t (Nat.le_of_lt_succ j.isLt), ← block_action, alt, map_smul,
    smul_comm]
  rfl

end LoopChain

end LGT.SU3Vertex.LoopChart

end
