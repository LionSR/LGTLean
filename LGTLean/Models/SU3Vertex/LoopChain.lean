/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.CubicSpectrum

/-!
# The kets of a sector as a chain

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. Two kets with the same numbers of bosons of each species on each leg differ by
replacing circuits by reverse circuits. So they are determined by the link numbers that remain after
removing all complete circuits of either orientation, the residual counts, and by the distribution
of `n` circuits between the two orientations.

A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a vanishing entry.
The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j` forward and `n - j`
reverse circuits more than the residual counts `x`, `y`, form a basis of a sector of dimension
`n + 1`. Its label is `Q.weight n t false`. The sector `Q.weight n t true` is the one obtained by
exchanging the two species: it has unpaired determinants of species `b` and the triples `x`, `y`
exchanged.

The file `CubicSpectrum` describes the same chain by six natural numbers (`chainKet`); `state_eq` is
the translation.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain`: the residual counts.
* `LGT.SU3Vertex.LoopChart.LoopChain.state`, `LGT.SU3Vertex.LoopChart.LoopChain.weight`: the kets of
  the chain and the label of the sector.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.dimension`: the sector has dimension `n + 1`.
* `LGT.SU3Vertex.LoopChart.LoopChain.independent`: the kets of the chain are linearly independent.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The residual counts of a chain: the numbers of links on the three edges, in the two
orientations, after all complete circuits have been removed. -/
structure LoopChain where
  /-- The number of links of the circuit `0 → 1 → 2 → 0` on the edge opposite each leg. -/
  x : Fin 3 → ℕ
  /-- The number of links of the reverse circuit on the edge opposite each leg. -/
  y : Fin 3 → ℕ
  /-- No complete circuit `0 → 1 → 2 → 0` remains. -/
  hx : ∃ i, x i = 0
  /-- No complete reverse circuit remains. -/
  hy : ∃ i, y i = 0

/-- The link numbers `x i + j` after adding `j` complete circuits of one orientation. -/
def rise (x : Fin 3 → ℕ) (j : ℕ) : Fin 3 → ℕ := fun i ↦ x i + j

@[simp] theorem rise_zero (x : Fin 3 → ℕ) : rise x 0 = x := by funext i; simp [rise]

theorem rise_succ (x : Fin 3 → ℕ) (j : ℕ) : rise x (j + 1) = rise x j + 1 := by
  funext i
  simp [rise, add_assoc]

/-- Removing one circuit after adding `j > 0` circuits leaves `j - 1`. -/
theorem rise_pred (x : Fin 3 → ℕ) {j : ℕ} (h : 0 < j) : rise x j - 1 = rise x (j - 1) := by
  funext i
  change x i + j - 1 = x i + (j - 1)
  omega

theorem rise_pos (x : Fin 3 → ℕ) {j : ℕ} (h : 0 < j) (i : Fin 3) : 0 < rise x j i :=
  Nat.add_pos_right _ h

namespace LoopChain

variable (Q : LoopChain) (n t : ℕ)

/-- The chain with the two orientations exchanged. -/
def reverse : LoopChain := ⟨Q.y, Q.x, Q.hy, Q.hx⟩

/-- The chain itself for `s = false`, and the chain with the orientations exchanged for `s = true`.
-/
def orient (s : Bool) := if s then Q.reverse else Q

/-- The `j`-th naive ket of the chain with `n` circuits and `t` unpaired determinants of species
`a`: it has `j` circuits `0 → 1 → 2 → 0` and `n - j` reverse circuits in addition to the residual
counts. -/
def state (j : ℕ) := ket (triangle (rise Q.x j) (rise Q.y (n - j))) false t

/-- The label of the sector with `n` complete circuits and `t` unpaired determinants of species `s`:
the number of bosons of each species on each leg. For `s = true` the residual counts are reversed,
so that the two labels are related by the exchange of the species. -/
def weight (s : Bool) :=
  label (triangle (Q.orient s).x (rise (Q.orient s).y n)) s t

theorem zero_prod : Q.x 2 * Q.x 0 * Q.x 1 = 0 := by
  obtain ⟨i, hi⟩ := Q.hx
  fin_cases i
  · rw [show Q.x 0 = 0 from hi, mul_zero, zero_mul]
  · rw [show Q.x 1 = 0 from hi, mul_zero]
  · rw [show Q.x 2 = 0 from hi, zero_mul, zero_mul]

/-- The chain has `n` steps, in the numbering of `chainKet`. -/
theorem length_eq :
    chainLength (Q.y 2 + n) (Q.y 0 + n) (Q.y 1 + n) = n := by
  obtain ⟨i, hi⟩ := Q.hy
  unfold chainLength
  fin_cases i
  · rw [show Q.y 0 = 0 from hi]; omega
  · rw [show Q.y 1 = 0 from hi]; omega
  · rw [show Q.y 2 = 0 from hi]; omega

/-- The `j`-th ket of the chain in the parametrization `chainKet` by six numbers of links. -/
theorem state_eq {j : ℕ} (hj : j ≤ n) :
    Q.state n t j = chainKet false t (Q.x 2) (Q.x 0) (Q.x 1)
      (Q.y 2 + n) (Q.y 0 + n) (Q.y 1 + n) j := by
  simp only [state, triangle, rise, chainKet, Nat.add_sub_assoc hj]

/-- The `n + 1` kets of the chain lie in the sector `Q.weight n t false`. -/
theorem state_mem {j : ℕ} (hj : j ≤ n) : Q.state n t j ∈ sector (Q.weight n t false) := by
  rw [Q.state_eq n t hj]
  exact chainKet_mem_sector false t (Q.x 2) (Q.x 0) (Q.x 1) (Q.y 2 + n) (Q.y 0 + n)
    (Q.y 1 + n) (by rw [Q.length_eq]; exact hj)

/-- The sector with `n` complete circuits has dimension `n + 1`, for either species of the unpaired
determinants. -/
theorem dimension (s : Bool) : Module.finrank ℂ (sector (Q.weight n t s)) = n + 1 :=
  (finrank_sector s t _ _ _ (Q.orient s).zero_prod).trans
    (congrArg (· + 1) ((Q.orient s).length_eq n))

/-- The `n + 1` kets of the chain are linearly independent. -/
theorem independent : LinearIndependent ℂ (fun j : Fin (n + 1) ↦ Q.state n t j) := by
  have he := Q.length_eq n
  have h := linearIndependent_chainKet false t (Q.x 2) (Q.x 0) (Q.x 1)
    (Q.y 2 + n) (Q.y 0 + n) (Q.y 1 + n)
  rw [he] at h
  simpa only [fun j : Fin (n + 1) ↦ Q.state_eq n t (Nat.le_of_lt_succ j.isLt)] using h

end LoopChain

end LGT.SU3Vertex.LoopChart

end
