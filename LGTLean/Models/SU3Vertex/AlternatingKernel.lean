/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SingleAnnihilation
import LGTLean.Models.SU3Vertex.LoopSectors
import LGTLean.Models.SU3Vertex.SeventhCasimir

/-!
# The zero eigenvector of the seventh Casimir operator with integer coefficients

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

The seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), is `C_T = (T_A T_B)† T_A T_B`
(`seventhCasimir`).

## Main results

There are positive integers `z_0, …, z_n` (`Q.groundMagnitude n t j`) such that
`ψ = Σ_j (-1)^j z_j k_j` (`Q.ground s n t`; for `s = true` with `exchange s k_j` in place of `k_j`)
spans the kernel of `C_T` on the sector.

* `LGT.SU3Vertex.LoopChart.LoopChain.groundMagnitude_pos`: `z_j > 0`.
* `LGT.SU3Vertex.LoopChart.LoopChain.ground_signed`: the expansion of `ψ` in naive kets.
* `LGT.SU3Vertex.LoopChart.LoopChain.ground_spec`: the kernel is the line of `ψ`.

By `single_zero`, the vector `Σ_j z_j e_j` is annihilated by `T_B` as soon as `z` satisfies one
four-term equation for each of the rows `Q.zeroRow (n - 1) t i`, `0 ≤ i < n`. The function
`ManyBody.FourTerm.coefficient` solves such a system without division: two recurrences, one from
each end, carry three numbers each, and `z_j` is a polynomial in the values at the cut `j`. Every
nonzero sector is of this form for some `Q`, `s`, `n`, `t` (`exists_loopChain`).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- The absolute value `z_j` of the coefficient of the ket `j` in the zero eigenvector of `C_T`, in
the normalization given by the two recurrences. It is `1` for a sector with a single ket. -/
def groundMagnitude (j : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | m + 1 => coefficient (Q.zeroRow m t) (m + 1) j

/-- The integers `z_0, …, z_n` are strictly positive. -/
theorem groundMagnitude_pos {j : ℕ} (hj : j ≤ n) : 0 < Q.groundMagnitude n t j := by
  cases n with
  | zero => exact Int.zero_lt_one
  | succ m => exact (Q.dominates m t).positive j hj

/-- The state `Σ_j z_j e_j` of the chain with `n + 2` kets is annihilated by `T_B`. -/
theorem magnitude_zero :
    tripleAnnihilate true (Q.synth (n + 1) t
      (fun j ↦ (Q.groundMagnitude (n + 1) t j : ℂ))) = 0 := by
  apply Q.single_zero
  intro i
  have hh := congrArg (Int.castRingHom ℂ) (ManyBody.FourTerm.kernel
    (Q.zeroRow n t (R := ℤ)) (n + 1) (Q.row_left n t) (Q.row_right n t) i.isLt)
  rw [map_sum, map_zero] at hh
  simp only [map_mul, Q.cast_column, Int.coe_castRingHom] at hh
  exact hh

/-- The state `ψ = Σ_j z_j e_j`, with the two species exchanged for `s = true`. -/
def ground := exchange s (Q.synth n t (fun j ↦ (Q.groundMagnitude n t j : ℂ)))

/-- The zero eigenvector in naive kets: `ψ = Σ_j (-1)^j z_j k_j`, where `k_j` is replaced by
`exchange s k_j` for `s = true`. -/
theorem ground_signed :
    Q.ground s n t = ∑ j : Fin (n + 1),
      ((-1 : ℂ) ^ j.val * (Q.groundMagnitude n t j : ℂ)) •
        exchange s (Q.state n t j) := by
  simp only [ground, synth_apply, alt, map_sum, map_smul, smul_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- The state `ψ` lies in the sector of the chain. -/
theorem ground_mem : Q.ground s n t ∈ sector (Q.weight n t s) := by
  rw [ground_signed]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega))

/-- The state `ψ` is not zero. -/
theorem ground_ne_zero : Q.ground s n t ≠ 0 := by
  intro hz
  have he := congrArg (exchange s) hz
  rw [ground, exchange_twice, map_zero] at he
  have hh := congrFun (Q.synth_injective n t (he.trans (map_zero _).symm)) 0
  exact Int.cast_ne_zero.mpr (Q.groundMagnitude_pos n t (j := 0) (Nat.zero_le _)).ne' hh

/-- On the sector of a loop chain the kernel of `C_T` has dimension one. -/
theorem ground_rank :
    Module.finrank ℂ ↥(sector (Q.weight n t s) ⊓ LinearMap.ker seventhCasimir) = 1 := by
  apply finrank_sector_inf_ker
  intro he
  have hm := Q.ground_mem s n t
  rw [he, Submodule.mem_bot] at hm
  exact Q.ground_ne_zero s n t hm

/-- `C_T ψ = 0`. -/
theorem ground_zero : seventhCasimir (Q.ground s n t) = 0 := by
  cases n with
  | zero =>
    have he : sector (Q.weight 0 t s) ⊓ LinearMap.ker seventhCasimir =
        sector (Q.weight 0 t s) := Submodule.eq_of_le_of_finrank_le inf_le_left (by
      rw [Q.ground_rank, Q.dimension])
    exact (show Q.ground s 0 t ∈ sector (Q.weight 0 t s) ⊓ LinearMap.ker seventhCasimir
      by rw [he]; exact Q.ground_mem _ _ _).2
  | succ m =>
    rw [ground, ← exchange_casimir s (Q.synth_harmonic _ _ _)]
    simp only [seventhCasimir, mul_apply_eq_comp, Q.magnitude_zero, map_zero]

/-- **Explicit zero eigenspace** for Eq. (67) of arXiv:2407.19181v2. Every ket has
a nonzero integer coefficient with sign fixed by its parity (`ground_signed`,
`groundMagnitude_pos`). See `exists_loopChain` for coverage of all nonempty sectors. -/
theorem ground_spec :
    sector (Q.weight n t s) ⊓ LinearMap.ker seventhCasimir =
      Submodule.span ℂ {Q.ground s n t} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨Q.ground_mem _ _ _, Q.ground_zero _ _ _⟩
  · rw [Q.ground_rank, finrank_span_singleton (Q.ground_ne_zero _ _ _)]

end LGT.SU3Vertex.LoopChart.LoopChain

end
