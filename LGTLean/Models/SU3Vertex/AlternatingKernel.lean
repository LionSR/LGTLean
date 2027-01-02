/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SingleAnnihilation
import LGTLean.Models.SU3Vertex.LoopSectors
import LGTLean.Models.SU3Vertex.SeventhCasimir

/-!
# An integer zero mode with strictly alternating ket coefficients

The two sweeps in `ManyBody.FourTerm` give every coefficient with
no spectral computations or divisions. They apply to both species
conventions via the same chain chart.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- Absolute ket amplitudes in an unnormalized zero mode. -/
def groundMagnitude (j : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | m + 1 => coefficient (Q.zeroRow m t) (m + 1) j

theorem groundMagnitude_pos {j : ℕ} (hj : j ≤ n) : 0 < Q.groundMagnitude n t j := by
  cases n with
  | zero => exact Int.zero_lt_one
  | succ m => exact (Q.dominates m t).positive j hj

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

/-- The signed ground state, also for the one-ket sector. -/
def ground := exchange s (Q.synth n t (fun j ↦ (Q.groundMagnitude n t j : ℂ)))

theorem ground_signed :
    Q.ground s n t = ∑ j : Fin (n + 1),
      ((-1 : ℂ) ^ j.val * (Q.groundMagnitude n t j : ℂ)) •
        exchange s (Q.state n t j) := by
  simp only [ground, synth_apply, alt, map_sum, map_smul, smul_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

theorem ground_mem : Q.ground s n t ∈ sector (Q.weight n t s) := by
  rw [ground_signed]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega))

theorem ground_ne_zero : Q.ground s n t ≠ 0 := by
  intro hz
  have he := congrArg (exchange s) hz
  rw [ground, exchange_twice, map_zero] at he
  have hh := congrFun (Q.synth_injective n t (he.trans (map_zero _).symm)) 0
  exact Int.cast_ne_zero.mpr (Q.groundMagnitude_pos n t (j := 0) (Nat.zero_le _)).ne' hh

theorem ground_rank :
    Module.finrank ℂ ↥(sector (Q.weight n t s) ⊓ LinearMap.ker seventhCasimir) = 1 := by
  apply finrank_sector_inf_ker
  intro he
  have hm := Q.ground_mem s n t
  rw [he, Submodule.mem_bot] at hm
  exact Q.ground_ne_zero s n t hm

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
