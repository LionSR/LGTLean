/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ThirdLevel
import LGTLean.Net.InversePositive.Counting

/-!
# Simplicity of the seventh Casimir spectrum in dimension at most five from its lowest eigenvalues

For six labels `w = (p_I, q_I)`, the numbers of triplet and antitriplet bosons on the three legs,
the sector `sector w` is the span of the naive kets with these labels in the Fock space of a
trivalent `SU(3)` vertex. It is finite-dimensional and represents the space of intertwiners (the
multiplicity space) of three irreducible representations. The seventh Casimir operator is
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`), where `T_A`, `T_B` are the determinants of the
annihilation operators of the two species.

The sum of the multiplicities of the eigenvalues is at most the dimension `d` of the sector. So if
`d - 1` distinct eigenvalues are known to be simple, every eigenvalue is simple. The eigenvalue
zero is simple, and so are the smallest positive ones: two of them if `d ≥ 3`
(`LoopChain.two_levels`) and three if `d ≥ 4` (`LoopChain.three_levels`). This gives simplicity of
the whole spectrum for `d ≤ 5`, for all labels.

In the statements, `IsSimpleLevel w a b` means that `b` is the smallest eigenvalue above `a` in
the sector and is simple, and `IsSimpleGap w a` is the case of the threshold zero. The hypothesis
`pf` is the Perron–Frobenius theorem for nonnegative matrices, proved as `perronFor`. The versions
without it are in `SeventhGap.lean`, and the theorem for all dimensions is in
`SeventhSpectrum.lean`.

## Main results

* `LGT.SU3Vertex.LoopChart.simple_four`, `LGT.SU3Vertex.LoopChart.simple_five` — simplicity for
  `d ≤ 4` and `d ≤ 5`.
* `LGT.SU3Vertex.LoopChart.three_simple` — three simple positive eigenvalues for `d ≥ 4`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

private theorem kernel_rank {w : Bool × Fin 3 → ℕ}
    (hw : 0 < Module.finrank ℂ (sector w)) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir 0) = 1 := by
  rw [Module.End.eigenspace_zero]
  apply finrank_sector_inf_ker
  intro h
  rw [h, finrank_bot] at hw
  exact (lt_irrefl 0 hw)

/-- In a sector of dimension at most four every eigenspace of the seventh Casimir operator has
dimension at most one. -/
theorem simple_four {w : Bool × Fin 3 → ℕ} (hw : Module.finrank ℂ (sector w) ≤ 4)
    (pf : ∀ n : ℕ, [Nonempty (Fin n)] → PerronFor (Fin n)) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  classical
  by_cases hd : Module.finrank ℂ (sector w) ≤ 1
  · exact (Submodule.finrank_mono inf_le_left).trans hd
  have h₀ := kernel_rank (w := w) (by omega)
  obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain (w := w) (by omega)
  rw [Q.dimension] at hw hd
  by_cases h₂ : n = 0
  · apply simple_of_count _ _ {0}
    · simpa using h₀
    · simp [Q.dimension, h₂]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, _, _, _, _, ha, hb, _⟩ := Q.two_levels s n t (pf _) (pf _)
  have ha' := Complex.ofReal_ne_zero.mpr ha.lt.ne'
  have hb' := Complex.ofReal_ne_zero.mpr (ha.lt.trans hb.lt).ne'
  have he := Complex.ofReal_injective.ne hb.lt.ne
  apply simple_of_count _ _ {0, (a : ℂ), (b : ℂ)}
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl | rfl)
    · exact h₀
    · exact ha.simple
    · exact hb.simple
  · simpa [Finset.card_insert_of_notMem, ha'.symm, hb'.symm, he, Q.dimension] using hw

/-- In a sector of dimension at least four the three smallest positive eigenvalues `a < b < c` of
the seventh Casimir operator are simple. -/
theorem three_simple {w : Bool × Fin 3 → ℕ} (hw : 4 ≤ Module.finrank ℂ (sector w))
    (pf : ∀ n : ℕ, [Nonempty (Fin n)] → PerronFor (Fin n)) :
    ∃ a b c, IsSimpleGap w a ∧ IsSimpleLevel w a b ∧ IsSimpleLevel w b c := by
  obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain (w := w) (by omega)
  rw [Q.dimension] at hw
  cases n with
  | zero => omega
  | succ n =>
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨a, b, c, _, _, _, ha, hb, hc, _⟩ := Q.three_levels s n t pf
    exact ⟨a, b, c, ha.1, hb.1, hc.1⟩

/-- In a sector of dimension at most five every eigenspace of the seventh Casimir operator has
dimension at most one. -/
theorem simple_five {w : Bool × Fin 3 → ℕ} (hw : Module.finrank ℂ (sector w) ≤ 5)
    (pf : ∀ n : ℕ, [Nonempty (Fin n)] → PerronFor (Fin n)) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  classical
  by_cases hd : Module.finrank ℂ (sector w) ≤ 4
  · exact simple_four hd pf μ
  have h₀ := kernel_rank (w := w) (by omega)
  obtain ⟨a, b, c, ha, hb, hc⟩ := three_simple (w := w) (by omega) pf
  have ha' := Complex.ofReal_ne_zero.mpr ha.lt.ne'
  have hb' := Complex.ofReal_ne_zero.mpr (ha.lt.trans hb.lt).ne'
  have hc' := Complex.ofReal_ne_zero.mpr ((ha.lt.trans hb.lt).trans hc.lt).ne'
  have hab := Complex.ofReal_injective.ne hb.lt.ne
  have hbc := Complex.ofReal_injective.ne hc.lt.ne
  have hac := Complex.ofReal_injective.ne (hb.lt.trans hc.lt).ne
  apply simple_of_count _ _ {0, (a : ℂ), (b : ℂ), (c : ℂ)}
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl | rfl | rfl)
    · exact h₀
    · exact ha.simple
    · exact hb.simple
    · exact hc.simple
  · simpa [Finset.card_insert_of_notMem, ha'.symm, hb'.symm, hc'.symm, hab, hac, hbc] using hw

end LGT.SU3Vertex.LoopChart

end
