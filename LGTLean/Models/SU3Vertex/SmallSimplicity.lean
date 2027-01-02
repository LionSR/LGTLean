/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ThirdLevel
import LGTLean.Net.InversePositive.Counting

/-!
# Full simplicity through dimension five

It is enough to certify all but one of the levels. In dimension five
these are the original kernel and the first three positive levels.
The argument works with arbitrary link counts and excess.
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
