/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SmallSimplicity
import LGTLean.Net.InversePositive.Perron

/-!
# The first three positive levels are simple in arbitrary dimension

This resolves the first three positive levels of the nondegeneracy conjecture
just before Eq. (76) of arXiv:2407.19181v2 for the operator of Eq. (67).
There is no upper bound on the six labels, the excess or the multiplicity
space dimension. Inverse positivity singles out the lowest mode. Differencing
the ratios to that mode gives access to the next two levels.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart ManyBody.InversePositive

/-- **First positive eigenvector** of the seventh Casimir,
arXiv:2407.19181v2, Eq. (67). Its shorter-chain coefficients in
the alternating basis are all strictly positive. -/
theorem LoopChart.LoopChain.exists_gap_vector (Q : LoopChain) (s : Bool) (n t : ℕ) :
    ∃ (r : ℝ) (v : Fin (n + 1) → ℝ), (∀ i, 0 < v i) ∧
      IsSimpleGap (Q.weight (n + 1) t s) r ∧
      sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (r : ℂ) =
        Submodule.span ℂ {Q.lift s n t (fun i ↦ (v i : ℂ))} := by
  obtain ⟨l, v, h⟩ := Q.bottom n t (perronFor _)
  exact ⟨l / Q.totalScale n t, v, h.strict, LoopChain.simpleGap s h,
    LoopChain.level_eigenspace s le_rfl (LoopChain.firstLevel h)⟩

/-- **The least positive eigenvalue of the seventh Casimir is simple**
in every sector of dimension at least two. This is a partial result on
the conjecture before Eq. (76) in arXiv:2407.19181v2, for Eq. (67). -/
theorem exists_simple_gap_seventhCasimir {w : Bool × Fin 3 → ℕ}
    (hw : 2 ≤ Module.finrank ℂ (sector w)) : ∃ r, IsSimpleGap w r := by
  obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain hw
  obtain ⟨r, _, _, hr, _⟩ := Q.exists_gap_vector s n t
  exact ⟨r, hr⟩

/-- **First and second positive levels**, both with multiplicity one.
For the monotonicity of the ratio of their eigenvectors see
`LoopChart.LoopChain.two_levels`. This answers the part of the conjecture
before Eq. (76) of arXiv:2407.19181v2 concerning those two levels. -/
theorem exists_two_simple_levels_seventhCasimir {w : Bool × Fin 3 → ℕ}
    (hw : 3 ≤ Module.finrank ℂ (sector w)) :
    ∃ a b, IsSimpleGap w a ∧ IsSimpleLevel w a b := by
  obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain (le_trans (by decide : 2 ≤ 3) hw)
  rw [Q.dimension] at hw
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, _, _, _, _, ha, hb, _⟩ := Q.two_levels s n t (perronFor _) (perronFor _)
  exact ⟨a, b, ha, hb⟩

/-- **Full nondegeneracy through dimension four**, for the operator in
arXiv:2407.19181v2, Eq. (67), conjecture immediately before Eq. (76).
There is no restriction on the representation labels. -/
theorem finrank_sector_inf_eigenspace_le_one_of_le_four {w : Bool × Fin 3 → ℕ}
    (hw : Module.finrank ℂ (sector w) ≤ 4) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 :=
  simple_four hw (fun n ↦ perronFor (Fin n)) μ

/-- **Three simple positive levels in arbitrary dimension**. These
levels, along with zero, answer the low end of the nondegeneracy
conjecture immediately before Eq. (76) of arXiv:2407.19181v2.
See `LoopChart.LoopChain.three_levels` for the eigenvector ratios. -/
theorem exists_three_simple_levels_seventhCasimir {w : Bool × Fin 3 → ℕ}
    (hw : 4 ≤ Module.finrank ℂ (sector w)) :
    ∃ a b c, IsSimpleGap w a ∧ IsSimpleLevel w a b ∧ IsSimpleLevel w b c :=
  three_simple hw (fun n ↦ perronFor (Fin n))

/-- **Full nondegeneracy through dimension five** for the seventh
Casimir of arXiv:2407.19181v2, Eq. (67). This includes all weights
and both signs of the triple number. -/
theorem finrank_sector_inf_eigenspace_le_one_of_le_five {w : Bool × Fin 3 → ℕ}
    (hw : Module.finrank ℂ (sector w) ≤ 5) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 :=
  simple_five hw (fun n ↦ perronFor (Fin n)) μ

end LGT.SU3Vertex

end
