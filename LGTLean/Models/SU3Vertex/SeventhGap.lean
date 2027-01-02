/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SmallSimplicity
import LGTLean.Net.InversePositive.Perron

/-!
# The smallest positive eigenvalues of the seventh Casimir operator are simple

For six labels `w = (p_I, q_I)`, the numbers of triplet and antitriplet bosons on the three legs,
the sector `sector w` is the span of the naive kets with these labels in the Fock space of a
trivalent `SU(3)` vertex. It is finite-dimensional and represents the space of intertwiners (the
multiplicity space) of three irreducible representations. The seventh Casimir operator is
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`), where `T_A`, `T_B` are the determinants of the
annihilation operators of the two species.

For all labels `w`, with `d = dim (sector w)`:

* if `d ≥ 2`, the smallest positive eigenvalue is simple, and its eigenvector is a linear
  combination of the differences of consecutive signed kets with strictly positive coefficients;
* if `d ≥ 3`, the two smallest positive eigenvalues are simple, and if `d ≥ 4` the three smallest;
* if `d ≤ 5`, all eigenvalues are simple.

Here `IsSimpleLevel w a b` means that `b` is the smallest eigenvalue above `a` in the sector and
is simple, and `IsSimpleGap w a` is the case of the threshold zero.

The proof uses a product of two five-diagonal matrices whose inverse has positive entries. By the
Perron–Frobenius theorem its smallest eigenvalue is simple. Taking differences of the ratios to
its eigenvector removes this eigenvalue and gives access to the next two.

These are parts of the nondegeneracy conjecture just before Eq. (76) of arXiv:2407.19181v2 for the
operator of Eq. (67). `SeventhSpectrum.lean` proves it for all eigenvalues and all dimensions by a
different method.

## Main results

* `LGT.SU3Vertex.exists_simple_gap_seventhCasimir`,
  `LGT.SU3Vertex.exists_two_simple_levels_seventhCasimir`,
  `LGT.SU3Vertex.exists_three_simple_levels_seventhCasimir` — the lowest positive eigenvalues.
* `LGT.SU3Vertex.LoopChart.LoopChain.exists_gap_vector` — the eigenvector for the smallest one.
* `LGT.SU3Vertex.finrank_sector_inf_eigenspace_le_one_of_le_five` — dimension at most five.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart ManyBody.InversePositive

/-- **The first positive eigenvector** of the seventh Casimir operator, arXiv:2407.19181v2, Eq.
(67), in the sector with the `n + 2` kets of the chain `Q`. The smallest positive eigenvalue `r`
is simple, and its eigenspace is spanned by `∑ i, v_i (e_i - e_{i+1})` with real `v_i > 0`, where
the `e_i` are the signed kets. -/
theorem LoopChart.LoopChain.exists_gap_vector (Q : LoopChain) (s : Bool) (n t : ℕ) :
    ∃ (r : ℝ) (v : Fin (n + 1) → ℝ), (∀ i, 0 < v i) ∧
      IsSimpleGap (Q.weight (n + 1) t s) r ∧
      sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (r : ℂ) =
        Submodule.span ℂ {Q.lift s n t (fun i ↦ (v i : ℂ))} := by
  obtain ⟨l, v, h⟩ := Q.bottom n t (perronFor _)
  exact ⟨l / Q.totalScale n t, v, h.strict, LoopChain.simpleGap s h,
    LoopChain.level_eigenspace s le_rfl (LoopChain.firstLevel h)⟩

/-- **The least positive eigenvalue of the seventh Casimir operator is simple** in every sector of
dimension at least two. This is a partial result on the conjecture before Eq. (76) in
arXiv:2407.19181v2, for Eq. (67). -/
theorem exists_simple_gap_seventhCasimir {w : Bool × Fin 3 → ℕ}
    (hw : 2 ≤ Module.finrank ℂ (sector w)) : ∃ r, IsSimpleGap w r := by
  obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain hw
  obtain ⟨r, _, _, hr, _⟩ := Q.exists_gap_vector s n t
  exact ⟨r, hr⟩

/-- **The two smallest positive eigenvalues are simple** in every sector of dimension at least
three. For the monotonicity of the ratio of their eigenvectors see
`LoopChart.LoopChain.two_levels`. This is the part of the conjecture before Eq. (76) of
arXiv:2407.19181v2 that concerns these two eigenvalues. -/
theorem exists_two_simple_levels_seventhCasimir {w : Bool × Fin 3 → ℕ}
    (hw : 3 ≤ Module.finrank ℂ (sector w)) :
    ∃ a b, IsSimpleGap w a ∧ IsSimpleLevel w a b := by
  obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain (le_trans (by decide : 2 ≤ 3) hw)
  rw [Q.dimension] at hw
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, _, _, _, _, ha, hb, _⟩ := Q.two_levels s n t (perronFor _) (perronFor _)
  exact ⟨a, b, ha, hb⟩

/-- **In a sector of dimension at most four every eigenvalue is simple**, for the operator in
arXiv:2407.19181v2, Eq. (67), conjecture immediately before Eq. (76). There is no restriction on
the representation labels. -/
theorem finrank_sector_inf_eigenspace_le_one_of_le_four {w : Bool × Fin 3 → ℕ}
    (hw : Module.finrank ℂ (sector w) ≤ 4) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 :=
  simple_four hw (fun n ↦ perronFor (Fin n)) μ

/-- **The three smallest positive eigenvalues are simple** in every sector of dimension at least
four. This concerns the nondegeneracy conjecture immediately before Eq. (76) of
arXiv:2407.19181v2. See `LoopChart.LoopChain.three_levels` for the eigenvector ratios. -/
theorem exists_three_simple_levels_seventhCasimir {w : Bool × Fin 3 → ℕ}
    (hw : 4 ≤ Module.finrank ℂ (sector w)) :
    ∃ a b c, IsSimpleGap w a ∧ IsSimpleLevel w a b ∧ IsSimpleLevel w b c :=
  three_simple hw (fun n ↦ perronFor (Fin n))

/-- **In a sector of dimension at most five every eigenvalue is simple**, for the seventh Casimir
operator of arXiv:2407.19181v2, Eq. (67), for all labels. -/
theorem finrank_sector_inf_eigenspace_le_one_of_le_five {w : Bool × Fin 3 → ℕ}
    (hw : Module.finrank ℂ (sector w) ≤ 5) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 :=
  simple_five hw (fun n ↦ perronFor (Fin n)) μ

end LGT.SU3Vertex

end
