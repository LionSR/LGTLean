/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirGap
import LGTLean.Models.SU3Vertex.LoopComparison
import LGTLean.Net.InversePositive.Pair

/-!
# A second simple positive Casimir level and a monotone ratio

The two mixed estimates are polynomial inequalities independent of
the length of the chain. The positivity test is applied once on the
chain, once on consecutive differences of the normalized coordinates.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem matrix_pair : Pair (Q.mat false n t) (Q.mat true n t) :=
  ⟨Q.fiveZ _ _ _, Q.fiveZ _ _ _, Q.positiveRoots _ _ _, Q.positiveRoots _ _ _⟩

/-- First two positive eigenvectors in signed loop coordinates.
The strict monotonicity includes all sites of the shorter chain.
This is a partial result on arXiv:2407.19181v2, before Eq. (76). -/
theorem two_levels [Nonempty (Fin n)] (pf : PerronFor (Fin (n + 1))) (pf' : PerronFor (Fin n)) :
    ∃ (a b : ℝ) (v x : Fin (n + 1) → ℝ), (∀ i, 0 < v i) ∧ StrictMono (x / v) ∧
      IsSimpleGap (Q.weight (n + 1) t s) a ∧ IsSimpleLevel (Q.weight (n + 1) t s) a b ∧
      sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (a : ℂ) =
        Submodule.span ℂ {Q.lift s n t (fun i ↦ (v i : ℂ))} ∧
      sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (b : ℂ) =
        Submodule.span ℂ {Q.lift s n t (fun i ↦ (x i : ℂ))} := by
  obtain ⟨l, v, h⟩ := Q.bottom n t pf
  obtain ⟨r, x, hr, hm⟩ :=
    (Q.matrix_pair n t).second pf pf' h (Q.cross false n t) (Q.cross true n t)
  change IsNext (Q.product n t) l r x at hr
  exact ⟨_, _, v, x, h.strict, hm, simpleGap s h, simpleLevel s h.pos.le hr,
    level_eigenspace s le_rfl (firstLevel h), level_eigenspace s h.pos.le hr⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
