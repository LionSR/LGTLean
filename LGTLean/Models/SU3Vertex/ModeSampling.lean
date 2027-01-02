/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ThirdLevel
import LGTLean.Net.InversePositive.Reconstruction

/-!
# Three coordinates determine a combination of the three lowest positive eigenvectors

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`. In the sector with
`n + 2` kets, `Q.lift s n t ξ = ∑ j, ξ_j (e_j - e_{j+1})` maps `ℂ^(n+1)` bijectively onto the
orthogonal complement of the one-dimensional kernel of `C_T`, and
`N • C_T (Q.lift s n t ξ) = Q.lift s n t (A B ξ)`. Here `A = Q.mat false n t` and
`B = Q.mat true n t` are the real five-diagonal matrices of `T_A T_A†` and `T_B T_B†`, with
denominators cleared, in chains of `n + 1` signed kets, which have `t` unpaired determinants for `A`
and `t + 1` for `B`. Their off-diagonal entries are nonpositive, and `N = Q.totalScale n t > 0`.

In a sector of dimension at least four let `a < b < c` be the three smallest positive eigenvalues
of `C_T`, with eigenvectors given by real coordinate vectors `v, x, y` (`LoopChain.three_levels`).
For any three sites `i < j < k` the matrix

  `v_i x_i y_i`
  `v_j x_j y_j`
  `v_k x_k y_k`

has positive determinant. Hence every vector `p` in the sum of the three eigenspaces has a
coordinate vector `u`, `Q.lift u = p`, that is determined by the three numbers `u_i, u_j, u_k`.
The theorem gives the reconstruction map. This is an algebraic statement; no lower bound for the
determinant is given.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.level` — an eigenspace of the seventh Casimir operator in the
  sector.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.three_samples`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The eigenspace of the seventh Casimir operator for the real number `a` in the sector with
`n + 2` kets. -/
def level (a : ℝ) :=
  sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (a : ℂ)

/-- In a sector with `n + 3 ≥ 4` kets let `v, x, y` be the coordinates of the eigenvectors for the
three smallest positive eigenvalues of the seventh Casimir operator. For all sites `i < j < k` the
`3 × 3` matrix of their values at `i, j, k` has positive determinant, and every vector in the sum
of the three eigenspaces has coordinates `u` that are recovered from `u_i, u_j, u_k` by inverting
this matrix. -/
theorem three_samples [Nonempty (Fin n)]
    (pf : ∀ k : ℕ, [Nonempty (Fin k)] → PerronFor (Fin k)) :
    ∃ (a b c : ℝ) (v x y : Fin (n + 2) → ℝ),
      Q.Mode s (n + 1) t 0 a v ∧ Q.Mode s (n + 1) t a b x ∧ Q.Mode s (n + 1) t b c y ∧
      ∀ i j k, i < j → j < k → 0 < (samples v x y i j k).det ∧
        ∀ p ∈ Q.level s (n + 1) t a ⊔ Q.level s (n + 1) t b ⊔ Q.level s (n + 1) t c,
          ∃ u, Q.lift s (n + 1) t u = p ∧
            combine v x y (reconstruction v x y i j k ![u i, u j, u k]) = u := by
  obtain ⟨a, b, c, v, x, y, hv, hx, hy, h₁, h₂, h₃⟩ := Q.three_levels s n t pf
  refine ⟨a, b, c, v, x, y, hv, hx, hy, fun i j k hij hjk ↦
    ⟨det_samples_pos h₁ h₂ h₃ i j k hij hjk, ?_⟩⟩
  intro p hp
  rw [level, level, level, hv.2, hx.2, hy.2] at hp
  obtain ⟨z, hz, r, hr, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨d, hd, e, he, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hd
  obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.mp he
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hr
  let α := ![u, w, q]
  exact ⟨combine v x y α, by simp [combine, α],
    congrArg (combine v x y) (reconstruction_eq h₁ h₂ h₃ i j k hij hjk α)⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
