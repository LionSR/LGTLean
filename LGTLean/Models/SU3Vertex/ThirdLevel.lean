/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SecondLevel
import LGTLean.Models.SU3Vertex.LongPath
import LGTLean.Net.InversePositive.ThreeLevels

/-!
# Three simple positive levels and convexity of the loop coordinates

This is a partial result on arXiv:2407.19181v2, conjecture before
Eq. (76). It applies to arbitrary chain length, both orientations
and every triple number. The second difference test uses a path
of four consecutive sites.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- A level and a generator in signed loop coordinates. -/
def Mode (a b : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  IsSimpleLevel (Q.weight (n + 1) t s) a b ∧
  sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (b : ℂ) =
    Submodule.span ℂ {Q.lift s n t (fun i ↦ (x i : ℂ))}

theorem mode {Q : LoopChain} {n t : ℕ} {a b : ℝ} {x : Fin (n + 1) → ℝ} (ha : 0 ≤ a)
    (h : IsNext (Q.product n t) a b x) :
    Q.Mode s n t (a / Q.totalScale n t) (b / Q.totalScale n t) x :=
  ⟨simpleLevel s ha h, level_eigenspace s ha h⟩

/-- The first three positive modes. The coordinates `x / v` increase,
and the polygonal line with vertices `(x i / v i, y i / v i)` has
strictly increasing slopes. -/
theorem three_levels [Nonempty (Fin n)]
    (pf : ∀ k : ℕ, [Nonempty (Fin k)] → PerronFor (Fin k)) :
    ∃ (a b c : ℝ) (v x y : Fin (n + 2) → ℝ),
      Q.Mode s (n + 1) t 0 a v ∧ Q.Mode s (n + 1) t a b x ∧ Q.Mode s (n + 1) t b c y ∧
      (∀ i, 0 < v i) ∧ StrictMono (x / v) ∧ StrictMono (project v y / project v x) := by
  obtain ⟨l, v, h⟩ := Q.bottom (n + 1) t (pf _)
  obtain ⟨r, u, x, y, hx, hy, hm⟩ := (Q.matrix_pair (n + 1) t).three pf h
    (Q.cross false _ _) (Q.cross true _ _) (Q.longCross false _ _) (Q.longCross true _ _)
  change IsNext (Q.product (n + 1) t) l r x at hx
  change IsNext (Q.product (n + 1) t) r u y at hy
  have hv := mode s le_rfl (firstLevel h)
  rw [zero_div] at hv
  exact ⟨_, _, _, v, x, y, hv, mode s h.pos.le hx, mode s (h.pos.trans hx.lt).le hy, h.strict, hm⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
