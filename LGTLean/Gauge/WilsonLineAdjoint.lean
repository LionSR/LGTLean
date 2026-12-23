/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import Mathlib.Algebra.Star.BigOperators

/-!
# The adjoint of a Wilson line, truncated or not

In a star algebra in which the reverse link variable of every link consists of the adjoints of the
link variable, `(U_{ab})† = (U†)_{ba}`, the adjoint of the Wilson line of a path is the Wilson line
of the reversed path. The link variable need not be unitary, so this holds for the truncated link
of a compact group, for which it is the adjoint and not the inverse that follows the path
backwards.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 569–573 (the truncated link variable is not
unitary), `Hint` (lines 343–351), `mag` (lines 387–390).

## Main definitions

* `LGT.GaugeSystem.IsAdjointLink` — `(U_{ab})† = (U†)_{ba}` for every link.

## Main results

* `LGT.GaugeSystem.star_wilsonLine`, `LGT.GaugeSystem.star_wilsonLoop`.
-/

open Matrix

namespace LGT

namespace GaugeSystem

section Star

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- Transporting a path along equalities of its end points does not change its Wilson line. -/
theorem wilsonLine_cast {x x' y y' : V} (hx : x = x') (hy : y = y') (p : Λ.Path x y) :
    S.wilsonLine (p.cast hx hy) = S.wilsonLine p := by
  subst hx hy
  rfl

variable [StarRing 𝒜]

/-- **The reverse link variables are the adjoints of the link variables**, as observables. -/
def IsAdjointLink : Prop :=
  ∀ e a b, star (S.U e a b) = S.Urev e b a

variable {S} (hS : S.IsAdjointLink)
include hS

/-- **The adjoint of a Wilson line is the Wilson line of the reversed path**:
`(W(p)_{ab})† = W(p̄)_{ba}`. -/
theorem star_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (a b : n),
    star (S.wilsonLine p a b) = S.wilsonLine p.reverse b a
  | _, _, .nil _, a, b => by
    rw [Lattice.Path.reverse_nil, wilsonLine_nil, Matrix.one_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · exact star_one _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero _
  | _, _, .forward e p, a, b => by
    rw [wilsonLine_reverse_forward, wilsonLine_forward, Matrix.mul_apply, Matrix.mul_apply,
      star_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [star_mul, star_wilsonLine p, hS]
  | _, _, .backward e p, a, b => by
    rw [wilsonLine_reverse_backward, wilsonLine_backward, Matrix.mul_apply, Matrix.mul_apply,
      star_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [star_mul, star_wilsonLine p, ← hS e c a, star_star]

/-- **The adjoint of a Wilson loop is the Wilson loop of the reversed path.** -/
theorem star_wilsonLoop {x : V} (p : Λ.Path x x) :
    star (S.wilsonLoop p) = S.wilsonLoop p.reverse := by
  rw [wilsonLoop, wilsonLoop, Matrix.trace, Matrix.trace, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ star_wilsonLine hS p a a

end Star

end GaugeSystem

end LGT
