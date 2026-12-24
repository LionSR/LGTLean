/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OverlapMixing

/-!
# Two regions separated by a chain with values in a finite group

Let `G` be a finite group, `w : G → ℝ` positive, and consider configurations `(z, x, s, y)` with
`s = (s_1, …, s_n) ∈ G^n` and the weight
```
a(z, x) b(z, y) w(l⁻¹ s_1) w(s_1⁻¹ s_2) ⋯ w(s_n⁻¹ r),      l = l(z, x),  r = r(z, y),
```
where the finite sets of values of `x`, `y`, `z`, the positive factors `a`, `b` and the end points
`l`, `r` of the chain are arbitrary. Averaging over `{x, s}` and then over `{s, y}` is averaging
over `{x, s, y}` up to an error which decays exponentially in the length of the chain, with
constants depending on `w` only (`exists_forall_norm_condProj_chain_le`).

No invariance of `w` under conjugation or inversion is assumed. This file mentions no gauge theory
and belongs in QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.ChainMixing

open ConvolutionPower ConditionalProjection OverlapMixing

universe u

variable {G : Type*} [Group G]

/-- The weight of a chain in `G^n` between the points `l` and `r`, with the factor `w(s⁻¹ s')` on
every link. -/
def chainWeight (w : G → ℝ) {n : ℕ} (l r : G) (s : Fin n → G) : ℝ :=
  ∏ i : Fin (n + 1), w (((Fin.cons l s : Fin (n + 1) → G) i)⁻¹ *
    (Fin.snoc s r : Fin (n + 1) → G) i)

/-- **Exponential decay in the length of the chain, for every positive weight.** There are `C` and
`ρ < 1` depending on `w` only, such that for all finite sets `X`, `Y`, `Z`, all positive factors
`a`, `b`, all end points and every length `n` of the chain, averaging over `{x, s}` and then over
`{s, y}` is averaging over `{x, s, y}` up to an operator of norm at most `C ρ^n`. -/
theorem exists_forall_norm_condProj_chain_le [Fintype G] [DecidableEq G] {w : G → ℝ}
    (hw : ∀ g, 0 < w g) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (X Y Z : Type u) [Fintype X] [Fintype Y]
      [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (a : Z × X → ℝ) (b : Z × Y → ℝ)
      (l : Z × X → G) (r : Z × Y → G), (∀ x, 0 < a x) → (∀ y, 0 < b y) →
        let W := overlapWeight (S := Fin n → G) a b fun x y ↦ chainWeight w (l x) (r y)
        ‖condProj W outsideLeft * condProj W outsideRight - condProj W Prod.fst‖ ≤ C * ρ ^ n := by
  obtain ⟨C, ρ, hC, hρ, hρ1, h⟩ := exists_forall_norm_condProj_overlap_le hw
  refine ⟨C, ρ, hC, hρ, hρ1, fun n X Y Z _ _ _ _ _ _ a b l r ha hb ↦ ?_⟩
  exact h n (Fin n → G) X Y Z a b _ ((Fintype.card G : ℝ) ^ n) (fun x y ↦ (l x)⁻¹ * r y) ha hb
    (fun _ _ _ ↦ prod_pos fun _ _ ↦ hw _) (by positivity)
    fun z x y ↦ sum_chain_eq_convPow w n (l (z, x)) (r (z, y))

end LGT.ChainMixing
