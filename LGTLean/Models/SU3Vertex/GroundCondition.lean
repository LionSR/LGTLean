/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicOverlapEstimate
import LGTLean.Net.ProjectionError

/-!
# The fidelity lost by omitting naive kets from the ground state

The ground state of the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` in a sector of a
trivalent `SU(3)` vertex is its zero mode.

This file treats equal legs: the residual counts are zero (`equalLegs : LoopChain`), so ket `i` of
the chain with `N + 1` kets has the power `i` of each of the three links of one cyclic
orientation, the power `N - i` of the other three, and `t` unpaired determinants. Each leg carries
the irreducible representation `(N + t, N)`. The signed ket is `e_i = (-1)^i ket_i`
(`ketAt N t i`).

For `N = n + 1` the zero mode of the seventh Casimir operator is `g = ∑ i, z_i e_i`
(`equalLegs.ground false (n + 1) t`) with positive integers `z_i = equalLegs.amplitude n t i`.

Assume `16 (n + 1)³ ≤ t²`, so that the kets are nearly orthogonal (`CubicOverlapEstimate.lean`).
Let `S` be a set of sites and `y ≠ 0` any vector in the complex span of the kets `ket_i`, `i ∈ S`.
If the sites outside `S` carry at least a fraction `δ` of the total weight,
`∑ i ∉ S, z_i ≥ δ ∑ i, z_i`, then

  `1 - |⟨y, g⟩|² / (‖g‖² ‖y‖²) ≥ δ / 2`.

So at least half of the omitted fraction is lost from the squared fidelity, even if the complex
coefficients on `S` are chosen optimally.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.subspace` — the span of the kets in `S`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs.infidelity_lower` — the lower bound for the
  infidelity.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (n t : ℕ) (S : Finset (Fin (n + 2))) {y : Fock}

/-- The complex span of the (unsigned) naive kets `ket_i`, `i ∈ S`, in the chain of `n + 2` kets
with equal legs and excess `t`. -/
def subspace := Submodule.span ℂ
  ((fun i : Fin (n + 2) ↦ equalLegs.state (n + 1) t i) '' (↑S : Set (Fin (n + 2))))

/-- Every vector in the span of the kets in `S` is a combination of the summands `z_i e_i`,
`i ∈ S`, of the zero mode. -/
theorem reweight (hy : y ∈ subspace n t S) :
    ∃ u : Fin (n + 2) → ℂ, y = ∑ i ∈ S, u i • equalLegs.groundTerm false n t i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hy
  refine ⟨fun i ↦ c i / ((equalLegs.amplitude n t i : ℂ) * (-1 : ℂ) ^ i.val), ?_⟩
  rw [← hc]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (equalLegs.amplitude n t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (equalLegs.amplitude_pos n t (by omega)).ne'
  dsimp only
  rw [groundTerm, signedKet, exchange_false, alt, smul_smul, smul_smul,
    mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hp (by simp))]

/-- If `16 (n + 1)³ ≤ t²`, the summands `z_i e_i` of the zero mode `g` satisfy
`(3/4) Re ⟨z_i e_i, g⟩ ≤ ‖z_i e_i‖²`. -/
theorem charged (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) :
    DiagonalShare (equalLegs.ground false (n + 1) t)
      (equalLegs.groundTerm false n t) (3 / 4) := by
  have ht' : 16 * (n + 1 : ℝ) ^ 3 ≤ (t : ℝ) ^ 2 := by exact_mod_cast ht
  have hp : 0 < t := Nat.pos_of_ne_zero (by
    intro he
    simp [he] at ht)
  rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num]
  exact share n t hp (by linarith only [ht'])

/-- Let `16 (n + 1)³ ≤ t²`, let `y ≠ 0` lie in the span of the kets in `S`, and suppose that
`δ ∑ i, z_i ≤ ∑ i ∉ S, z_i`. Then `δ / 2 ≤ 1 - |⟨y, g⟩|² / (‖g‖² ‖y‖²)`, where `g` is the zero
mode. -/
theorem infidelity_lower (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) (hy : y ∈ subspace n t S)
    (hn : y ≠ 0) {δ : ℝ}
    (hδ : δ * ∑ i : Fin (n + 2), equalLegs.amplitude n t i ≤
      ∑ i ∈ Sᶜ, equalLegs.amplitude n t i) :
    let x := equalLegs.ground false (n + 1) t
    δ / 2 ≤ 1 - ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [show δ / 2 = (2 * (3 / 4) - 1) * δ by ring]
  exact (equalLegs.ground_expansion false n t).infidelity (charged n t ht)
    (by norm_num) S hδ (equalLegs.ground_ne_zero _ _ _) hn (reweight n t S hy)

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
