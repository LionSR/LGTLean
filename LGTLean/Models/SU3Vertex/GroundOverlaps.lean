/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ChainGram
import LGTLean.Models.SU3Vertex.GroundConcavity
import LGTLean.Net.RelativeApproximation

/-!
# Truncation errors of the zero eigenvector in the Fock norm

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

On the sector with `n + 2` kets, let `g_i = Q.signedKet s (n + 1) t i` be the signed kets after
this exchange. The zero eigenvector of the seventh Casimir operator is `ψ = Σ_i z_i g_i`
(`Q.ground s (n + 1) t`) with `z_i > 0` (`Q.amplitude n t i`).

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.ground_approximation`: let `S` be a set of indices and `u_i`
complex numbers with `|u_i - 1| ≤ δ` for `i ∈ S`, and let `Σ_{i ∉ S} z_i ≤ ε Σ_i z_i`. Then

    ‖Σ_{i ∈ S} u_i z_i g_i - ψ‖² ≤ (ε + δ²) ‖ψ‖².

The kets are not orthogonal. The estimate uses that `⟨g_i, g_j⟩ > 0` and that `⟨g_i, ψ⟩` does not
depend on `i` (`ground_expansion`), so that `⟨z_i g_i, ψ⟩ / ‖ψ‖² = z_i / Σ_j z_j`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody

/-- The term `z_i g_i` of the zero eigenvector. -/
def groundTerm (i : Fin (n + 2)) :=
  (Q.amplitude n t i : ℂ) • Q.signedKet s (n + 1) t i

/-- The expansion `ψ = Σ_i z_i g_i` has nonnegative inner products between its terms, and
`⟨z_i g_i, ψ⟩` is proportional to `z_i`. -/
theorem ground_expansion :
    PositiveExpansion (Q.ground s (n + 1) t) (Q.groundTerm s n t)
      (fun i ↦ Q.amplitude n t i) where
  sum_eq := by
    simp only [groundTerm, amplitude, Complex.ofReal_intCast]
    exact (Q.ground_sum _ _ _).symm
  pos _ := Q.amplitude_pos _ _ (by omega)
  gram i j := by
    obtain ⟨r, hr, he⟩ := Q.signedKet_pos s (n + 1) t
      (i := i) (j := j) (by omega) (by omega)
    refine ⟨Q.amplitude n t i * (Q.amplitude n t j * r),
      (mul_pos (Q.amplitude_pos _ _ (by omega))
        (mul_pos (Q.amplitude_pos _ _ (by omega)) hr)).le, ?_⟩
    rw [groundTerm, groundTerm, inner_smul_left, inner_smul_right, he, Complex.conj_ofReal]
    push_cast
    rfl
  row := by
    refine ⟨(⟪Q.signedKet s (n + 1) t 0, Q.ground s (n + 1) t⟫_ℂ).re, fun i ↦ ?_⟩
    rw [groundTerm, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Q.ground_inner s _ _ (by omega), mul_comm]

/-- **Truncation in the Fock norm.** If `|u_i - 1| ≤ δ` for `i ∈ S` and
`Σ_{i ∉ S} z_i ≤ ε Σ_i z_i`, then `‖Σ_{i ∈ S} u_i z_i g_i - ψ‖² ≤ (ε + δ²) ‖ψ‖²`. -/
theorem ground_approximation (S : Finset (Fin (n + 2))) (u : Fin (n + 2) → ℂ)
    {δ ε : ℝ} (hr : ∀ i ∈ S, ‖u i - 1‖ ≤ δ)
    (ht : ∑ i ∈ Sᶜ, Q.amplitude n t i ≤ ε * ∑ i : Fin (n + 2), Q.amplitude n t i) :
    RelativeApproximation (Q.ground s (n + 1) t)
      (∑ i ∈ S, u i • Q.groundTerm s n t i) (ε + δ ^ 2) :=
  (Q.ground_expansion s n t).approximate S u hr ht

end LGT.SU3Vertex.LoopChart.LoopChain

end
