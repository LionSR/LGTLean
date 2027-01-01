/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalPotential
import LGTLean.Reduction.ProjectionPenalty
import LGTLean.States.GroundStatePEPS.GaugeAverage
import LGTLean.States.GroundStatePEPS.PolynomialPEPS

/-!
# Gapped ground states that are invariant under a local group action on a grid

Let a local Hamiltonian act on variables at the vertices of the `L × L` square, each with the same
finite set `B` of values, and let a group act at every vertex as in
`LGTLean/States/GroundStatePEPS/GaugeAverage.lean`.

* `LGT.GroundStatePEPS.exists_isGridPEPS_of_isGapped_of_group` — if the Hamiltonian has a gap `Δ`
  and the unique ground state is invariant under the group, then an invariant projected entangled
  pair state of bond dimension at most `C L^c` is within `2/L` of it. The constants depend on `B`,
  on the range and the norms of the terms, on the number of variables at a vertex and on `Δ`. They
  do not depend on `L` or on the group, which need not be finite or compact.

**The gap is a hypothesis, and it is one among all states.** A gap among the invariant states gives
one among all states for the Hamiltonian with the additional energy `Δ Σ_v (1 - p_v)`, `p_v` the
projection to the vectors that are invariant at the vertex `v`
(`LGT.isGapped_add_projection_penalty`); the two statements are not combined here.

The approximation rests on the theorem of TNLean on the gapped ground states of local Hamiltonians
on the square, used in `LGTLean/States/GroundStatePEPS/PolynomialPEPS.lean`. Its exponent is very
large.
-/

open Finset ManyBody TNLean.PEPS TNLean.PEPS.Approximation Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT

namespace GroundStatePEPS

universe u v w

variable {B : Type*} [Fintype B] [DecidableEq B] [Nontrivial B]

/-- The variables with an end at the vertex `v`. -/
def starVariables {L k : ℕ} {I : Type*} [Fintype I] (pos : I ↪ SquareLatticeVertex L L × Fin k)
    (tgt : I → SquareLatticeVertex L L) (v : SquareLatticeVertex L L) : Finset I :=
  univ.filter fun i ↦ (pos i).1 = v ∨ tgt i = v

/-- **The unique ground state of a gapped local Hamiltonian that is invariant under a local group
action** is approximated by an invariant projected entangled pair state of polynomial bond
dimension. The constants do not depend on the group. -/
theorem exists_isGridPEPS_of_isGapped_of_group (b₀ : B) {k R : ℕ} (hk : 0 < k) (hR : 1 ≤ R)
    (n s : ℕ) {J Δ : ℝ} (hJ0 : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (𝒢 : Type w) [Group 𝒢] (L : ℕ), 2 ≤ L →
      ∀ (I : Type v) [Fintype I] [DecidableEq I] (pos : I ↪ SquareLatticeVertex L L × Fin k)
        (tgt : I → SquareLatticeVertex L L), IsNextVertex pos tgt →
      ∀ θ : I → 𝒢 × 𝒢 →* Matrix B B ℂ, (∀ i g, (θ i g)ᴴ * θ i g = 1) →
      (∀ v, (starVariables pos tgt v).card ≤ s) → ∀ (K : Type u) [Fintype K] (S : K → Finset I)
      (Φ : Interaction (fun _ : I ↦ B) S), (∀ j, HasGridRange pos R (S j)) →
      (∀ i, (univ.filter fun j ↦ i ∈ S j).card ≤ n) → (∀ j, (Φ.term j).IsHermitian) →
      (∀ j, ‖Φ.term j‖ ≤ J) → ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (I → B)),
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      (∀ γ, linkGaugeAction (fun i ↦ (pos i).1) tgt θ γ *ᵥ Ω.ofLp = Ω.ofLp) →
      ∃ Ψ : EuclideanSpace ℂ (I → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
        (∀ γ, linkGaugeAction (fun i ↦ (pos i).1) tgt θ γ *ᵥ Ψ.ofLp = Ψ.ofLp) ∧
          IsGridPEPS pos b₀ (C * (L : ℝ) ^ c) Ψ := by
  set q := Fintype.card (Fin k → B) with hq
  set m := (Fintype.card B ^ s) ^ 2 + 1 with hm
  set J' : ℝ := ((k * n + k : ℕ) : ℝ) * (J + Δ) with hJ'
  refine ⟨rangePEPSBondPrefactor q R J' Δ * m, rangePEPSBondExponent q R J' Δ,
    mul_pos (rangePEPSBondPrefactor_pos _ _ _ _) (by rw [hm]; positivity),
    rangePEPSBondExponent_pos _ _ _ _, ?_⟩
  intro 𝒢 _ L hL I _ _ pos tgt ht θ hθ hs K _ S Φ hS hn hh hJ E₀ Ω hΩ hgap hspan hinv
  have h1 := rangePolynomialPEPSApproximation_explicit (two_le_card_vertex hk) hR
    (mul_pos (by exact_mod_cast (by omega : 0 < k * n + k)) (by positivity)) hΔ L hL _
    (isRangeSquareGroundState_of_card_le pos (Fintype.equivFin _).symm b₀ Φ hS hn hh hJ0 hJ hΔ hΩ
      hgap hspan)
  have hav (v : SquareLatticeVertex L L) := exists_isAveraging_linkGaugeAction
    (fun i ↦ (pos i).1) tgt hθ v (N := Fintype.card B ^ s) (m := m) (by
      rw [prod_const, card_univ, Fintype.card_coe]
      exact Nat.pow_le_pow_right Fintype.card_pos (hs v)) le_rfl
  choose w g hw using hav
  obtain ⟨Ψ, h2, h3, h4, h5⟩ := exists_isGridPEPS_of_isAveraging ht hθ hw (by omega) hL _ hΩ hinv h1
  exact ⟨Ψ, h2, h3, h4, by rwa [mul_right_comm] at h5⟩

end GroundStatePEPS

end LGT
