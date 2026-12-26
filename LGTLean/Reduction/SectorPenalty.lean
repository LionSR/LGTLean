/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterMatrixGap
import LGTLean.Reduction.ShiftRegister

/-!
# Shift systems on a register with energies of the sectors

A local shift system (`LGT.FluxTail.IsLocalShiftSystem`) describes the configurations of a gauge
theory by variables `l_i` that satisfy a condition, Gauss' law. A tensor network or a simulation
uses all values of the variables. Let the condition be `σ(l) = 0` for a quantity `σ` that is
additive over disjoint supports and conserved by the terms, and add an energy `W(σ(l))` that
vanishes for `σ = 0` and is large elsewhere. On a finite register the Hamiltonian then has a unique
ground state among all configurations; it satisfies the condition and has a gap
(`LGT.FluxTail.IsLocalShiftSystem.exists_isGapped_add_penalty`).

The statement mentions no gauge theory; the file moves to QICLean with `LGT.FluxTail`. The bounds
are the library's own.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### The gap -/

namespace FluxTail

open ClusterAlgebra

variable {X K I G 𝒬 : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype K] [AddMonoid 𝒬] {𝓗 : HopData X K} {S : Set X} {j : X → I → G} {θ : X → ℂ}
  {φ : I → G → ℝ} {c₀ : ℝ} {Q : (I → G) → Prop} {a : K → (I → G) → ℂ} {w : K → I → G}
  {p : K → Finset I} {v Δ m : ℝ} {n k₀ : ℕ} {R : Finset G}

/-- **The gap of a shift system on a register with energies of the sectors.** Let the configurations
that occur be those with `σ(x) = 0`, for a quantity `σ` that is additive over disjoint supports and
conserved by the terms, let the system be weakly coupled, `2 (k₀ + 2) e n v < Δ`, and let `W(σ)` be
an energy of the sectors with `W(0) = 0`. If `m ≤ Σ_i φ_i(x_i) + W(σ(x)) - 2 e n v |x|` for all
`x ≠ 0`, `|x|` the number of variables that are not zero, then the Hamiltonian on the register with
the energy `W(σ)` has a unique ground state, with a gap of at least `m`, and it is supported on
`σ = 0`. -/
theorem IsLocalShiftSystem.exists_isGapped_add_penalty [Fact ((0 : G) ∈ R)]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) (hv : 0 ≤ v) (hΔ : 0 < Δ)
    (hsize : ∀ x, Q x → Δ * (univ.filter fun i ↦ x i ≠ 0).card ≤ ∑ i, φ i (x i)) (hk₀ : 0 < k₀)
    (hk : ∀ k, (p k).card ≤ k₀) (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (hsmall : 2 * (k₀ + 2) * Real.exp 1 * n * v < Δ) {σ : (I → G) → 𝒬} (hQ : ∀ x, Q x ↔ σ x = 0)
    (hσ : ∀ x y, (∀ i, x i = 0 ∨ y i = 0) → σ (x + y) = σ x + σ y)
    (hσw : ∀ k x, a k x ≠ 0 → σ (x + w k) = σ x) {W : 𝒬 → ℝ} (hW : W 0 = 0) (hm0 : 0 < m)
    (hm : ∀ x, x ≠ 0 → m ≤ ∑ i, φ i (x i) + W (σ x) -
      2 * Real.exp 1 * n * v * (univ.filter fun i ↦ x i ≠ 0).card) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (I → R)), ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧ (∀ l, Ω l ≠ 0 → Q (lift l)) ∧
      IsGapped ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
        diagonal fun l ↦ (W (σ (lift l)) : ℂ)) E₀ m ∧
      groundSpace ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
        diagonal fun l ↦ (W (σ (lift l)) : ℂ)) E₀ = Submodule.span ℂ {Ω} := by
  have hQ' : Q = fun x ↦ σ x = 0 := funext fun x ↦ propext (hQ x)
  have hsys := h.isClusterSystem (R := R) hv hΔ hsize hk₀ hk hn hsmall
  simp only [hQ'] at hsys ⊢
  refine hsys.exists_isGapped_add_penalty (σ := fun l ↦ σ (lift l)) (fun l A _ ↦ ?_)
    (fun k f f' l hl ↦ hopTerm_congr_of_sector (hσw k) f f' l hl) hW ?_ (fun f ↦ ?_) hm0
      fun l hl ↦ ?_
  · conv_lhs => rw [lift_eq_add A l]
    refine hσ _ _ fun i ↦ ?_
    rw [lift_restrict, lift_restrict]
    by_cases h3 : i ∈ A <;> simp [h3]
  · exact (isSelfAdjoint_sum _ fun i _ ↦ isHermitian_shiftInteraction _ _ i).add
      (isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _)
  · obtain ⟨g, hg⟩ : ∃ g : ClusterAlgebra I R, g = f := ⟨_, rfl⟩
    rw [← hg]
    refine (add_mulVec _ _ _).trans ((congrArg₂ _ (hamiltonian_shiftInteraction_mulVec _ _ g)
      (funext fun l ↦ mulVec_diagonal _ _ _)).trans (ClusterAlgebra.ext fun l ↦ ?_))
    change (_ * g l + _) + _ * g l = _ * g l + _
    push_cast
    ring
  · have h1 := hm (lift l) fun h2 ↦ hl (lift_injective (h2.trans lift_zero.symm))
    refine h1.trans (le_of_eq ?_)
    congr 2
    rw [size, excited]
    congr 2
    ext i
    simp [lift_eq_zero_iff]

end FluxTail

end LGT
