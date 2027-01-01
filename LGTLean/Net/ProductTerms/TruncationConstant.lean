/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.TruncatedConstraints

/-!
# The truncation of positive constraints with a named constant

`LGT.ProductTerms.exists_truncation` gives a constant `C₁` for the radius `⌈C₁ (log n)²⌉` of the
truncated constraints. Its callers have to fix the radius before the system, and to compare it with
other scales. Here the constant has a name, `LGT.ProductTerms.truncationConstant`, and
`LGT.ProductTerms.truncation_explicit` is the same statement with it. The existence statement is a
consequence. The proof is that of `exists_truncation`.

The statements mention no gauge theory and belong in QICLean, in the place of `exists_truncation`.

## Main results

* `LGT.ProductTerms.truncationConstant`, `LGT.ProductTerms.truncationConstant_pos`.
* `LGT.ProductTerms.truncation_explicit` — the truncated constraints have a gapped ground state
  close to `Ω`, for the radius `⌈truncationConstant C c g K_b C₀ (log n)²⌉`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.5, as formalized in QICLean. The manuscript was not consulted for this file; the
  number is that recorded in QICLean.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace ProductTerms

/-- The constant of the base radius: a function of the tails `C e^{-c √l}` of the constraints, the
gap `g` of their sum, the constant `K_b` of the balls and the constant `C₀` of the volume. -/
def truncationConstant (C c g Kb C₀ : ℝ) : ℝ :=
  Real.truncationRadiusConstant (C * Kb * shellConstant c) C₀ (c / 2) g

theorem truncationConstant_pos {C c g Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g)
    (hKb : 0 ≤ Kb) (hC₀ : 0 ≤ C₀) : 0 < truncationConstant C c g Kb C₀ :=
  Real.truncationRadiusConstant_pos (mul_nonneg (by positivity) (shellConstant_nonneg c)) hC₀
    (half_pos hc) hg

/-- **Truncation of constraints whose number grows with the distance, with a named constant.** This
is `LGT.ProductTerms.exists_truncation` with `C₁ = truncationConstant C c g K_b C₀`. -/
theorem truncation_explicit {C c g Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g)
    (hKb : 0 ≤ Kb) (hC₀ : 0 ≤ C₀) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] (G : SimpleGraph V) (a : κ → V)
      (k : κ → Matrix (Config X) (Config X) ℂ) (Ω : EuclideanSpace ℂ (Config X)), ‖Ω‖ = 1 →
      (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) →
      ((g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ)))) →
      (∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2) →
      ∀ (S₀ : Finset V) (μ : ℝ), 0 ≤ μ →
      (∀ x, setEdist G S₀ x ≠ ⊤ → ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
        μ * (((setEdist G S₀ x).toNat : ℝ) + 1) ^ 2) →
      ∀ n : ℝ, 2 ≤ n → μ * S₀.card ≤ C₀ * n ^ 2 →
      let r₀ := ⌈truncationConstant C c g Kb C₀ * Real.log n ^ 2⌉₊
      let ε := min (n ^ (-1000 : ℝ)) (g / 4)
      let Ht := ∑ i, truncConstraint G S₀ r₀ (a i) (k i)
      (∀ i, 0 ≤ truncConstraint G S₀ r₀ (a i) (k i) ∧
        truncConstraint G S₀ r₀ (a i) (k i) ≤ 1) ∧
      ‖Ht - ∑ i, k i‖ ≤ ε ∧
      ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (Config X)), ‖Ω₀‖ = 1 ∧
        Ht *ᵥ WithLp.ofLp Ω₀ = (e : ℂ) • WithLp.ofLp Ω₀ ∧ 0 ≤ e ∧ e ≤ ε ∧
        (Ht - (e : ℂ) • 1 - ((g / 2 : ℝ) : ℂ) •
          (1 - vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))).PosSemidef ∧
        (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
        traceDistance (vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
            (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Real.sqrt (2 * ε / g) := by
  have hB : 0 ≤ C * Kb * shellConstant c := mul_nonneg (by positivity) (shellConstant_nonneg c)
  intro V _ _ X _ _ κ _ G a k Ω hΩ hk hgap htail hBall S₀ μ hμ hMult n hn hS₀ r₀ ε Ht
  have hIcc := fun i ↦ truncConstraint_mem_Icc G S₀ r₀ (a i) (hk i).1 (hk i).2.1
  have herr : ‖Ht - ∑ i, k i‖ ≤ ε :=
    (norm_sum_truncConstraint_sub_le G S₀ a k hC hc hKb hμ htail hBall hMult r₀).trans
      (Real.mul_exp_neg_truncationRadiusConstant_le hB hC₀ (half_pos hc) hg hn hS₀)
  refine ⟨hIcc, herr, ?_⟩
  have h1 : (∑ i, k i) *ᵥ WithLp.ofLp Ω = 0 := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ (hk i).2.2
  exact exists_posSemidef_gap_of_norm_sub_le hΩ hg (min_le_right _ _) (Matrix.le_iff.1 hgap) h1
    (nonneg_iff_posSemidef.1 (Finset.sum_nonneg fun i _ ↦ (hIcc i).1)) herr

end ProductTerms

end LGT

end
