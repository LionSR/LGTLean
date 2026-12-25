/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Hamiltonian.Constraint.CrossingBudget

/-!
# The budget of a cut for constraints whose number depends on the site

The truncated constraints near a set `S₀` of sites act on balls. For a cut `B ⊆ S₀` the bound of the
moments of the surprisal contains `1 + ∑_i log² (e d_i)`, the sum over the constraints that cross the
cut, `d_i` the dimension of the ball (`ManyBody.cutLogBudget`). QICLean bounds it for sites of equal
dimension, each with at most `μ` constraints (`ManyBody.cutLogBudget_designatedSupport_le`).

Only constraints with an anchor within distance `r₀` of the cut region can cross the cut, and only the
sites within distance `2 r₀` enter their balls. So the two bounds are needed there only
(`LGT.ProductTerms.cutLogBudget_le`): at most `μ` constraints at a site within distance `r₀` of `B`, and
dimension at most `e^λ` of a site within distance `2 r₀`. The number of constraints and the dimensions
may grow away from `B`, as they do for a cutoff that grows with the distance.

The statements mention no gauge theory and belong in QICLean.

## Main results

* `LGT.ProductTerms.card_crossingTerms_le` — the number of constraints that cross a cut.
* `LGT.ProductTerms.cutLogBudget_le` — **the budget of a cut**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.5, as formalized in QICLean. The manuscript was not consulted for this file; the
  number is that recorded in QICLean.
-/

open ManyBody Entropy

noncomputable section

namespace LGT

namespace ProductTerms

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*} [Fintype κ] {G : SimpleGraph V}
  {S₀ B : Finset V} {r₀ : ℕ} {a : κ → V} {Kb μ : ℝ}

omit [DecidableEq V] in
/-- A constraint that crosses a cut `B ⊆ S₀` has its anchor within distance `r₀` of `B`. -/
theorem exists_edist_le_of_mem_crossingTerms (hB : B ⊆ S₀) {i : κ}
    (hi : i ∈ crossingTerms (fun i ↦ designatedSupport G S₀ r₀ (a i)) B) :
    ∃ y ∈ B, G.edist (a i) y ≤ r₀ := by
  obtain ⟨-, -, hsupp⟩ := truncationRadius_eq_of_mem_crossingTerms hB hi
  obtain ⟨⟨y, hy, hyB⟩, -⟩ := mem_crossingTerms.1 hi
  simp only [hsupp, mem_graphBall] at hy
  exact ⟨y, hyB, hy⟩

/-- **The number of constraints that cross a cut** is at most `2 μ K_b (r₀ + 1)²` times the number of
cut edges, if the sites within distance `r₀` of `B` anchor at most `μ` constraints each. -/
theorem card_crossingTerms_le [DecidableRel G.Adj] (hB : B ⊆ S₀) (hμ : 0 ≤ μ)
    (hBall : ∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2)
    (hMult : ∀ x, (∃ y ∈ B, G.edist x y ≤ r₀) →
      ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤ μ) :
    ((crossingTerms (fun i ↦ designatedSupport G S₀ r₀ (a i)) B).card : ℝ) ≤
      2 * μ * Kb * ((r₀ : ℝ) + 1) ^ 2 * (G.interedges B Bᶜ).card := by
  classical
  -- the constraints with an anchor near the cut region
  let P : κ → Prop := fun i ↦ ∃ y ∈ B, G.edist (a i) y ≤ r₀
  have h := card_crossingTerms_designatedSupport_le (κ := {i // P i}) G S₀ r₀ (fun i ↦ a i) hB hμ
    hBall fun x ↦ by
      by_cases hx : ∃ y ∈ B, G.edist x y ≤ r₀
      · refine le_trans ?_ (hMult x hx)
        exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
          (fun i hi ↦ by simpa using hi) Subtype.val_injective.injOn
      · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
        · exact hμ
        · rintro i - rfl
          exact hx i.property
  refine le_trans ?_ h
  exact_mod_cast Finset.card_le_card_of_surjOn Subtype.val fun i hi ↦
    ⟨⟨i, exists_edist_le_of_mem_crossingTerms hB hi⟩, by
      simpa only [Finset.mem_coe, mem_crossingTerms] using hi, rfl⟩

/-- **The budget of a cut.** Let `B ⊆ S₀`, let a site within distance `r₀` of `B` anchor at most `μ`
constraints, and let a site within distance `2 r₀` have dimension `n_x ≥ 1` with `log n_x ≤ λ`. Then
the budget of the truncated constraints at the cut `B` is at most
`max {1, 2 μ K_b (1 + K_b λ)²} (1 + |∂B|) (r₀ + 1)⁶`. -/
theorem cutLogBudget_le [DecidableRel G.Adj] (hB : B ⊆ S₀) (hKb : 0 ≤ Kb) (hμ : 0 ≤ μ)
    (hBall : ∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2)
    (hMult : ∀ x, (∃ y ∈ B, G.edist x y ≤ r₀) →
      ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤ μ)
    {n : V → ℕ} (hn : ∀ x, 1 ≤ n x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hdim : ∀ x, (∃ y ∈ B, G.edist x y ≤ 2 * r₀) → Real.log (n x) ≤ lam) :
    cutLogBudget (fun i ↦ designatedSupport G S₀ r₀ (a i)) n B ≤
      max 1 (2 * μ * Kb * (1 + Kb * lam) ^ 2) * (1 + (G.interedges B Bᶜ).card) *
        ((r₀ : ℝ) + 1) ^ 6 := by
  classical
  set R := (r₀ : ℝ) + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [(Nat.cast_nonneg r₀ : (0 : ℝ) ≤ r₀)]
  set b : ℝ := ((G.interedges B Bᶜ).card : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set D := fun i ↦ designatedSupport G S₀ r₀ (a i)
  have hterm : ∀ i ∈ crossingTerms D B,
      Real.log (Real.exp 1 * (supportDim n (D i) : ℕ)) ^ 2 ≤ (1 + Kb * lam) ^ 2 * R ^ 4 := by
    intro i hi
    obtain ⟨-, -, hsupp⟩ := truncationRadius_eq_of_mem_crossingTerms hB hi
    obtain ⟨y, hy, hay⟩ := exists_edist_le_of_mem_crossingTerms hB hi
    have hpos : ∀ x, (0 : ℝ) < n x := fun x ↦ by exact_mod_cast hn x
    have hprod : (0 : ℝ) < ∏ x ∈ D i, (n x : ℝ) := Finset.prod_pos fun x _ ↦ hpos x
    have h0 : 0 ≤ Real.log (∏ x ∈ D i, (n x : ℝ)) := by
      rw [Real.log_prod fun x _ ↦ (hpos x).ne']
      exact Finset.sum_nonneg fun x _ ↦ Real.log_nonneg (by exact_mod_cast hn x)
    have h1 : Real.log (∏ x ∈ D i, (n x : ℝ)) ≤ Kb * R ^ 2 * lam := by
      rw [Real.log_prod fun x _ ↦ (hpos x).ne']
      refine (Finset.sum_le_card_nsmul _ _ lam fun x hx ↦ hdim x ⟨y, hy, ?_⟩).trans ?_
      · have hx' : G.edist (a i) x ≤ r₀ := by
          have : x ∈ graphBall G (a i) r₀ := hsupp ▸ hx
          exact mem_graphBall.1 this
        calc G.edist x y ≤ G.edist x (a i) + G.edist (a i) y := G.edist_triangle
          _ ≤ r₀ + r₀ := add_le_add (by rwa [SimpleGraph.edist_comm]) hay
          _ = 2 * r₀ := (two_mul _).symm
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hlam
        change ((designatedSupport G S₀ r₀ (a i)).card : ℝ) ≤ _
        rw [hsupp]
        exact hBall _ _
    rw [supportDim, Nat.cast_prod, Real.log_mul (Real.exp_pos 1).ne' hprod.ne', Real.log_exp]
    have h2 : 1 + Real.log (∏ x ∈ D i, (n x : ℝ)) ≤ (1 + Kb * lam) * R ^ 2 := by
      nlinarith [one_le_pow₀ hR1 (n := 2)]
    calc _ ≤ ((1 + Kb * lam) * R ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = _ := by ring
  set K := 2 * μ * Kb * (1 + Kb * lam) ^ 2
  have hcard := card_crossingTerms_le (a := a) (r₀ := r₀) hB hμ hBall hMult
  have hsum : ∑ i ∈ crossingTerms D B, Real.log (Real.exp 1 * (supportDim n (D i) : ℕ)) ^ 2 ≤
      K * b * R ^ 6 := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ (2 * μ * Kb * R ^ 2 * b) * ((1 + Kb * lam) ^ 2 * R ^ 4) := by gcongr
      _ = _ := by simp only [K]; ring
  have h6 : 1 ≤ R ^ 6 := one_le_pow₀ hR1
  have h7 : K * b * R ^ 6 ≤ max 1 K * b * R ^ 6 := by gcongr; exact le_max_right _ _
  have h8 : (1 : ℝ) ≤ max 1 K * R ^ 6 := by nlinarith [le_max_left 1 K]
  have h9 : cutLogBudget D n B =
      1 + ∑ i ∈ crossingTerms D B, Real.log (Real.exp 1 * (supportDim n (D i) : ℕ)) ^ 2 := rfl
  rw [h9]
  calc _ ≤ max 1 K * R ^ 6 + max 1 K * b * R ^ 6 := by linarith
    _ = _ := by ring

end ProductTerms

end LGT
