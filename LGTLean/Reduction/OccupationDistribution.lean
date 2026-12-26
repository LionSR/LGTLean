/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TorusReflection
import LGTLean.Reduction.FluxTailDynamics

/-!
# The distribution of the numbers of fermions in a mixed state

* `LGT.stateDistribution π p ψ` is the distribution of the value of a function `π` of the
  configurations in the mixed state `∑_k p_k |ψ_k⟩⟨ψ_k|`:
  `ρ(ω) = ∑_k p_k ‖1_{π = ω} ψ_k‖²`. The mean values of the functions of `π` are those in the state
  (`LGT.sum_stateDistribution_mul`).
* `LGT.occupation x v` is the number of the fermions at the vertex `v` in the configuration `x` of a
  lattice with `N` fermion modes at each vertex, as an element of `{0, …, N}`.
-/

open LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

section Distribution

variable {X Ω η : Type*} [Fintype Ω]

/-- **The distribution of a function `π` of the configurations** in the state
`∑_k p_k |ψ_k⟩⟨ψ_k|`. -/
def stateDistribution (π : X → Ω) (p : η → ℝ) (ψ : η → ℓ²(X, ℂ)) (ω : Ω) : ℝ :=
  ∑' k, p k * ‖cut {x | π x = ω} (ψ k)‖ ^ 2

variable {π : X → Ω} {p : η → ℝ} {ψ : η → ℓ²(X, ℂ)}

omit [Fintype Ω] in
theorem stateDistribution_nonneg (hp : ∀ k, 0 ≤ p k) (ω : Ω) : 0 ≤ stateDistribution π p ψ ω :=
  tsum_nonneg fun k ↦ mul_nonneg (hp k) (sq_nonneg _)

/-- A function of `π` in a vector state. -/
theorem sum_norm_cut_sq_mul (F : Ω → ℝ) (φ : ℓ²(X, ℂ)) :
    ∑ ω, F ω * ‖cut {x | π x = ω} φ‖ ^ 2 = ∑' x, F (π x) * ‖φ x‖ ^ 2 := by
  classical
  have h1 : ∀ ω, Summable fun x ↦ F ω * ‖cut {x | π x = ω} φ x‖ ^ 2 := fun ω ↦
    (summable_norm_sq _).mul_left _
  have h2 : ∀ ω, F ω * ‖cut {x | π x = ω} φ‖ ^ 2 =
      ∑' x, F ω * ‖cut {x | π x = ω} φ x‖ ^ 2 := fun ω ↦ by
    rw [tsum_mul_left]
    rw [tsum_norm_sq]
  rw [Finset.sum_congr rfl fun ω _ ↦ h2 ω, ← Summable.tsum_finsetSum fun ω _ ↦ h1 ω]
  refine tsum_congr fun x ↦ ?_
  rw [Finset.sum_eq_single_of_mem (π x) (Finset.mem_univ _) fun ω _ hω ↦ ?_]
  · rw [cut_apply_of_mem (by simp)]
  · rw [cut_apply_of_notMem (by simpa using hω.symm)]
    simp

/-- **The mean value of a function of `π`** in its distribution is that in the state. -/
theorem sum_stateDistribution_mul (hp : ∀ k, 0 ≤ p k) (hs : Summable p) (hψ : ∀ k, ‖ψ k‖ = 1)
    (F : Ω → ℝ) :
    ∑ ω, stateDistribution π p ψ ω * F ω = ∑' k, p k * ∑' x, F (π x) * ‖ψ k x‖ ^ 2 := by
  have h1 : ∀ ω, Summable fun k ↦ p k * ‖cut {x | π x = ω} (ψ k)‖ ^ 2 := fun ω ↦ by
    refine hs.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (sq_nonneg _)) fun k ↦ ?_
    refine mul_le_of_le_one_right (hp k) (pow_le_one₀ (norm_nonneg _) ?_)
    exact (norm_cut_apply_le _ _).trans_eq (hψ k)
  simp only [stateDistribution, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun ω _ ↦ (h1 ω).mul_right _]
  refine tsum_congr fun k ↦ ?_
  rw [← sum_norm_cut_sq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- The distribution is a probability distribution. -/
theorem sum_stateDistribution (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (hψ : ∀ k, ‖ψ k‖ = 1) :
    ∑ ω, stateDistribution π p ψ ω = 1 := by
  have h := sum_stateDistribution_mul (π := π) hp hs.summable hψ fun _ ↦ 1
  simp only [mul_one, one_mul] at h
  rw [h, ← hs.tsum_eq]
  exact tsum_congr fun k ↦ by rw [tsum_norm_sq, hψ k, one_pow, mul_one]

/-- The probability of a set of values. -/
theorem eventWeight_stateDistribution (hp : ∀ k, 0 ≤ p k) (hs : Summable p)
    (hψ : ∀ k, ‖ψ k‖ = 1) (S : Set Ω) :
    eventWeight (stateDistribution π p ψ) S = ∑' k, p k * ‖cut (π ⁻¹' S) (ψ k)‖ ^ 2 := by
  classical
  have h := sum_stateDistribution_mul (π := π) hp hs hψ (S.indicator 1)
  have h1 : eventWeight (stateDistribution π p ψ) S =
      ∑ ω, stateDistribution π p ψ ω * S.indicator 1 ω :=
    Finset.sum_congr rfl fun ω _ ↦ by simp [Set.indicator_apply]
  rw [h1, h]
  refine tsum_congr fun k ↦ ?_
  rw [norm_cut_sq]
  congr 1
  refine tsum_congr fun x ↦ ?_
  by_cases hx : π x ∈ S <;> simp [hx]

end Distribution

/-- **The number of fermions** at a vertex, as an element of `{0, …, N}`. -/
def occupation {κ V E : Type*} {N : ℕ} (x : E ⊕ V → κ × Finset (Fin N)) (v : V) : Fin (N + 1) :=
  ⟨(x (.inr v)).2.card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩

end LGT
