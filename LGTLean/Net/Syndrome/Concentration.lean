/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Tiles

/-!
# Energy concentration from patch tests

The input is any normalized density matrix. At zero discount and
zero threshold one recovers the probability of the full ground space.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}

variable [DecidableEq ι] [Fintype J] [DecidableEq J] {D : J → Finset ι}

open LGT
open scoped ComplexOrder

omit [DecidableEq J] in
/-- **Joint success bounds force large energy.** The mean is
bounded below linearly in the number of patches. The second
conclusion is a family of exponential lower-tail estimates. -/
theorem Checks.concentration [Fintype ι] (h : Checks P)
    {H : Module.End ℂ ℋ} (he : H = count P)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hc : ∀ T : Finset J, ((clean P (T.biUnion D)).starProjectionMatrix * ρ).trace.re ≤
      a ^ T.card) :
    (1 - a) * Fintype.card J ≤ (toEuclideanLin.symm H * ρ).trace.re ∧
      ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      z ^ k * ((spectralSubspace H (Set.Iic (k : ℝ))).starProjectionMatrix * ρ).trace.re ≤
        ((1 - z) * a + z) ^ Fintype.card J := by
  classical
  obtain ⟨y⟩ := h.outcomes
  have hl := y.law h hρ ht hc
  have hp (i) := pays hd (y.bad i)
  rw [y.mean he]
  refine ⟨hl.mean hp, fun k z hz hz' ↦ ?_⟩
  rw [y.cutoff h he]
  exact hl.tail hp hz hz' k

end ManyBody.Syndrome

end
