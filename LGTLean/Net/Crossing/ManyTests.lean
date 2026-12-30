/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Commutator
import LGTLean.Net.Crossing.BandProjection

/-!
# Exponential suppression by many compatible tests

For each test use two symmetries of the same subspace. They need not
preserve individual vectors. We need no independence assumption on
the outcomes and no scalar compression estimate on unions of regions.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

namespace Tests

variable {ι n : Type*} [Fintype n] [DecidableEq n]
  {R U V : Matrix n n ℂ} {I J S : Finset ι}
  {p : Tests ι n}

/-- Each test has its own pair of symmetries. They must satisfy the
commutator estimate on arbitrary subfamilies of the other tests. -/
def HasWitnesses (p : Tests ι n) (R : Matrix n n ℂ) : Prop :=
  ∀ i, ∃ U V, Witness R (p.P i) U V ∧
    ∀ I : Finset ι, i ∉ I → p.Decays U I ∧ p.Decays V I

/-- **Multiplicative amplification.** Every additional compatible test
removes a fixed fraction from the bound on the surviving weight. -/
theorem HasWitnesses.contract (h : p.HasWitnesses R) (I : Finset ι) :
    hs (p.joint I * R) ≤ survival ^ I.card * hs R := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [joint_empty]
    have hp : ∀ S ⊆ I.erase i, hs (p.joint S * R) ≤ survival ^ S.card * hs R :=
      fun S hS ↦ ih S (Finset.ssubset_of_subset_of_ssubset hS (erase_ssubset hi))
    obtain ⟨U, V, hw, hh⟩ := h i
    obtain ⟨hu, hv⟩ := hh (I.erase i) (notMem_erase _ _)
    rw [joint_erase p hi, ← card_erase_add_one hi, pow_succ', mul_assoc survival]
    exact hw.contract (p.proj _) (hp _ Subset.rfl) (hu.drift_le hp) (hv.drift_le hp)

/-- **Overlap with the full band.** An input passing the indicated tests
has small overlap with every vector of the subspace. There is just one
prefactor for the dimension of the subspace. -/
theorem HasWitnesses.overlap {W : Submodule ℂ (EuclideanSpace ℂ n)}
    (h : p.HasWitnesses W.starProjectionMatrix) (I : Finset ι)
    {x y : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hpass : ∀ i ∈ I, toEuclideanLin (p.P i) x = x) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * (survival ^ 2) ^ I.card := by
  have he := overlap_le_hs (p.joint_proj I) (p.joint_fix hpass) hy
  rw [hx, hy', one_mul, mul_one] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) (he.trans (h.contract I)) 2).trans_eq ?_
  rw [mul_pow, hs_band, ← pow_mul, ← pow_mul, Nat.mul_comm I.card, mul_comm]

end Tests

end ManyBody.Crossing

end
