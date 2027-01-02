/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Commutator
import LGTLean.Net.Crossing.BandProjection

/-!
# Exponential decay under many commuting projections

Let `P i`, `i ∈ ι`, be pairwise commuting orthogonal projections on a finite-dimensional Hilbert
space and `W` a subspace with orthogonal projection `R = P_W`. Suppose that for every `i` there
are two unitaries `U`, `V` such that

* `U` and `V` commute with `R` and satisfy `U V = z V U` with `|1 - z| ≥ 1`;
* `U` and `V` are within `1/32` of contractions whose compressions by `P i` commute;
* in every nonempty finite set `J` not containing `i` there is, for each of `U` and `V`, a `j ∈ J`
  whose `P j` has commutator at most `4^(-|J|) / 64` with it.

This is the predicate `HasWitnesses`. Then, in Hilbert–Schmidt norm `hs` and with `σ = 127/128`,

    hs (P_I R) ≤ σ ^ |I| hs R

for the product `P_I` over a finite set `I`. Since `hs R² = dim W`, a unit vector `x` fixed by all
`P i`, `i ∈ I`, satisfies `|⟨x, y⟩|² ≤ dim W · σ ^ (2 |I|)` for every unit vector `y ∈ W`.

## Main definitions

* `ManyBody.Crossing.Tests.HasWitnesses`.

## Main results

* `ManyBody.Crossing.Tests.HasWitnesses.contract`, `ManyBody.Crossing.Tests.HasWitnesses.overlap`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

namespace Tests

variable {ι n : Type*} [Fintype n] [DecidableEq n]
  {R U V : Matrix n n ℂ} {I J S : Finset ι}
  {p : Tests ι n}

/-- For every index `i` there are unitaries `U`, `V` with `Witness R (P i) U V`: they commute with
`R`, commute with each other up to a phase away from one, and have approximations commuting after
compression by `P i`. Both satisfy `Decays` on every finite set of other indices. -/
def HasWitnesses (p : Tests ι n) (R : Matrix n n ℂ) : Prop :=
  ∀ i, ∃ U V, Witness R (p.P i) U V ∧
    ∀ I : Finset ι, i ∉ I → p.Decays U I ∧ p.Decays V I

/-- **Exponential decay.** If `p.HasWitnesses R`, then `hs (P_I R) ≤ σ ^ |I| hs R` for every
finite set `I` of indices, where `P_I` is the product of the projections and `σ = 127/128`. -/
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

/-- **Overlap with a subspace.** Let `p.HasWitnesses P_W` for the projection `P_W` onto `W`. If
`x` is a unit vector fixed by `P i` for all `i ∈ I`, and `y ∈ W` is a unit vector, then
`|⟨x, y⟩|² ≤ dim W · (σ²) ^ |I|` with `σ = 127/128`. -/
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
