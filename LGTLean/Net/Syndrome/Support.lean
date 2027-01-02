/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Energy
import LGTLean.Net.Syndrome.Pure

/-!
# The energy of a state that violates few checks

Let `P j`, for `j` in a finite type `ι`, be commuting orthogonal projections on `ℂⁿ` (`Checks P`),
and let `H = count P = ∑ j, (1 - P j)`. Let `v` be a unit vector with `P j v = v` for all `j`
outside a finite set `R`. Then `v` lies in the span of the eigenvectors of `H` with eigenvalue at
most `|R|`.

Proof: in an orthonormal basis of common eigenvectors (`Outcomes P`), a basis vector that fails a
check outside `R` is orthogonal to `v`. So `v` is supported on basis vectors that fail only checks
in `R`, and these have energy at most `|R|`. This is stronger than the bound `⟪v, H v⟫ ≤ |R|` on
the mean.

## Main results

* `ManyBody.Syndrome.Outcomes.support`: the basis vectors with nonzero probability in the state
  `v`.
* `ManyBody.Syndrome.Checks.spectral_support`: the spectral statement.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome


variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}


/-- Let `v` be fixed by every `P j` with `j ∉ R`. If the `i`-th vector of a common eigenbasis has
nonzero probability in the state `|v⟩⟨v|`, then it fails only checks in `R`. -/
theorem Outcomes.support (h : Checks P) (y : Outcomes P) (hv : ∀ j ∉ R, P j v = v)
    (i : n) (hi : prob y.U (vecMulVec v.ofLp (star v.ofLp)) i ≠ 0) :
    y.bad i ⊆ R := by
  intro j hj
  by_contra h'
  have he := (h.projection j).isSymmetric (ket y.U i) v
  rw [y.fails i j hj, inner_zero_left, hv j h'] at he
  have hz : (y.Uᴴ *ᵥ v.ofLp) i = 0 := by
    rw [he, PiLp.inner_apply]
    simp [ket, mulVec, dotProduct, RCLike.inner_apply, mul_comm]
  apply hi
  rw [prob, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, hz, zero_mul, Complex.zero_re]

open LGT

omit [DecidableEq n] in
/-- Let `H = ∑ j, (1 - P j)` for commuting orthogonal projections `P j`. A unit vector fixed by
every `P j` with `j ∉ R` lies in the spectral subspace of `H` for the eigenvalues at most `|R|`. -/
theorem Checks.spectral_support [Fintype ι] (h : Checks P)
    {H : Module.End ℂ ℋ} (hh : H = count P) (hv : ∀ j ∉ R, P j v = v) (hn : ‖v‖ = 1) :
    v ∈ spectralSubspace H (Set.Iic (R.card : ℝ)) := by
  classical
  obtain ⟨y⟩ := h.outcomes
  let ρ := vecMulVec v.ofLp (star v.ofLp)
  have ht : ρ.trace = 1 := by
    unfold ρ
    rw [trace_vecMulVec]
    change ⟪v, v⟫_ℂ = _
    simp [inner_self_eq_norm_sq_to_K, hn]
  let W := spectralSubspace H (Set.Iic (R.card : ℝ))
  have hp : ‖W.starProjection v‖ ^ 2 = 1 := by
    rw [← pure_weight, y.cutoff h hh, ← prob_total y.unit ht]
    apply sum_subset (filter_subset ..)
    intro i hi hi'
    by_contra hh'
    exact hi' (mem_filter.2 ⟨hi, card_le_card (y.support h hv i hh')⟩)
  rw [W.mem_iff_norm_starProjection, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hn, hp, one_pow]

end ManyBody.Syndrome

end
