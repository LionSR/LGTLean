/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.ShiftBasis

/-!
# Eigenvectors from overlaps with the starting vectors of a Krylov basis

Let `T` be symmetric on `W`, and let `W` have a basis of iterates `b i = T ^ (j i) (x (a i))` of
starting vectors `x r`, with `j i < m (a i)` and `T ^ (m r) (x r) = ∑ i, c r i • b i`
(`IsShiftBasis`). If `T y = μ y` and `u r = ⟪x r, y⟫`, taking the inner product of this expansion
with `y` gives

  `μ ^ (m r) * u r = ∑ i, conj (c r i) * μ ^ (j i) * u (a i)`   for every `r`.

These equations are `Compatible a j m c μ u`. Conversely every solution `u` consists of the overlaps
of a vector `y ∈ W` with `T y = μ y`. Chains of length zero are allowed.

## Main results

* `ManyBody.Krylov.IsShiftBasis.compatible`: the overlaps of an eigenvector satisfy the equations.
* `ManyBody.Krylov.IsShiftBasis.exists_eigen`: every solution comes from an eigenvector (or from
  zero).
-/

open scoped InnerProductSpace
noncomputable section

namespace ManyBody.Krylov

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] {W : Submodule ℂ H} {T : H →ₗ[ℂ] H} {b : ι → H} {x : κ → H}
  {a : ι → κ} {j : ι → ℕ} {m : κ → ℕ} {c : κ → ι → ℂ}

/-- The equations `μ ^ (m r) * u r = ∑ i, conj (c r i) * μ ^ (j i) * u (a i)` for the overlaps
`u r` of an eigenvector at `μ` with the starting vectors `x r` of a block Krylov basis. -/
def Compatible (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (c : κ → ι → ℂ)
    (μ : ℂ) (u : κ → ℂ) : Prop :=
  ∀ r, μ ^ m r * u r = ∑ i, star (c r i) * (μ ^ j i * u (a i))

namespace IsShiftBasis

variable (h : IsShiftBasis W T b x a j m c)
include h

/-- If `y ∈ W` and `T y = μ y`, the overlaps of `y` with the starting vectors satisfy
`Compatible`. -/
theorem compatible {y : H} (hy : y ∈ W) {μ : ℂ} (he : T y = μ • y) :
    Compatible a j m c μ (seedMap x y) := by
  intro r
  simp only [seedMap_apply, ← h.inner_pow hy he, h.terminal, sum_inner,
    inner_smul_left, h.entry, Complex.star_def]

/-- Every solution `u` of `Compatible` is the vector of overlaps of some `y ∈ W` with
`T y = μ y`. -/
theorem exists_eigen {μ : ℂ} {u : κ → ℂ} (hu : Compatible a j m c μ u) :
    ∃ y ∈ W ⊓ Module.End.eigenspace T μ, seedMap x y = u := by
  obtain ⟨y, hy, he⟩ := h.exists_overlaps fun i ↦ μ ^ j i * u (a i)
  have hp : ∀ r l, l ≤ m r → ⟪(T ^ l) (x r), y⟫_ℂ = μ ^ l * u r := by
    intro r l hl
    rcases eq_or_lt_of_le hl with rfl | hlt
    · rw [hu, h.terminal, sum_inner]
      simp only [inner_smul_left, he, Complex.star_def]
    · obtain ⟨i, rfl, rfl⟩ := h.onto r l hlt
      rw [h.entry, he]
  refine ⟨y, ⟨hy, Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp
    (h.ext_zero (W.sub_mem (h.invariant _ hy) (W.smul_mem μ hy)) fun i ↦ ?_))⟩, ?_⟩
  · rw [inner_sub_right, inner_smul_right, ← h.symmetric _ (h.mem i) _ hy, he, ← h.entry,
      ← mul_apply_eq_comp, ← pow_succ', hp _ _ (h.bound i), pow_succ', mul_assoc, sub_self]
  · funext r
    simpa using hp r 0 (Nat.zero_le _)

end IsShiftBasis

end ManyBody.Krylov

end
