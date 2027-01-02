/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Block Krylov bases and overlaps with the starting vectors

Let `H` be a complex inner product space, `W` a subspace with a finite basis, and `T` a linear map
of `H` that preserves `W` and is symmetric on it. Suppose that `W` has a basis consisting of
iterates `T ^ l (x r)`, `0 ≤ l < m r`, of starting vectors `x r ∈ W`, indexed by `r : κ`. The
iterates of one starting vector form a chain of length `m r`. Within a chain `T` shifts the basis,
and only the vectors `T ^ (m r) (x r)` have to be expanded, with coefficients `c r i`. This is the
structure `IsShiftBasis`. Chains of length zero are allowed.

A vector `y` is described by its overlaps with the starting vectors, `seedMap x y = (⟪x r, y⟫)_r`.
If `T y = μ y`, then `⟪T ^ k (x r), y⟫ = μ ^ k ⟪x r, y⟫`, so the overlaps determine `y`.

## Main definitions

* `ManyBody.Krylov.IsShiftBasis`: a basis of `W` consisting of iterates of starting vectors.
* `ManyBody.Krylov.seedMap`: the overlaps with the starting vectors.

## Main results

* `ManyBody.Krylov.IsShiftBasis.exists_overlaps`: the overlaps with the basis can be prescribed.
* `ManyBody.Krylov.IsShiftBasis.seed_injective`: the overlaps with the starting vectors determine
  the vectors of `W` in an eigenspace of `T`.
-/

open scoped InnerProductSpace
noncomputable section

namespace ManyBody.Krylov

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] {W : Submodule ℂ H} {T : H →ₗ[ℂ] H} {b : ι → H} {x : κ → H}
  {a : ι → κ} {j : ι → ℕ} {m : κ → ℕ} {c : κ → ι → ℂ}

/-- A block Krylov basis of `W` for `T`. The basis vectors are `b i = T ^ (j i) (x (a i))`, where
`a i` is the index of the starting vector and `j i < m (a i)` the exponent; each pair `(r, l)` with
`l < m r` occurs. The coefficients `c r i` expand the first iterate `T ^ (m r) (x r)` that is not a
basis vector. -/
structure IsShiftBasis (W : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (b : ι → H) (x : κ → H) (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (c : κ → ι → ℂ) : Prop where
  /-- The vectors `b i` are linearly independent. -/
  independent : LinearIndependent ℂ b
  /-- The vectors `b i` span `W`. -/
  span : Submodule.span ℂ (Set.range b) = W
  /-- `T` preserves `W`. -/
  invariant : ∀ y ∈ W, T y ∈ W
  /-- `T` is symmetric on `W`. -/
  symmetric : ∀ y ∈ W, ∀ z ∈ W, ⟪T y, z⟫_ℂ = ⟪y, T z⟫_ℂ
  /-- The starting vectors lie in `W`. -/
  start : ∀ r, x r ∈ W
  /-- The basis vector `b i` is the iterate `T ^ (j i)` of the starting vector `x (a i)`. -/
  entry : ∀ i, (T ^ j i) (x (a i)) = b i
  /-- The exponent of a basis vector is smaller than the length of its chain. -/
  bound : ∀ i, j i < m (a i)
  /-- Every exponent below `m r` occurs in chain `r`. -/
  onto : ∀ r l, l < m r → ∃ i, a i = r ∧ j i = l
  /-- The expansion of the iterate following the last basis vector of each chain. -/
  terminal : ∀ r, (T ^ m r) (x r) = ∑ i, c r i • b i

/-- The linear map `y ↦ (⟪x r, y⟫)_r` of overlaps with a family of vectors `x`. -/
def seedMap (x : κ → H) : H →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun r ↦ innerₛₗ ℂ (x r)

@[simp]
theorem seedMap_apply (x : κ → H) (y : H) (r : κ) : seedMap x y r = ⟪x r, y⟫_ℂ := rfl

namespace IsShiftBasis

variable (h : IsShiftBasis W T b x a j m c)
include h

theorem mem (i : ι) : b i ∈ W := h.span ▸ Submodule.subset_span ⟨i, rfl⟩

/-- A vector of `W` orthogonal to all basis vectors vanishes. -/
theorem ext_zero {y : H} (hy : y ∈ W) (he : ∀ i, ⟪b i, y⟫_ℂ = 0) : y = 0 := by
  suffices hh : ∀ z ∈ W, ⟪z, y⟫_ℂ = 0 from inner_self_eq_zero.mp (hh y hy)
  rw [← h.span]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact he i
  | zero => exact inner_zero_left _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul r _ _ hz => rw [inner_smul_left, hz, mul_zero]

/-- For every `v : ι → ℂ` there is a vector `y ∈ W` with `⟪b i, y⟫ = v i` for all `i`. -/
theorem exists_overlaps (v : ι → ℂ) : ∃ y ∈ W, ∀ i, ⟪b i, y⟫_ℂ = v i := by
  let L := (seedMap b).comp W.subtype
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact Subtype.ext (h.ext_zero y.property fun i ↦ congrFun (LinearMap.mem_ker.mp hy) i)
  have : FiniteDimensional ℂ W := FiniteDimensional.of_injective L hinj
  have hd : Module.finrank ℂ W = Module.finrank ℂ (ι → ℂ) := by
    rw [← h.span, finrank_span_eq_card h.independent, Module.finrank_pi]
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj v
  exact ⟨y, y.property, fun i ↦ congrFun hy i⟩

/-- If `y ∈ W` and `T y = μ y`, then `⟪T ^ k (x r), y⟫ = μ ^ k ⟪x r, y⟫`. -/
theorem inner_pow {y : H} (hy : y ∈ W) {μ : ℂ} (he : T y = μ • y) (r : κ) (k : ℕ) :
    ⟪(T ^ k) (x r), y⟫_ℂ = μ ^ k * ⟪x r, y⟫_ℂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, h.symmetric _
      (Module.End.pow_apply_mem_of_forall_mem _ h.invariant _ (h.start r)) _ hy, he,
      inner_smul_right, ih, pow_succ', mul_assoc]

/-- On the eigenspace of `T` in `W` for any `μ`, the overlaps with the starting vectors determine
the vector. -/
theorem seed_injective (μ : ℂ) :
    Function.Injective ((seedMap x).comp (W ⊓ Module.End.eigenspace T μ).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  refine Subtype.ext (h.ext_zero y.property.1 fun i ↦ ?_)
  have h0 : ⟪x (a i), (y : H)⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hy) (a i)
  rw [← h.entry i, h.inner_pow y.property.1 (Module.End.mem_eigenspace_iff.mp y.property.2),
    h0, mul_zero]

end IsShiftBasis

end ManyBody.Krylov

end
