/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Coordinates on a finite block Krylov basis

A self-adjoint operator on a finite-dimensional subspace can be given by a basis of
chains of iterates. Only the image of the last vector in a chain has to be supplied.
We allow chains of length zero to keep the reduced system of constant size.

This linear algebra belongs in QICLean once the interface for the SU(3) application
has settled.
-/

open scoped InnerProductSpace
noncomputable section

namespace ManyBody.Krylov

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] {W : Submodule ℂ H} {T : H →ₗ[ℂ] H} {b : ι → H} {x : κ → H}
  {a : ι → κ} {j : ι → ℕ} {m : κ → ℕ} {c : κ → ι → ℂ}

/-- A block Krylov basis. The starting vectors are `x r`, and the basis consists
of their iterates with labels `(a i, j i)`. Chain `r` has length `m r`; its only
column needing coefficients is the terminal one. -/
structure IsShiftBasis (W : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (b : ι → H) (x : κ → H) (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (c : κ → ι → ℂ) : Prop where
  independent : LinearIndependent ℂ b
  span : Submodule.span ℂ (Set.range b) = W
  invariant : ∀ y ∈ W, T y ∈ W
  symmetric : ∀ y ∈ W, ∀ z ∈ W, ⟪T y, z⟫_ℂ = ⟪y, T z⟫_ℂ
  start : ∀ r, x r ∈ W
  entry : ∀ i, (T ^ j i) (x (a i)) = b i
  bound : ∀ i, j i < m (a i)
  onto : ∀ r l, l < m r → ∃ i, a i = r ∧ j i = l
  terminal : ∀ r, (T ^ m r) (x r) = ∑ i, c r i • b i

/-- Overlaps with the seeds of the chains. -/
def seedMap (x : κ → H) : H →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun r ↦ innerₛₗ ℂ (x r)

@[simp]
theorem seedMap_apply (x : κ → H) (y : H) (r : κ) : seedMap x y r = ⟪x r, y⟫_ℂ := rfl

namespace IsShiftBasis

variable (h : IsShiftBasis W T b x a j m c)
include h

theorem mem (i : ι) : b i ∈ W := h.span ▸ Submodule.subset_span ⟨i, rfl⟩

theorem ext_zero {y : H} (hy : y ∈ W) (he : ∀ i, ⟪b i, y⟫_ℂ = 0) : y = 0 := by
  suffices hh : ∀ z ∈ W, ⟪z, y⟫_ℂ = 0 from inner_self_eq_zero.mp (hh y hy)
  rw [← h.span]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact he i
  | zero => exact inner_zero_left _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul r _ _ hz => rw [inner_smul_left, hz, mul_zero]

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

theorem inner_pow {y : H} (hy : y ∈ W) {μ : ℂ} (he : T y = μ • y) (r : κ) (k : ℕ) :
    ⟪(T ^ k) (x r), y⟫_ℂ = μ ^ k * ⟪x r, y⟫_ℂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, h.symmetric _
      (Module.End.pow_apply_mem_of_forall_mem _ h.invariant _ (h.start r)) _ hy, he,
      inner_smul_right, ih, pow_succ', mul_assoc]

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
