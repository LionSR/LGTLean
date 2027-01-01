/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# What an injective intertwiner transports

The reductions of this library (elimination of the gauge field, elimination of matter) are
stated as `H ∘ W = W ∘ H'` with `W` injective. This file draws the consequences: `W` carries the
eigenvectors of `H'` to eigenvectors of `H` with the same eigenvalue, and an eigenvector of `H`
in the range of `W` comes from an eigenvector of `H'`. The eigenspace of `H'` is the preimage
under `W` of the eigenspace of `H`, so the spectrum of `H'` is the part of the spectrum of `H`
seen on the range of `W`.

The statements are plain linear algebra over a commutative ring and mention no gauge theory.

## Main results

* `LinearMap.pow_comp_of_comp_eq` — `H ∘ W = W ∘ H'` gives `Hⁿ ∘ W = W ∘ H'ⁿ`.
* `LinearMap.eigenspace_eq_comap_of_comp_eq` — the eigenspaces of `H'` are the preimages of
  those of `H`.
* `LinearMap.hasEigenvalue_of_comp_eq` — every eigenvalue of `H'` is an eigenvalue of `H`.
* `LinearMap.range_le_of_comp_eq` — the range of `W` is invariant under `H`.
* `Module.Basis.repr_apply_eq_mul_of_apply_eq_smul` — coordinates under a diagonal operator.
* `Module.Basis.apply_eq_zero_iff_of_apply_eq_smul` — the kernel of a diagonal operator.
-/

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {H : Module.End R N} {H' : Module.End R M} {W : M →ₗ[R] N}

theorem pow_comp_of_comp_eq (h : H ∘ₗ W = W ∘ₗ H') (n : ℕ) :
    (H ^ n) ∘ₗ W = W ∘ₗ (H' ^ n) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      h, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

/-- The range of `W` is invariant under `H`. -/
theorem range_le_of_comp_eq (h : H ∘ₗ W = W ∘ₗ H') :
    (range W).map H ≤ range W := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨H' x, by simpa using (congrArg (· x) h).symm⟩

/-- For an injective `W` with `H ∘ W = W ∘ H'`, the eigenspace of `H'` for `μ` is the preimage
under `W` of the eigenspace of `H` for `μ`. -/
theorem eigenspace_eq_comap_of_comp_eq (h : H ∘ₗ W = W ∘ₗ H') (hW : Function.Injective W)
    (μ : R) : Module.End.eigenspace H' μ = (Module.End.eigenspace H μ).comap W := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, Submodule.mem_comap]
  have hx : H (W x) = W (H' x) := by simpa using congrArg (· x) h
  rw [hx, ← map_smul]
  exact ⟨fun hx' ↦ by rw [hx'], fun hx' ↦ hW hx'⟩

/-- `W` sends an eigenvector of `H'` to an eigenvector of `H` with the same eigenvalue. -/
theorem apply_mem_eigenspace_of_comp_eq (h : H ∘ₗ W = W ∘ₗ H') {μ : R} {x : M}
    (hx : x ∈ Module.End.eigenspace H' μ) : W x ∈ Module.End.eigenspace H μ := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [show H (W x) = W (H' x) by simpa using congrArg (· x) h, hx, map_smul]

/-- For an injective `W` with `H ∘ W = W ∘ H'`, every eigenvalue of `H'` is an eigenvalue of
`H`. -/
theorem hasEigenvalue_of_comp_eq (h : H ∘ₗ W = W ∘ₗ H') (hW : Function.Injective W) {μ : R}
    (hμ : Module.End.HasEigenvalue H' μ) : Module.End.HasEigenvalue H μ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hμ)
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨apply_mem_eigenspace_of_comp_eq h hx, ?_⟩
  exact fun h0 ↦ hx0 (hW (h0.trans (map_zero W).symm))

end LinearMap

namespace Module.Basis

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The coordinates of the image of a vector under an operator that is diagonal in a basis are
the coordinates of the vector multiplied by the diagonal entries. -/
theorem repr_apply_eq_mul_of_apply_eq_smul (b : Module.Basis ι R M) (O : M →ₗ[R] M)
    (d : ι → R) (hO : ∀ i, O (b i) = d i • b i) (x : M) (i : ι) :
    b.repr (O x) i = d i * b.repr x i := by
  classical
  have h : (FunLike.evalLinearMap R (ι →₀ R) i ∘ₗ b.repr.toLinearMap ∘ₗ O) =
      d i • (FunLike.evalLinearMap R (ι →₀ R) i ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
    by_cases hji : i = j
    · subst hji
      simp [hO, FunLike.evalLinearMap_apply]
    · simp [hO, FunLike.evalLinearMap_apply, hji]
  simpa [FunLike.evalLinearMap_apply] using congrArg (· x) h

/-- A vector is annihilated by an operator that is diagonal in a basis exactly when each of its
coordinates vanishes or the corresponding diagonal entry does. -/
theorem apply_eq_zero_iff_of_apply_eq_smul [NoZeroDivisors R] (b : Module.Basis ι R M)
    (O : M →ₗ[R] M) (d : ι → R) (hO : ∀ i, O (b i) = d i • b i) (x : M) :
    O x = 0 ↔ ∀ i, d i = 0 ∨ b.repr x i = 0 := by
  constructor
  · intro h i
    have := b.repr_apply_eq_mul_of_apply_eq_smul O d hO x i
    rw [h, map_zero, Finsupp.zero_apply] at this
    exact mul_eq_zero.mp this.symm
  · intro h
    refine b.ext_elem fun i ↦ ?_
    rw [b.repr_apply_eq_mul_of_apply_eq_smul O d hO x i, map_zero, Finsupp.zero_apply]
    rcases h i with h | h <;> simp [h]

/-- The coordinates of the image of a vector under an operator that permutes a basis along `σ`
are the coordinates of the vector, moved along `σ`. -/
theorem repr_apply_eq_of_apply_eq_basis (b : Module.Basis ι R M) (O : M →ₗ[R] M) (σ : ι ≃ ι)
    (hO : ∀ i, O (b i) = b (σ i)) (x : M) (i : ι) : b.repr (O x) (σ i) = b.repr x i := by
  classical
  have h : (FunLike.evalLinearMap R (ι →₀ R) (σ i) ∘ₗ b.repr.toLinearMap ∘ₗ O) =
      FunLike.evalLinearMap R (ι →₀ R) i ∘ₗ b.repr.toLinearMap := b.ext fun j ↦ by
    by_cases hji : i = j
    · subst hji
      simp [hO, FunLike.evalLinearMap_apply]
    · simp [hO, FunLike.evalLinearMap_apply, hji, σ.injective.ne hji]
  simpa [FunLike.evalLinearMap_apply] using congrArg (· x) h

end Module.Basis
