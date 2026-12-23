/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Fock space of finitely many fermion modes as a Hilbert space

The norm and the `InnerProductSpace` structure of the inner product `LGT.FermionFock.fockInner` on
the Fock space `Λ(ℂⁿ)`, as scoped instances: `open scoped LGT.FermionFock` makes them available.
The space is finite-dimensional, hence complete, and all of its operators are bounded. The second
quantization `Λ(M)` is continuous in `M` (`LGT.FermionFock.continuous_secondQ_apply`).

This file mentions no gauge theory; it belongs in QICLean, with the Fock space.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n]

/-- The inner product of the Fock space as the core of an inner product space. -/
@[instance_reducible]
def fockCore : InnerProductSpace.Core ℂ (Fock n) where
  inner u v := fockInner n u v
  conj_inner_symm u v := star_fockInner v u
  re_inner_nonneg u := (Complex.nonneg_iff.mp (fockInner_self_nonneg u)).1
  add_left u v w := by rw [map_add, LinearMap.add_apply]
  smul_left u v z := by rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite _ h := fockInner_self_eq_zero_iff.mp h

/-- The norm of the Fock space, `‖u‖² = ⟨u, u⟩`. -/
scoped instance : NormedAddCommGroup (Fock n) :=
  fockCore.toNormedAddCommGroup

/-- The Fock space of finitely many modes as an inner product space. -/
scoped instance : InnerProductSpace ℂ (Fock n) :=
  .ofCore fockCore.toCore

theorem inner_eq_fockInner (u v : Fock n) : ⟪u, v⟫_ℂ = fockInner n u v :=
  rfl

/-- `‖u‖² = ⟨u, u⟩`. -/
theorem coe_norm_sq_eq_fockInner (u : Fock n) : ((‖u‖ ^ 2 : ℝ) : ℂ) = fockInner n u u := by
  rw [← inner_eq_fockInner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

scoped instance : FiniteDimensional ℂ (Fock n) :=
  let := modeOrder n
  Module.Basis.finiteDimensional_of_finite (basis n)

/-- An operator that preserves the inner product preserves the norm. -/
theorem norm_apply_eq_of_fockInner {K : Module.End ℂ (Fock n)}
    (hK : ∀ u v, fockInner n (K u) (K v) = fockInner n u v) (u : Fock n) : ‖K u‖ = ‖u‖ := by
  have h : ‖K u‖ ^ 2 = ‖u‖ ^ 2 := by
    exact_mod_cast (coe_norm_sq_eq_fockInner (K u)).trans
      ((hK u u).trans (coe_norm_sq_eq_fockInner u).symm)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- **The second quantization `Λ(M) v` is continuous in the matrix `M`.** -/
theorem continuous_secondQ_apply [DecidableEq n] (v : Fock n) :
    Continuous fun M : Matrix n n ℂ ↦ secondQ M v := by
  induction v using cdag_induction with
  | h1 => simpa only [secondQ_one_apply] using continuous_const
  | hadd x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | hsmul z x hx =>
    simp only [map_smul]
    exact hx.const_smul z
  | hcdag a x hx =>
    simp only [secondQ_cdag_apply]
    exact continuous_finsetSum _ fun b _ ↦ (continuous_id.matrix_elem b a).smul
      ((cdag b : Module.End ℂ (Fock n)).continuous_of_finiteDimensional.comp hx)

end FermionFock

end LGT

end
