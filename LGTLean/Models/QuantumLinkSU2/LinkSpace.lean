/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.LinkAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Prod

/-!
# Finite lattices of quantum links

The Hilbert space of a finite family of links with link spaces `ℂ^{ι e}` is the space of functions
of the configurations `q ∈ ∏ e, ι e` (`LGT.QuantumLinkSU2.LatticeSpace`), and an operator of the
link `e` acts on the coordinate `q e` (`LGT.QuantumLinkSU2.linkOp`). A lower bound for an operator
of a link space is a lower bound for the operator of the lattice
(`LGT.QuantumLinkSU2.le_inner_linkOp`).

The lowest energy of an operator on a subspace is the infimum of its expectation values in the unit
vectors of the subspace (`LGT.QuantumLinkSU2.groundEnergy`).
-/

open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumLinkSU2

section Lattice

variable {E : Type*} [Fintype E] [DecidableEq E] {ι : E → Type*} [∀ e, Fintype (ι e)]

/-- The Hilbert space of a family of links, with the link space `ℂ^{ι e}` on the link `e`. -/
abbrev LatticeSpace (ι : E → Type*) [∀ e, Fintype (ι e)] : Type _ :=
  EuclideanSpace ℂ (∀ e, ι e)

/-- A state of the lattice as a state of the link `e`, for fixed values `r` of the other links. -/
def slice (e : E) (r : ∀ f : { f // f ≠ e }, ι f) :
    LatticeSpace ι →ₗ[ℂ] EuclideanSpace ℂ (ι e) where
  toFun ψ := WithLp.toLp 2 fun j ↦ ψ ((Equiv.piSplitAt e ι).symm (j, r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator `A` of the link `e` on the space of the lattice. -/
def linkOp (e : E) (A : Module.End ℂ (EuclideanSpace ℂ (ι e))) :
    Module.End ℂ (LatticeSpace ι) where
  toFun ψ := WithLp.toLp 2 fun q ↦ A (slice e (Equiv.piSplitAt e ι q).2 ψ) (q e)
  map_add' ψ φ := by ext q; simp
  map_smul' c ψ := by ext q; simp

omit [Fintype E] in
theorem slice_linkOp (e : E) (A : Module.End ℂ (EuclideanSpace ℂ (ι e)))
    (r : ∀ f : { f // f ≠ e }, ι f) (ψ : LatticeSpace ι) :
    slice e r (linkOp e A ψ) = A (slice e r ψ) := by
  ext j
  change A (slice e (Equiv.piSplitAt e ι ((Equiv.piSplitAt e ι).symm (j, r))).2 ψ)
    ((Equiv.piSplitAt e ι ((Equiv.piSplitAt e ι).symm (j, r))).1) = _
  rw [Equiv.apply_symm_apply]

/-- The inner product of the lattice as the sum of the inner products of the slices. -/
theorem inner_eq_sum_slice (e : E) (φ ψ : LatticeSpace ι) :
    ⟪φ, ψ⟫_ℂ = ∑ r, ⟪slice e r φ, slice e r ψ⟫_ℂ := by
  simp only [PiLp.inner_apply]
  rw [← (Equiv.piSplitAt e ι).symm.sum_comp, Fintype.sum_prod_type_right]
  rfl

theorem norm_sq_eq_sum_slice (e : E) (ψ : LatticeSpace ι) :
    ‖ψ‖ ^ 2 = ∑ r, ‖slice e r ψ‖ ^ 2 := by
  have h := congrArg Complex.re (inner_eq_sum_slice e ψ ψ)
  rw [Complex.re_sum] at h
  simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using h

/-- **A lower bound for an operator of a link holds on the lattice.** -/
theorem le_inner_linkOp (e : E) {A : Module.End ℂ (EuclideanSpace ℂ (ι e))} {c : ℝ}
    (hA : ∀ v, c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re) (ψ : LatticeSpace ι) :
    c * ‖ψ‖ ^ 2 ≤ (⟪ψ, linkOp e A ψ⟫_ℂ).re := by
  rw [inner_eq_sum_slice e, Complex.re_sum, norm_sq_eq_sum_slice e, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ by rw [slice_linkOp]; exact hA _

end Lattice

section Ground

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The expectation values of `T` in the unit vectors of `K`. -/
def expectations (T : Module.End ℂ W) (K : Submodule ℂ W) : Set ℝ :=
  {x | ∃ v ∈ K, ‖v‖ = 1 ∧ x = (⟪v, T v⟫_ℂ).re}

/-- **The lowest energy of `T` on the subspace `K`**: the infimum of the expectation values in the
unit vectors of `K`. For `K = ⊥` it is `sInf ∅ = 0`. -/
def groundEnergy (T : Module.End ℂ W) (K : Submodule ℂ W) : ℝ := sInf (expectations T K)

variable {T : Module.End ℂ W} {K : Submodule ℂ W}

theorem expectations_nonempty (hK : K ≠ ⊥) : (expectations T K).Nonempty := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  exact ⟨_, ((‖v‖⁻¹ : ℝ) : ℂ) • v, K.smul_mem _ hv, by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)],
    rfl⟩

theorem expectations_bddBelow [FiniteDimensional ℂ W] : BddBelow (expectations T K) := by
  refine ⟨-‖LinearMap.toContinuousLinearMap T‖, ?_⟩
  rintro _ ⟨v, -, hv, rfl⟩
  have h1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (T v))
  have h2 := (LinearMap.toContinuousLinearMap T).le_opNorm v
  rw [hv, one_mul] at h1
  rw [hv, mul_one] at h2
  exact (abs_le.1 (h1.trans h2)).1

theorem groundEnergy_le [FiniteDimensional ℂ W] {v : W} (hv : v ∈ K) (h1 : ‖v‖ = 1) :
    groundEnergy T K ≤ (⟪v, T v⟫_ℂ).re :=
  csInf_le expectations_bddBelow ⟨v, hv, h1, rfl⟩

theorem le_groundEnergy (hK : K ≠ ⊥) {c : ℝ} (h : ∀ v ∈ K, ‖v‖ = 1 → c ≤ (⟪v, T v⟫_ℂ).re) :
    c ≤ groundEnergy T K := by
  refine le_csInf (expectations_nonempty hK) ?_
  rintro _ ⟨v, hv, h1, rfl⟩
  exact h v hv h1

end Ground

end LGT.QuantumLinkSU2
