/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.Defs
import LGTLean.Realization.ConfigurationValue
import LGTLean.Realization.EigenProducts

/-!
# Vectors with a given electric energy on every link

*Setting.* For a compact group `G` with the defining representation `D` the states are the vectors
of `(⨂_v MM v) ⊗ (⨂_e Space D)`: static matter at the vertices and representative functions on the
links. Such a vector `ψ` has at a configuration `u : E → G` the value `value u ψ` in the matter
space. The gauge-invariant vectors are `(system Λ matter).physical`, and `casimir T` is the electric
energy `E²` of a link (`Models/YangMills/Defs.lean`).

For an operator `K` on the functions of one link, in the applications `E²`,
`linkEigenspace Λ matter K ξ` is the space of the vectors with `K_e ψ = ξ_e ψ` for every link `e`.
Gauge invariance is not imposed. On this space the electric Hamiltonian `∑_e w_e K_e` is the number
`∑_e w_e ξ_e` for arbitrary link-dependent couplings `w`, in particular for the common coupling of
arXiv:1503.02312v2, lines 1127–1157. If `ξ_e = c` on a set `s` of links and `0` elsewhere, the
energy is `c ∑_{e ∈ s} w_e`. If `K 1 = 0`, such vectors are obtained from the sums of products of
eigenfunctions of `K` with the eigenvalue `c` on the links of `s` (`eigenProducts`).

## Main definitions

* `LGT.YangMills.linkEigenspace`: the joint eigenspace.

## Main results

* `LGT.YangMills.electric_of_mem_linkEigenspace`, `LGT.YangMills.electric_of_mem_linkEigenspace_on`:
  the electric energy.
* `LGT.YangMills.exists_mem_linkEigenspace`: a vector with given values and link energies.
-/

open Matrix ManyBody LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {E : Type*} {K : Module.End ℂ (Space D)} {c : ℂ}
  {m : Type*} [Fintype m] [DecidableEq m] {B : G →* Matrix m m ℂ}
variable {V : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
  {s : Finset E}

/-- The vectors `ψ` with `K_e ψ = ξ e • ψ` for every link `e`, where `K_e` is the operator `K`
acting on the link `e`. -/
def linkEigenspace (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (K : Module.End ℂ (Space D)) (ξ : E → ℂ) :
    Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) where
  carrier := {ψ | ∀ e, (system Λ matter).linkEmb e K ψ = ξ e • ψ}
  zero_mem' := fun e ↦ by rw [map_zero, smul_zero]
  add_mem' := fun {_ _} h h' e ↦ by rw [map_add, h e, h' e, smul_add]
  smul_mem' := fun a _ h e ↦ by rw [map_smul, h e, smul_comm]

theorem mem_linkEigenspace_iff {ξ : E → ℂ} : ψ ∈ linkEigenspace Λ matter K ξ ↔
    ∀ e, (system Λ matter).linkEmb e K ψ = ξ e • ψ := Iff.rfl

variable [Fintype E]

/-- On the joint eigenspace with the eigenvalues `ξ` the operator `∑_e w_e K_e` has the eigenvalue
`∑_e w_e ξ_e`. -/
theorem electric_of_mem_linkEigenspace {ξ : E → ℂ}
    (hψ : ψ ∈ linkEigenspace Λ matter K ξ) (w : E → ℂ) :
    (system Λ matter).electric (fun e ↦ w e • K) ψ = (∑ e, w e * ξ e) • ψ := by
  rw [GaugeSystem.electric, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [map_smul, LinearMap.smul_apply, mem_linkEigenspace_iff.mp hψ e, smul_smul]

/-- If `K_e ψ = c ψ` for the links of `s` and `K_e ψ = 0` for all others, then
`∑_e w_e K_e ψ = (∑_{e ∈ s} w_e) c ψ`. -/
theorem electric_of_mem_linkEigenspace_on
    (hψ : ψ ∈ linkEigenspace Λ matter K (fun e ↦ if e ∈ s then c else 0)) (w : E → ℂ) :
    (system Λ matter).electric (fun e ↦ w e • K) ψ = ((∑ e ∈ s, w e) * c) • ψ := by
  rw [electric_of_mem_linkEigenspace hψ, Finset.sum_mul]
  simp only [mul_ite_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Let `K 1 = 0` and let `F` be a linear combination of products of eigenfunctions of `K` with the
eigenvalue `c` on the links of `s`. For every product vector `m₀` of the matter there is a vector of
the joint eigenspace, with the eigenvalue `c` on `s` and `0` elsewhere, whose value at every
configuration `u` is `F u • m₀`. -/
theorem exists_mem_linkEigenspace (Λ : Lattice V E)
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (m₀ : ∀ v, MM v)
    (hK : K 1 = 0) {F : (E → G) → ℂ} (hF : F ∈ eigenProducts K c s) :
    ∃ ψ ∈ linkEigenspace Λ matter K (fun e ↦ if e ∈ s then c else 0), ∀ u : E → G,
      value u ψ = F u • PiTensorProduct.tprod ℂ m₀ := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f, hf, rfl⟩ := hF
    let l : E → Space D := fun e ↦ if e ∈ s then f e else 1
    refine ⟨PiTensorProduct.tprod ℂ m₀ ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ l,
      mem_linkEigenspace_iff.mpr fun e ↦ ?_, fun u ↦ ?_⟩
    · refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _ ?_
      by_cases he : e ∈ s
      · simpa only [l, ite_eq_left he] using hf e he
      simp only [l, ite_eq_right he, hK, zero_smul]
    rw [value_tmul_tprod, ← Finset.prod_subset (Finset.subset_univ s)
      (f := fun e ↦ (l e).val (u e)) (fun e _ he ↦ by simp [l, he])]
    exact congrArg (· • PiTensorProduct.tprod ℂ m₀)
      (Finset.prod_congr rfl fun e he ↦ by simp [l, he])
  | zero => exact ⟨0, Submodule.zero_mem _, fun u ↦ by simp⟩
  | add F F' _ _ h h' =>
    obtain ⟨ψ, hp, hv⟩ := h
    obtain ⟨φ, hp', hv'⟩ := h'
    exact ⟨ψ + φ, Submodule.add_mem _ hp hp', fun u ↦ by
      rw [map_add, hv, hv', Pi.add_apply, add_smul]⟩
  | smul a F _ h =>
    obtain ⟨ψ, hp, hv⟩ := h
    exact ⟨a • ψ, Submodule.smul_mem _ _ hp, fun u ↦ by
      rw [map_smul, hv, Pi.smul_apply, smul_eq_mul, smul_smul]⟩

end LGT.YangMills
