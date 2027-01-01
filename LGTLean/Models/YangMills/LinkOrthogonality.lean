/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.LinkEigenspace
import LGTLean.Models.YangMills.RepresentationLabels
import LGTLean.Net.BoundedPerturbation

/-!
# Orthogonality from the electric energy on one link

Two strings can have the same energy and differ at a single test
link. The Casimir on this link distinguishes them. We use the
normalized Haar convention of arXiv:1409.3085v2, lines 76–112.
-/

open MeasureTheory LGT.CompactGroup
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

variable [Fintype V] [Fintype E] {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra D}
  {φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

/-- States with different lists of link energies are orthogonal,
even when the two sums agree. -/
theorem latticeInner_eq_zero_of_linkEigenspace
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
    (hT : IsColourBasis T) {ξ η : E → ℝ}
    (hψ : ψ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ ξ e))
    (hφ : φ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ η e))
    (hne : ξ ≠ η) : latticeInner bM μ ψ φ = 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  let w := fun i ↦ if i = e then (1 : ℝ) else 0
  let R := dualFamily G
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ hD hU hinj R hT
  have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU (haarInner_eq_repBasis μ hD R hU hinj)
  have h := isAdjoint_of_eigenbasis _
    (electric_link_productBasis bM Λ matter
      (ev := fun k : Σ J : Dual G, Fin J.out.1 × Fin J.out.1 ↦ C k.1) hC w) ψ φ
  have hw (a : E → ℝ) : (∑ i, (w i : ℂ) * (a i : ℂ)) = (a e : ℂ) := by
    rw [Finset.sum_eq_single e]
    · simp [w]
    · intro i _ hi
      simp [w, hi]
    simp
  rw [electric_of_mem_linkEigenspace hψ, electric_of_mem_linkEigenspace hφ, hw ξ, hw η,
    map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] at h
  rw [hI]
  by_contra hn
  exact he (Complex.ofReal_injective (mul_right_cancel₀ hn h))

/-- Different sets of occupied links distinguish strings with
common nonzero Casimir. -/
theorem latticeInner_eq_zero_of_links_ne
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
    (hT : IsColourBasis T) {s t : Finset E} {r : ℝ} (hr : r ≠ 0)
    (hψ : ψ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ if e ∈ s then r else 0))
    (hφ : φ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ if e ∈ t then r else 0))
    (hne : s ≠ t) : latticeInner bM μ ψ φ = 0 := by
  apply latticeInner_eq_zero_of_linkEigenspace bM μ hD hU hinj hT
    (ξ := fun e ↦ if e ∈ s then r else 0) (η := fun e ↦ if e ∈ t then r else 0)
  · simpa only [apply_ite Complex.ofReal, Complex.ofReal_zero] using hψ
  · simpa only [apply_ite Complex.ofReal, Complex.ofReal_zero] using hφ
  intro h
  apply hne
  ext e
  have he := congrFun h e
  by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp [hs, ht, hr, Ne.symm hr] at he ⊢

end LGT.YangMills
