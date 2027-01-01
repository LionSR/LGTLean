/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FreeLinks
import LGTLean.Reduction.PathPolymers

/-!
# Multiplication on links in the constant state

Suppose `A` multiplies wave functions by a function `F` of the links in `S`.
On states constant on those links, `A` multiplies inner products by the
squared Haar norm of `F`. We express this factor as the squared norm of
`A` applied to the constant state. The claim uses the product Borel structure
and needs no countability assumption on the compact group.

For the question in arXiv:1701.06941, §4.2, lines 1757–1768, one will take
`F` to be a polynomial in the holonomies of two short loops.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}

omit [DecidableEq V] [DecidableEq E] in
theorem measurable_wave [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (hD : Continuous D) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Measurable (wave ψ) := by
  rw [show wave ψ = _ from funext (wave_eq ψ)]
  exact measurable_component hD (scalar V) ψ

variable {S : Finset E} {F : (E → G) → ℂ}
  {A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}

omit [DecidableEq V] [DecidableEq E] in
/-- Multiplication by a nonzero function does not annihilate the constant state. -/
theorem apply_pureVacuum_ne_zero_of_mul
    (hA : ∀ ψ u, wave (A ψ) u = F u * wave ψ u) {u : E → G} (hu : F u ≠ 0) :
    A (pureVacuum D V E) ≠ 0 := by
  intro h
  have he := hA (pureVacuum D V E) u
  rw [h, wave_pureVacuum, mul_one, wave, map_zero] at he
  exact hu he.symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] (hD : Continuous D)
  {φ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

include hD in
/-- Compression of a local multiplier to the constant states of its support. -/
theorem latticeInner_of_mul_constantOnLinks
    (hA : ∀ χ u, wave (A χ) u = F u * wave χ u)
    (hF : ∀ u v, (∀ e ∈ S, u e = v e) → F u = F v)
    (hφ : φ ∈ constantOnLinks D Λ S) (hψ : ψ ∈ constantOnLinks D Λ S) :
    latticeInner (noMatterBasis V) μ (A φ) (A ψ) =
      ((latticeInner (noMatterBasis V) μ (A (pureVacuum D V E)) (A (pureVacuum D V E))).re : ℂ) *
      latticeInner (noMatterBasis V) μ φ ψ := by
  have h1 : wave (A (pureVacuum D V E)) = F := by
    funext u
    rw [hA, wave_pureVacuum, mul_one]
  have hm : Measurable F := h1 ▸ measurable_wave hD _
  let f := fun u ↦ ((‖F u‖ ^ 2 : ℝ) : ℂ)
  let g := fun u ↦ star (wave φ u) * wave ψ u
  have hfg : ∀ u, star (wave (A φ) u) * wave (A ψ) u = f u * g u := by
    intro u
    rw [hA, hA, star_mul']
    dsimp [f, g]
    rw [mul_mul_mul_comm]
    push_cast
    rw [Complex.conj_mul']
  have hf : Measurable f := Complex.measurable_ofReal.comp (hm.norm.pow_const _)
  have hg : Measurable g :=
    (continuous_star.measurable.comp (measurable_wave hD φ)).mul (measurable_wave hD ψ)
  have h := integral_mul_of_disjoint (μ := μ) (show Disjoint S Sᶜ from
    Finset.disjoint_left.mpr fun _ he ht ↦ Finset.mem_compl.mp ht he)
    hf hg (fun u v huv ↦ by simp only [f, hF u v huv]) (by
      intro u v huv
      have hh : ∀ e ∉ S, u e = v e := fun e he ↦ huv e (Finset.mem_compl.mpr he)
      dsimp only [g]
      rw [wave_eq_of_mem_constantOnLinks hφ hh, wave_eq_of_mem_constantOnLinks hψ hh])
  rw [latticeInner_eq_wave, re_latticeInner_self, latticeInner_eq_wave, h1]
  simp only [hfg]
  rw [h]
  dsimp only [f, g]
  rw [integral_complex_ofReal]

end LGT.YangMills
