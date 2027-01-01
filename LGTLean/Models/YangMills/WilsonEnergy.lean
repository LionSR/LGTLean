/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MagneticComparison
import LGTLean.Models.YangMills.WilsonCommutator
import LGTLean.Models.YangMills.WilsonElectric

/-!
# Energy of local polynomial insertions

Let `A` be a Wilson polynomial supported on `S`, of degree at most `d e`
in link `e`. On an input constant on those links, its cost in energy
for a Hamiltonian with no plaquettes touching `S` is at most
`∑ e ∈ S, a e * (C * d e ^ 2)`, where `C` is the Casimir of the matrix
representation. The bound is homogeneous and also applies to a component
that vanishes. An output component survives whenever both the input and
the multiplier on the configuration space are nonzero. A polynomial nonzero
on the group may vanish on all holonomies of a given path.

This is the energy estimate for the screening question of arXiv:1701.06941,
§4.2, lines 1757–1768. All links are untruncated.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {d : E → ℕ} {S : Finset E}
  {A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  {φ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq E] in
include hD in
theorem latticeInner_noMatter_add (x y z : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (noMatterBasis V) μ x (y + z) =
      latticeInner (noMatterBasis V) μ x y + latticeInner (noMatterBasis V) μ x z := by
  simp only [← inner_stateL2 (noMatterBasis V) μ hD, map_add, inner_add_right]

omit [DecidableEq E] in
include hD hU in
theorem re_latticeInner_noMatter_nonneg (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    0 ≤ (latticeInner (noMatterBasis V) μ x x).re := by
  by_cases hx : x = 0
  · rw [(latticeInner_self_eq_zero _ _ hD hU).mpr hx, Complex.zero_re]
  exact (re_latticeInner_self_pos μ hD hU _ hx).le

omit [Fintype V] [Fintype E] in
include μ hD hU in
/-- A nonzero Wilson polynomial on the support of the free links cannot annihilate
a nonzero state constant on those links. -/
theorem wilsonDegree_apply_ne_zero [Finite V] [Finite E]
    (hA : (system Λ (noMatter V D)).WilsonDegree d A)
    (hd : ∀ e ∉ S, d e = 0) (hφ : φ ∈ constantOnLinks D Λ S)
    (hne : φ ≠ 0) (hnA : A (pureVacuum D V E) ≠ 0) :
    A φ ≠ 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  intro h
  have he := latticeInner_of_wilsonDegree μ hD hA hd hφ hφ
  rw [(latticeInner_self_eq_zero _ _ hD hU).mpr h] at he
  have h' := congrArg Complex.re he
  rw [Complex.zero_re, Complex.re_ofReal_mul] at h'
  exact (mul_pos (re_latticeInner_self_pos μ hD hU _ hnA)
    (re_latticeInner_self_pos μ hD hU _ hne)).ne h'

include hD hU in
/-- On a state of energy at most `t`, the degree gives a bound for the energy
of the insertion, regardless of the norm of the resulting state. -/
theorem re_latticeInner_of_wilsonDegree_le (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1)
    (ha : ∀ e, 0 ≤ a e) (hA : (system Λ (noMatter V D)).WilsonDegree d A)
    (hd : ∀ e ∉ S, d e = 0) (hφ : φ ∈ constantOnLinks D Λ S)
    (hp : ∀ p, β p ≠ 0 → Disjoint S (plaq p).2.links) {t : ℝ}
    (ht : (latticeInner (noMatterBasis V) μ φ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq φ)).re ≤
        t * (latticeInner (noMatterBasis V) μ φ φ).re) :
    (latticeInner (noMatterBasis V) μ (A φ)
      (couplingHamiltonian Λ (noMatter V D) T a β plaq (A φ))).re ≤
        (t + ∑ e ∈ S, a e * (C * d e ^ 2)) * (latticeInner (noMatterBasis V) μ (A φ) (A φ)).re := by
  have hH := (isStable_constantOnLinks (T := T) hp).hamiltonian a φ hφ
  rw [couplingHamiltonian_apply_of_wilsonDegree T a β plaq hA hd hφ,
    latticeInner_noMatter_add μ hD, Complex.add_re, add_mul]
  refine add_le_add ?_ (re_latticeInner_electric_of_wilsonDegree_le μ hD hU hT hC0 hC hA hφ ha)
  rw [latticeInner_of_wilsonDegree μ hD hA hd hφ hH,
    latticeInner_of_wilsonDegree μ hD hA hd hφ hφ, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_left_comm t]
  exact mul_le_mul_of_nonneg_left ht (re_latticeInner_noMatter_nonneg μ hD hU _)

end LGT.YangMills
