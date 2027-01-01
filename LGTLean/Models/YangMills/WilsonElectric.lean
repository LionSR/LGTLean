/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonDegree
import LGTLean.Models.YangMills.ExcitedLinks
import LGTLean.Models.YangMills.FreeLinks
import LGTLean.Net.BasisAdjoint

/-!
# Electric energy of a Wilson polynomial on links in the constant state

For each link `e` the Casimir after insertion has spectral support below
`C (d e)²` if the degree there is at most `d e` and the incoming link is constant.
Here `C` is the Casimir of the defining representation. The other links may
be correlated and have arbitrarily large energy.

This estimate is for the finite-lattice variational problem suggested by
arXiv:1701.06941, §4.2, lines 1757–1768. No truncation is made.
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

section Diagonal

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}

omit [Fintype V] [Fintype E] [DecidableEq ι] in
private theorem ev_eq_zero_of_constantOnLinks [Finite V] [Finite E]
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hφ : φ ∈ constantOnLinks D Λ S) {e : E} (he : e ∈ S)
    {q : (V → Unit) × (E → κ)} (hq : (productBasis (noMatterBasis V) (fun _ ↦ b)).repr φ q ≠ 0) :
    ev (q.2 e) = 0 := by
  have h := repr_of_diagonal (b := productBasis (noMatterBasis V) (fun _ : E ↦ b))
    (A := (system Λ (noMatter V D)).linkEmb e (casimir T)) (a := fun p ↦ (ev (p.2 e) : ℂ))
    (linkEmb_casimir_productBasis Λ (noMatter V D) (noMatterBasis V) hev e) φ q
  rw [linkEmb_casimir_eq_zero_of_mem_constantOnLinks T hφ he, map_zero,
    Finsupp.zero_apply] at h
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hq)

omit [Fintype V] [Fintype E] [DecidableEq ι] in
private theorem support_of_wilsonDegree [Finite V] [Finite E] {C : ℝ} (hC0 : 0 < C)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hf : (system Λ (noMatter V D)).IsFluxHeight (productBasis (noMatterBasis V) (fun _ ↦ b))
      fun e q ↦ casimirHeight C (ev (q.2 e)))
    (hA : (system Λ (noMatter V D)).WilsonDegree d A)
    (hφ : φ ∈ constantOnLinks D Λ S) {e : E} (he : e ∈ S) :
    A φ ∈ cutoffSpan (productBasis (noMatterBasis V) (fun _ ↦ b))
      (fun q ↦ ev (q.2 e) ≤ C * d e ^ 2) := by
  refine map_mem_cutoffSpan (p := fun q ↦ ev (q.2 e) = 0) ?_
    (mem_cutoffSpan.2 fun _ hq ↦ ev_eq_zero_of_constantOnLinks hev hφ he hq)
  intro k hk j hj
  have h : casimirHeight C (ev (k.2 e)) ≤ 0 := (casimirHeight_le_iff hC0).2 (by simp [hk])
  exact (casimirHeight_le_iff hC0).1 ((hA.raisesBy hf e k j hj).trans (by simpa using h))

end Diagonal

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- The sum of the electric energies on the free links after a Wilson insertion. -/
theorem re_latticeInner_electric_of_wilsonDegree_le (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1)
    (hA : (system Λ (noMatter V D)).WilsonDegree d A) (hφ : φ ∈ constantOnLinks D Λ S)
    (ha : ∀ e, 0 ≤ a e) :
    (latticeInner (noMatterBasis V) μ (A φ) ((system Λ (noMatter V D)).electric
      (fun e ↦ (((if e ∈ S then a e else 0) : ℝ) : ℂ) • casimir T) (A φ))).re ≤
      (∑ e ∈ S, a e * (C * d e ^ 2)) * (latticeInner (noMatterBasis V) μ (A φ) (A φ)).re := by
  classical
  obtain ⟨κ, b, ev, hb, hev, -⟩ :=
    exists_basis_isDiagonalAddTerms (Λ := Λ) (noMatterBasis V) μ hD hU (noMatter V D)
      (fun _ : Empty ↦ 0) Empty.elim hT
  have hf : (system Λ (noMatter V D)).IsFluxHeight (productBasis (noMatterBasis V)
      (fun _ : E ↦ b)) fun e q ↦ casimirHeight C (ev (q.2 e)) :=
    GaugeSystem.isFluxHeight_tensor Λ (fun _ : E ↦ gaugeLink D) (noMatter V D)
      (noMatterBasis V) (fun _ ↦ b) (f := fun _ k ↦ casimirHeight C (ev k))
      (fun _ i j ↦ raisesBy_mul hD hU hT hC0 hev (coeff_mem_casimirCutoff hC i j))
      fun _ i j ↦ raisesBy_mul hD hU hT hC0 hev (coeffInv_mem_casimirCutoff hC i j)
  rw [latticeInner_eq_basisInner _ _ hD hU hb, latticeInner_eq_basisInner _ _ hD hU hb]
  let a' : E → ℝ := fun e ↦ if e ∈ S then a e else 0
  refine re_basisInner_le_of_diagonal (b := productBasis (noMatterBasis V) (fun _ : E ↦ b))
    (A := (system Λ (noMatter V D)).electric (fun e ↦ (a' e : ℂ) • casimir T))
    (a := fun q ↦ ∑ e, a' e * ev (q.2 e))
    (electric_link_productBasis (noMatterBasis V) Λ (noMatter V D) hev a') fun q hq ↦ ?_
  rw [← Finset.sum_subset (f := fun e ↦ a' e * ev (q.2 e)) (Finset.subset_univ S)
    (fun e _ he ↦ by simp [a', he])]
  refine Finset.sum_le_sum fun e he ↦ ?_
  rw [show a' e = a e by simp [a', he]]
  exact mul_le_mul_of_nonneg_left
    (mem_cutoffSpan.1 (support_of_wilsonDegree hC0 hev hf hA hφ he) q hq) (ha e)

end LGT.YangMills
