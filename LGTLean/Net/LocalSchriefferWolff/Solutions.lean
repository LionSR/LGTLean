/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GapAverage
import LGTLean.Net.LocalSchriefferWolff.Theorem

/-!
# Local solutions of the commutator equation

The local Schrieffer–Wolff transformation of `LGTLean.Net.LocalSchriefferWolff.Theorem` needs an
element `N` whose commutator equation `[𝒮(X), N] = 𝒟(X) - X` is solved by local maps. Here such
maps are constructed for a self-adjoint `N` in a C*-algebra with a net of closed local algebras
under one hypothesis on the locality of `N` (`IsLocallyGenerated`): every region `Z` contains an
element `M` that generates the same evolution of the operators in `Z` as `N`. This holds for a
sum of commuting or non-commuting terms on single sites, and `N` itself need not be local
otherwise; the terms need no bound.

* If `exp (2 π i N) = 1`, that is, if the spectrum of `N` is integer, the constant is `π / 2`.
* If different points of the spectrum of `N` are at a distance at least `Δ`, the constant is
  `π / (2 Δ)` (`CommutatorSolution.ofGap`; `CommutatorSolution.gap` is the same solution with the
  larger constant `2 √3 / Δ`). This allows spectra that do not lie in a multiple of `ℤ`.

Source: arXiv:1509.05386, lines 1247–1271 (integer spectrum, `N` a sum of commuting terms on
single sites of a spin system or of a system of fermions).

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.IsLocallyGenerated` — the hypothesis on `N`.
* `ManyBody.CommutatorSolution.periodic`, `ManyBody.CommutatorSolution.ofGap` — the two solutions.
* `ManyBody.CommutatorSolution.mono` — the same solution with a larger constant.

## Main results

* `ManyBody.isLocallyGenerated_sum` — sums of terms on single sites.
* `ManyBody.CommutatorSolution.isStar_periodic`, `ManyBody.CommutatorSolution.isStar_ofGap`.
-/

namespace ManyBody

open LGT NormedSpace

/-- **`N` acts on every region through an element of the region**: for every `Z` there is
`M ∈ 𝔄(Z)` such that `N - M` commutes with `𝔄(Z)`. -/
def IsLocallyGenerated {V A : Type*} [Ring A] [Algebra ℂ A] (𝔄 : LocalNet ℂ V A) (N : A) : Prop :=
  ∀ Z, ∃ M ∈ 𝔄.region Z, ∀ X ∈ 𝔄.region Z, Commute X (N - M)

/-- A sum of terms on single sites is locally generated. -/
theorem isLocallyGenerated_sum {V A : Type*} [Fintype V] [Ring A] [Algebra ℂ A]
    {𝔄 : LocalNet ℂ V A} {N : V → A} (hN : ∀ x, N x ∈ 𝔄.region {x}) :
    IsLocallyGenerated 𝔄 (∑ x, N x) := fun Z ↦ by
  classical
  refine ⟨∑ x ∈ Z, N x, sum_mem fun x hx ↦
    𝔄.mem_region_of_subset (Finset.singleton_subset_iff.mpr hx) (hN x), fun X hX ↦ ?_⟩
  rw [← Finset.sum_add_sum_compl Z, add_sub_cancel_left]
  refine Commute.sum_right _ _ _ fun x hx ↦ 𝔄.commute_of_disjoint ?_ hX (hN x)
  exact Finset.disjoint_singleton_right.mpr (Finset.mem_compl.mp hx)

namespace CommutatorSolution

variable {V A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A}

/-- **The solution for a generator with integer spectrum**, with the constant `π / 2`: averages of
the evolution over a period. -/
noncomputable def periodic (hN : IsSelfAdjoint N)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄 N)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) : CommutatorSolution 𝔄 N (Real.pi / 2) where
  diag := PeriodicAverage.average N
  prim := PeriodicAverage.primitive N
  nonneg := by positivity
  commute_diag X := PeriodicAverage.commute_average_self X hper
  diag_diag X := PeriodicAverage.average_of_commute
    (PeriodicAverage.commute_average_self X hper).symm
  lie_prim X := PeriodicAverage.lie_primitive X hper
  norm_diag_le X := PeriodicAverage.norm_average_le X hN
  norm_prim_le X := PeriodicAverage.norm_primitive_le X hN
  diag_mem Z X hX := by
    obtain ⟨M, hM, h⟩ := hloc Z
    have := PeriodicAverage.average_mem (hcl Z) hM hX (h M hM) (h X hX)
    rwa [add_sub_cancel] at this
  prim_mem Z X hX := by
    obtain ⟨M, hM, h⟩ := hloc Z
    have := PeriodicAverage.primitive_mem (hcl Z) hM hX (h M hM) (h X hX)
    rwa [add_sub_cancel] at this

theorem isStar_periodic (hN : IsSelfAdjoint N)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄 N)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) : (periodic hN hper hloc hcl).IsStar :=
  ⟨fun X ↦ PeriodicAverage.star_average X hN, fun X ↦ PeriodicAverage.star_primitive X hN⟩

/-- The same solution with a larger constant. -/
def mono {c c' : ℝ} (C : CommutatorSolution 𝔄 N c) (h : c ≤ c') : CommutatorSolution 𝔄 N c' :=
  { C with
    nonneg := C.nonneg.trans h
    norm_prim_le := fun X ↦ (C.norm_prim_le X).trans (by gcongr) }

theorem IsStar.mono {c c' : ℝ} {C : CommutatorSolution 𝔄 N c} (hC : C.IsStar) (h : c ≤ c') :
    (C.mono h).IsStar :=
  ⟨hC.star_diag, hC.star_prim⟩

/-- **The solution for a generator with the spectral gap `Δ`**, with the constant `π / (2 Δ)`. -/
noncomputable def ofGap {Δ : ℝ} (hN : IsSelfAdjoint N) (hΔ : 0 < Δ)
    (hgap : GapAverage.HasGap N Δ) (hloc : IsLocallyGenerated 𝔄 N)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) :
    CommutatorSolution 𝔄 N (Real.pi / (2 * Δ)) where
  diag := GapAverage.average hN hΔ
  prim := GapAverage.primitive hN hΔ
  nonneg := by positivity
  commute_diag X := GapAverage.commute_average_self hN hΔ X hgap
  diag_diag X := GapAverage.average_of_commute hN hΔ
    (GapAverage.commute_average_self hN hΔ X hgap).symm
  lie_prim X := GapAverage.lie_primitive hN hΔ X
  norm_diag_le X := GapAverage.norm_average_le hN hΔ X hgap
  norm_prim_le X := GapAverage.norm_primitive_le hN hΔ X
  diag_mem Z X hX := by
    obtain ⟨M, hM, h⟩ := hloc Z
    exact GapAverage.average_mem hN hΔ (hcl Z) hM hX (h M hM) (h X hX)
  prim_mem Z X hX := by
    obtain ⟨M, hM, h⟩ := hloc Z
    exact GapAverage.primitive_mem hN hΔ (hcl Z) hM hX (h M hM) (h X hX)

theorem isStar_ofGap {Δ : ℝ} (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (hgap : GapAverage.HasGap N Δ)
    (hloc : IsLocallyGenerated 𝔄 N) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) :
    (ofGap hN hΔ hgap hloc hcl).IsStar :=
  ⟨GapAverage.star_average hN hΔ, GapAverage.star_primitive hN hΔ⟩

private theorem pi_div_le {Δ : ℝ} (hΔ : 0 < Δ) : Real.pi / (2 * Δ) ≤ 2 * √3 / Δ := by
  have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  rw [div_le_div_iff₀ (by positivity) hΔ]
  nlinarith [Real.pi_le_four, mul_le_mul_of_nonneg_left h1 hΔ.le,
    mul_le_mul_of_nonneg_left Real.pi_le_four hΔ.le]

/-- The solution `ofGap` with the constant `2 √3 / Δ`. -/
noncomputable def gap {Δ : ℝ} (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (hgap : GapAverage.HasGap N Δ)
    (hloc : IsLocallyGenerated 𝔄 N) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) :
    CommutatorSolution 𝔄 N (2 * √3 / Δ) :=
  (ofGap hN hΔ hgap hloc hcl).mono (pi_div_le hΔ)

theorem isStar_gap {Δ : ℝ} (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (hgap : GapAverage.HasGap N Δ)
    (hloc : IsLocallyGenerated 𝔄 N) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) :
    (gap hN hΔ hgap hloc hcl).IsStar :=
  (isStar_ofGap hN hΔ hgap hloc hcl).mono (pi_div_le hΔ)

end CommutatorSolution

end ManyBody
