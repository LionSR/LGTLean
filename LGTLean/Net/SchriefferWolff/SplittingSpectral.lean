/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.GeneralGapInverse
import LGTLean.Net.SchriefferWolff.SplittingBlocks

/-!
# Schrieffer–Wolff transformations that preserve every eigenspace

Let `N` be a self-adjoint element of a C*-algebra. The splittings of this file
(`ManyBody.BlockSplitting`) come from averages over the evolution `e^{itN} X e^{-itN}`.

* If any two points of the spectrum of `N` are at distance at least `Δ`, then `𝒟` is the projection
  onto the elements that commute with `N`, that is, all eigenspaces are preserved at the same time,
  and `‖L‖ ≤ π / (2 Δ)` (`ManyBody.BlockSplitting.ofHasGap`). There is no bound on the number of the
  eigenvalues in the constants.
* If `exp (2 π i N) = 1`, the average is the one over a period, with `‖L‖ ≤ π / 2`
  (`ManyBody.BlockSplitting.ofPeriodic`).
* If the spectrum of `H₀` is a union of finitely many clusters at distance at least `Δ`, then `𝒟` is
  the block-diagonal part for the spectral projections of the clusters, and `‖L‖ ≤ π / Δ`
  (`ManyBody.BlockSplitting.ofClusters`). The clusters are given by a function `c : ℝ → ι`, which
  is constant on each of them.

In each case the generator `S(ε)` is antihermitian for self-adjoint `V`, the transformation is
unitary, and the transformed operator `N + K(ε)` commutes with `N` (or with the projections of the
clusters), and so does every term of the series of `K`: conservation of `N` to every order
(`ManyBody.exists_unitary_commute_of_hasGap`, `ManyBody.exists_unitary_commute_of_periodic`,
`ManyBody.exists_unitary_commute_of_clusters`).

The file states no gauge theory and belongs in QICLean. The two block statement is that of Bravyi,
DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675, `longSWpaper_v5.tex`, lines
853–1015; more than two blocks are not in the source.

## Main definitions

* `ManyBody.BlockSplitting.ofLie` — a splitting from a solution of `[𝒮(X), N] = 𝒟(X) - X`.
* `ManyBody.BlockSplitting.ofHasGap`, `ManyBody.BlockSplitting.ofPeriodic`,
  `ManyBody.BlockSplitting.ofClusters`.

## Main results

* `ManyBody.BlockSplitting.isReduced_ofLie` — a criterion for a reduced splitting.
* `ManyBody.exists_unitary_commute_of_hasGap`, `ManyBody.exists_unitary_commute_of_periodic`,
  `ManyBody.exists_unitary_commute_of_clusters` — the transformation.
-/

open Finset MeasureTheory
open scoped Real

namespace ManyBody

/-! ### Splittings from a solution of the commutator equation -/

namespace BlockSplitting

section OfLie

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {N : A} {𝒟 𝒮 : A →ₗ[ℂ] A} {d ℓ : ℝ}

/-- **A splitting from a solution of `[𝒮(X), N] = 𝒟(X) - X`** with bounded `𝒟` and `𝒮`. -/
noncomputable def ofLie (hd : ∀ X, ‖𝒟 X‖ ≤ d * ‖X‖) (hℓ : ∀ X, ‖𝒮 X‖ ≤ ℓ * ‖X‖)
    (h : ∀ X, ⁅𝒮 X, N⁆ = 𝒟 X - X) : BlockSplitting (innerDerivation N) where
  diag := 𝒟.mkContinuous d hd
  prim := 𝒮.mkContinuous ℓ hℓ
  mem_graph X := mem_graph_innerDerivation.mpr <| by
    rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def]
    exact (congrArg _ (h X)).trans (neg_sub _ _)

variable (hd : ∀ X, ‖𝒟 X‖ ≤ d * ‖X‖) (hℓ : ∀ X, ‖𝒮 X‖ ≤ ℓ * ‖X‖)
  (h : ∀ X, ⁅𝒮 X, N⁆ = 𝒟 X - X)

@[simp] theorem ofLie_diag (X : A) : (ofLie hd hℓ h).diag X = 𝒟 X := rfl

@[simp] theorem ofLie_prim (X : A) : (ofLie hd hℓ h).prim X = 𝒮 X := rfl

/-- The splitting is reduced if `𝒮` commutes with `[N, ·]` and vanishes on the range of `𝒟`. -/
theorem isReduced_ofLie (hN : ∀ X, 𝒮 ⁅N, X⁆ = ⁅N, 𝒮 X⁆) (h0 : ∀ X, 𝒮 (𝒟 X) = 0) :
    (ofLie hd hℓ h).IsReduced := by
  have h1 : ∀ X, 𝒮 ⁅N, X⁆ = X - 𝒟 X := fun X ↦ by
    rw [hN, Ring.lie_def, ← neg_sub, ← Ring.lie_def, h, neg_sub]
  refine ⟨fun X ↦ ?_, fun {X Y} hXY ↦ ?_⟩
  · have h2 := h1 (𝒮 X)
    have h3 : ⁅N, 𝒮 X⁆ = X - 𝒟 X := (hN X).symm.trans (h1 X)
    rw [h3, map_sub, h0, sub_zero, eq_comm, sub_eq_self] at h2
    exact h2
  · rw [← mem_graph_innerDerivation.mp hXY]
    exact h1 X

end OfLie

end BlockSplitting

/-! ### The transformation with a conserved quantity -/

section Conserved

variable {A : Type*} [CStarAlgebra A] {H₀ V : A} {q ℓ : ℝ}

/-- **The transformation for a self-adjoint perturbation**, for a reduced splitting of `[H₀, ·]`
compatible with the star and with a contraction `𝒟`: for `5 (1 + q) ℓ ‖V‖ ≤ 1` there are an
antihermitian `S` with `𝒟(S) = 0` and a self-adjoint `K` in the range of `𝒟` with
`e^S (H₀ + V) e^{-S} = H₀ + K`. The element `K` is the sum of the `K_n` of
`ManyBody.BlockSplitting.effectiveCoeff`, of order `n` in `V`, with the remainder
`2 ‖V‖ (5 (1 + q) ℓ ‖V‖)^M` after the order `M`. -/
theorem BlockSplitting.exists_unitary {P : BlockSplitting (innerDerivation H₀)}
    (hr : P.IsReduced) (hP : P.HasBounds q ℓ) (hd : ∀ X, ‖P.diag X‖ ≤ ‖X‖)
    (hds : ∀ X, P.diag (star X) = star (P.diag X)) (hps : ∀ X, P.prim (star X) = -star (P.prim X))
    (hV : IsSelfAdjoint V) (h : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) :
    ∃ S K : A, star S = -S ∧ P.diag S = 0 ∧ IsSelfAdjoint K ∧ K ∈ Set.range P.diag ∧
      NormedSpace.exp S ∈ unitary A ∧ ‖S‖ ≤ 2 * ℓ * ‖V‖ ∧ ‖K‖ ≤ 2 * ‖V‖ ∧
      NormedSpace.exp S * (H₀ + V) * NormedSpace.exp (-S) = H₀ + K ∧
      ∀ M, ‖K - ∑ n ∈ range (M + 1), P.effectiveCoeff V n‖ ≤
        2 * ‖V‖ * (5 * (1 + q) * ℓ * ‖V‖) ^ M := by
  have h1 : 5 * (1 + q) * ℓ * ‖V‖ * ‖((1 : ℝ) : ℂ)‖ ≤ 1 := by simpa using h
  have hs : ∀ n, star ((Pi.single 1 V : ℕ → A) n) = (Pi.single 1 V : ℕ → A) n := fun n ↦ by
    by_cases hn : n = 1
    · rw [hn, Pi.single_eq_same, hV.star_eq]
    · rw [Pi.single_eq_of_ne hn, star_zero]
  have hd' : ∀ X, ‖P.diag X‖ ≤ 1 * ‖X‖ := fun X ↦ (hd X).trans_eq (one_mul _).symm
  refine ⟨P.generator (Pi.single 1 V) (1 : ℝ), P.effective (Pi.single 1 V) (1 : ℝ),
    P.star_generator hds hps hs 1, hr.diag_prim _, P.isSelfAdjoint_effective hds hps hs 1, ⟨_, rfl⟩,
    P.exp_generator_mem_unitary hds hps hs 1, ?_, ?_, ?_, fun M ↦ ?_⟩
  · simpa using P.norm_generator_smul_le hP h1
  · simpa using P.norm_effective_smul_le hP h1 zero_le_one hd'
  · simpa using BlockSplitting.exp_generator_conj h1 P hP
  · simpa [effectiveCoeff] using P.norm_effective_sub_sum_le hP h1 zero_le_one hd' M

end Conserved

/-! ### All eigenspaces of an operator with a gap between its eigenvalues -/

section Gap

variable {A : Type*} [CStarAlgebra A] {N V : A} {Δ : ℝ}

/-- **The splitting for all eigenspaces** of `N`, whose eigenvalues are at distances at least
`Δ`. -/
noncomputable def BlockSplitting.ofHasGap (hN : IsSelfAdjoint N) (hΔ : 0 < Δ)
    (h : LGT.GapAverage.HasGap N Δ) : BlockSplitting (innerDerivation N) :=
  .ofLie (d := 1) (fun X ↦ (LGT.GapAverage.norm_average_le hN hΔ X h).trans_eq (one_mul _).symm)
    (LGT.GapAverage.norm_primitive_le hN hΔ) (LGT.GapAverage.lie_primitive hN hΔ)

variable (hN : IsSelfAdjoint N) (hΔ : 0 < Δ) (h : LGT.GapAverage.HasGap N Δ)

theorem BlockSplitting.isReduced_ofHasGap : (ofHasGap hN hΔ h).IsReduced :=
  isReduced_ofLie _ _ _ (LGT.GapAverage.primitive_lie hN hΔ) fun X ↦
    LGT.GapAverage.primitive_of_commute hN hΔ (LGT.GapAverage.commute_average_self hN hΔ X h).symm

theorem BlockSplitting.hasBounds_ofHasGap :
    (ofHasGap hN hΔ h).HasBounds 2 (π / (2 * Δ)) :=
  hasBounds_two (by positivity) (fun X ↦ LGT.GapAverage.norm_average_le hN hΔ X h)
    (LGT.GapAverage.norm_primitive_le hN hΔ)

/-- The range of `𝒟` consists of the elements that commute with `N`. -/
theorem BlockSplitting.mem_range_ofHasGap {X : A} :
    X ∈ Set.range (ofHasGap hN hΔ h).diag ↔ Commute N X :=
  ⟨by rintro ⟨Y, rfl⟩; exact LGT.GapAverage.commute_average_self hN hΔ Y h,
    fun hX ↦ ⟨X, LGT.GapAverage.average_of_commute hN hΔ hX.symm⟩⟩

/-- **Conservation of `N` to every order**: every term of the series of `K` commutes with `N`. -/
theorem BlockSplitting.commute_effectiveCoeff_ofHasGap (n : ℕ) :
    Commute N ((ofHasGap hN hΔ h).effectiveCoeff V n) :=
  (mem_range_ofHasGap hN hΔ h).mp ⟨_, rfl⟩

include hN hΔ h

/-- **All eigenspaces are preserved at the same time**: if the points of the spectrum of the
self-adjoint `N` are at distances at least `Δ` and `15 π ‖V‖ ≤ 2 Δ`, there is a unitary `e^S` with
`e^S (N + V) e^{-S} = N + K`, where `K` commutes with `N`. The constants do not depend on the number
of the eigenvalues, and the terms `K_n` of the series commute with `N` as well. -/
theorem exists_unitary_commute_of_hasGap (hV : IsSelfAdjoint V) (hε : 15 * π * ‖V‖ ≤ 2 * Δ) :
    ∃ S K : A, star S = -S ∧ IsSelfAdjoint K ∧ Commute N K ∧ NormedSpace.exp S ∈ unitary A ∧
      ‖S‖ ≤ π / Δ * ‖V‖ ∧ ‖K‖ ≤ 2 * ‖V‖ ∧
      NormedSpace.exp S * (N + V) * NormedSpace.exp (-S) = N + K ∧
      ∀ M, ‖K - ∑ n ∈ range (M + 1), (BlockSplitting.ofHasGap hN hΔ h).effectiveCoeff V n‖ ≤
        2 * ‖V‖ * (15 * π / (2 * Δ) * ‖V‖) ^ M := by
  have hθ : 5 * (1 + 2) * (π / (2 * Δ)) * ‖V‖ = 15 * π / (2 * Δ) * ‖V‖ := by ring
  obtain ⟨S, K, h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := BlockSplitting.exists_unitary
    (BlockSplitting.isReduced_ofHasGap hN hΔ h) (BlockSplitting.hasBounds_ofHasGap hN hΔ h)
    (fun X ↦ LGT.GapAverage.norm_average_le hN hΔ X h)
    (fun X ↦ (LGT.GapAverage.star_average hN hΔ X).symm)
    (fun X ↦ by
      change LGT.GapAverage.primitive hN hΔ (star X) = -star (LGT.GapAverage.primitive hN hΔ X)
      rw [LGT.GapAverage.star_primitive, neg_neg]) hV (by
      rw [hθ, div_mul_eq_mul_div]
      exact (div_le_one (by positivity)).mpr hε)
  rw [hθ] at h9
  refine ⟨S, K, h1, h3, (BlockSplitting.mem_range_ofHasGap hN hΔ h).mp h4, h5, h6.trans_eq ?_, h7,
    h8, h9⟩
  field_simp

end Gap

/-! ### Generators of a periodic evolution -/

section Periodic

variable {A : Type*} [CStarAlgebra A] {N V : A}

variable (hN : IsSelfAdjoint N) (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1)

/-- **The splitting for a generator of a periodic evolution**, from the average over a period. -/
noncomputable def BlockSplitting.ofPeriodic : BlockSplitting (innerDerivation N) :=
  .ofLie (d := 1) (fun X ↦ (LGT.PeriodicAverage.norm_average_le X hN).trans_eq (one_mul _).symm)
    (fun X ↦ LGT.PeriodicAverage.norm_primitive_le X hN)
    fun X ↦ LGT.PeriodicAverage.lie_primitive X hper

theorem BlockSplitting.isReduced_ofPeriodic : (ofPeriodic hN hper).IsReduced :=
  isReduced_ofLie _ _ _ (fun X ↦ by
    rw [Ring.lie_def, Ring.lie_def, map_sub,
      LGT.PeriodicAverage.primitive_mul_left X (Commute.refl N),
      LGT.PeriodicAverage.primitive_mul_right X (Commute.refl N)]) fun X ↦
    LGT.PeriodicAverage.primitive_of_commute (LGT.PeriodicAverage.commute_average_self X hper).symm

theorem BlockSplitting.hasBounds_ofPeriodic : (ofPeriodic hN hper).HasBounds 2 (π / 2) :=
  hasBounds_two (by positivity) (fun X ↦ LGT.PeriodicAverage.norm_average_le X hN)
    fun X ↦ LGT.PeriodicAverage.norm_primitive_le X hN

/-- The range of `𝒟` consists of the elements that commute with `N`. -/
theorem BlockSplitting.mem_range_ofPeriodic {X : A} :
    X ∈ Set.range (ofPeriodic hN hper).diag ↔ Commute N X := by
  refine ⟨by rintro ⟨Y, rfl⟩; exact LGT.PeriodicAverage.commute_average_self Y hper,
    fun hX ↦ ⟨X, ?_⟩⟩
  have h := LGT.PeriodicAverage.lie_primitive X hper
  rw [LGT.PeriodicAverage.primitive_of_commute hX.symm, Ring.lie_def, zero_mul, mul_zero,
    sub_zero] at h
  exact sub_eq_zero.mp h.symm

/-- **Conservation of `N` to every order**: every term of the series of `K` commutes with `N`. -/
theorem BlockSplitting.commute_effectiveCoeff_ofPeriodic (n : ℕ) :
    Commute N ((ofPeriodic hN hper).effectiveCoeff V n) :=
  (mem_range_ofPeriodic hN hper).mp ⟨_, rfl⟩

/-- **Number conservation**: for a self-adjoint `N` with `exp (2 π i N) = 1`, a number operator for
instance, and `15 π ‖V‖ ≤ 2` there is a unitary `e^S` with `e^S (N + V) e^{-S} = N + K`, where `K`
commutes with `N`, together with all terms of its series. -/
theorem exists_unitary_commute_of_periodic (hV : IsSelfAdjoint V) (hε : 15 * π * ‖V‖ ≤ 2) :
    ∃ S K : A, star S = -S ∧ IsSelfAdjoint K ∧ Commute N K ∧ NormedSpace.exp S ∈ unitary A ∧
      ‖S‖ ≤ π * ‖V‖ ∧ ‖K‖ ≤ 2 * ‖V‖ ∧
      NormedSpace.exp S * (N + V) * NormedSpace.exp (-S) = N + K ∧
      ∀ M, ‖K - ∑ n ∈ range (M + 1), (BlockSplitting.ofPeriodic hN hper).effectiveCoeff V n‖ ≤
        2 * ‖V‖ * (15 * π / 2 * ‖V‖) ^ M := by
  have hθ : 5 * (1 + 2) * (π / 2) * ‖V‖ = 15 * π / 2 * ‖V‖ := by ring
  obtain ⟨S, K, h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := BlockSplitting.exists_unitary
    (BlockSplitting.isReduced_ofPeriodic hN hper) (BlockSplitting.hasBounds_ofPeriodic hN hper)
    (fun X ↦ LGT.PeriodicAverage.norm_average_le X hN)
    (fun X ↦ (LGT.PeriodicAverage.star_average X hN).symm)
    (fun X ↦ by
      change LGT.PeriodicAverage.primitive N (star X) =
        -star (LGT.PeriodicAverage.primitive N X)
      rw [LGT.PeriodicAverage.star_primitive X hN, neg_neg]) hV (by linarith)
  rw [hθ] at h9
  exact ⟨S, K, h1, h3, (BlockSplitting.mem_range_ofPeriodic hN hper).mp h4, h5,
    h6.trans_eq (by ring), h7, h8, h9⟩

end Periodic

/-! ### Clusters of the spectrum -/

section Clusters

variable {A : Type*} [CStarAlgebra A] {ι : Type*} {H₀ V : A} {c : ℝ → ι} {Δ : ℝ}

/-- **Clusters**: the function `c` is a partition of the spectrum of `H₀` into the parts `c⁻¹ {i}`,
at distances at least `Δ` from each other. -/
def HasClusterGap (H₀ : A) (c : ℝ → ι) (Δ : ℝ) : Prop :=
  ∀ x ∈ spectrum ℝ H₀, ∀ y ∈ spectrum ℝ H₀, c x ≠ c y → Δ ≤ |x - y|

theorem HasClusterGap.hasSpectralGap (h : HasClusterGap H₀ c Δ) (i : ι) :
    HasSpectralGap H₀ (c ⁻¹' {i}) Δ := fun x hx y hy ↦
  h x hx.1 y hy.1 fun e ↦ hy.2 (e.symm.trans hx.2)

/-- The spectral projections of the clusters. -/
noncomputable def clusterProj (H₀ : A) (c : ℝ → ι) (i : ι) : A := spectralProj (c ⁻¹' {i}) H₀

variable [Fintype ι]

/-- The spectral projections of the clusters are orthogonal, with sum `1`. -/
theorem completeOrthogonalIdempotents_clusterProj (hH : IsSelfAdjoint H₀) (hΔ : 0 < Δ)
    (h : HasClusterGap H₀ c Δ) : CompleteOrthogonalIdempotents (clusterProj H₀ c) := by
  classical
  have hc := fun i ↦ (h.hasSpectralGap i).continuousOn hΔ
  refine ⟨⟨fun i ↦ (isStarProjection_spectralProj (h.hasSpectralGap i) hΔ).isIdempotentElem,
    fun i j hij ↦ ?_⟩, ?_⟩
  · simp only [clusterProj, spectralProj]
    rw [← cfc_mul _ _ H₀ (hc i) (hc j), ← cfc_zero ℝ H₀]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : c x = i
    · simp [hx, hij]
    · simp [hx]
  · simp only [clusterProj, spectralProj]
    rw [← cfc_sum_univ _ H₀ hc, ← cfc_one ℝ H₀]
    refine cfc_congr fun x _ ↦ ?_
    simp [Set.indicator_apply]

omit [Fintype ι] in
theorem isSelfAdjoint_clusterProj (i : ι) : IsSelfAdjoint (clusterProj H₀ c i) :=
  cfc_predicate _ H₀

/-- `X ↦ 𝒮(X - 𝒟(X))`, for the average `𝒮` for the gap `Δ`. -/
private noncomputable def clusterPrimitive (hH : IsSelfAdjoint H₀) (hΔ : 0 < Δ) (c : ℝ → ι) :
    A →ₗ[ℂ] A :=
  LGT.GapAverage.primitive hH hΔ ∘ₗ
    (LinearMap.id - (pinching (clusterProj H₀ c) : A →ₗ[ℂ] A))

private theorem norm_clusterPrimitive_le (hH : IsSelfAdjoint H₀) (hΔ : 0 < Δ)
    (h : HasClusterGap H₀ c Δ) (X : A) : ‖clusterPrimitive hH hΔ c X‖ ≤ π / Δ * ‖X‖ := by
  refine (LGT.GapAverage.norm_primitive_le hH hΔ _).trans ?_
  have h0 := norm_pinching_le (completeOrthogonalIdempotents_clusterProj hH hΔ h)
    isSelfAdjoint_clusterProj X
  have h1 : ‖X - pinching (clusterProj H₀ c) X‖ ≤ 2 * ‖X‖ :=
    (norm_sub_le _ _).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

private theorem lie_clusterPrimitive (hH : IsSelfAdjoint H₀) (hΔ : 0 < Δ)
    (h : HasClusterGap H₀ c Δ) (X : A) :
    ⁅clusterPrimitive hH hΔ c X, H₀⁆ = pinching (clusterProj H₀ c) X - X := by
  have hp := completeOrthogonalIdempotents_clusterProj hH hΔ h
  have h1 : X - pinching (clusterProj H₀ c) X =
      (2⁻¹ : ℂ) • ∑ i, offDiag (clusterProj H₀ c i) X := by
    rw [sum_offDiag hp.complete, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have h2 : ∀ i, ⁅LGT.GapAverage.primitive hH hΔ (offDiag (clusterProj H₀ c i) X), H₀⁆ =
      -offDiag (clusterProj H₀ c i) X := fun i ↦
    (h.hasSpectralGap i).lie_primitive hH hΔ (isOffDiag_offDiag (hp.idem i) X)
  change ⁅LGT.GapAverage.primitive hH hΔ (X - pinching (clusterProj H₀ c) X), H₀⁆ = _
  rw [← neg_sub X, h1, map_smul, map_sum, LGT.PeriodicAverage.smul_lie', Ring.lie_def,
    sum_mul, mul_sum, ← sum_sub_distrib, ← smul_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun i _ ↦ (Ring.lie_def _ _).symm.trans (h2 i))

/-- **The splitting for the clusters of the spectrum**: `𝒟` is the block-diagonal part for the
spectral projections of the clusters, and `L X = 𝒮(X - 𝒟(X))` with the average `𝒮` for the gap `Δ`,
so that `‖L‖ ≤ π / Δ` for any number of clusters. -/
noncomputable def BlockSplitting.ofClusters (hH : IsSelfAdjoint H₀) (hΔ : 0 < Δ)
    (h : HasClusterGap H₀ c Δ) : BlockSplitting (innerDerivation H₀) :=
  .ofLie (𝒟 := (pinching (clusterProj H₀ c) : A →ₗ[ℂ] A)) (d := 1) (ℓ := π / Δ)
    (𝒮 := clusterPrimitive hH hΔ c)
    (fun X ↦ (norm_pinching_le (completeOrthogonalIdempotents_clusterProj hH hΔ h)
      isSelfAdjoint_clusterProj X).trans_eq (one_mul _).symm)
    (norm_clusterPrimitive_le hH hΔ h) (lie_clusterPrimitive hH hΔ h)

variable (hH : IsSelfAdjoint H₀) (hΔ : 0 < Δ) (h : HasClusterGap H₀ c Δ)

theorem BlockSplitting.ofClusters_diag (X : A) :
    (ofClusters hH hΔ h).diag X = pinching (clusterProj H₀ c) X := rfl

theorem BlockSplitting.ofClusters_prim (X : A) : (ofClusters hH hΔ h).prim X =
    LGT.GapAverage.primitive hH hΔ (X - pinching (clusterProj H₀ c) X) := rfl

theorem BlockSplitting.isReduced_ofClusters : (ofClusters hH hΔ h).IsReduced := by
  have hp := completeOrthogonalIdempotents_clusterProj hH hΔ h
  have hc : ∀ i, Commute (clusterProj H₀ c i) H₀ := fun i ↦ commute_spectralProj _ _
  refine isReduced_ofLie _ _ (lie_clusterPrimitive hH hΔ h) (fun X ↦ ?_) fun X ↦ ?_
  · change LGT.GapAverage.primitive hH hΔ (⁅H₀, X⁆ - pinching (clusterProj H₀ c) ⁅H₀, X⁆) =
      ⁅H₀, LGT.GapAverage.primitive hH hΔ (X - pinching (clusterProj H₀ c) X)⁆
    rw [← LGT.GapAverage.primitive_lie, Ring.lie_def, map_sub (pinching _), pinching_mul_left hc,
      pinching_mul_right hc, Ring.lie_def]
    congr 1
    noncomm_ring
  · change LGT.GapAverage.primitive hH hΔ (pinching (clusterProj H₀ c) X -
      pinching (clusterProj H₀ c) (pinching (clusterProj H₀ c) X)) = 0
    rw [pinching_eq_self hp fun i ↦ commute_pinching hp i X, sub_self, map_zero]

theorem BlockSplitting.hasBounds_ofClusters : (ofClusters hH hΔ h).HasBounds 2 (π / Δ) :=
  hasBounds_two (by positivity)
    (norm_pinching_le (completeOrthogonalIdempotents_clusterProj hH hΔ h)
      isSelfAdjoint_clusterProj) (norm_clusterPrimitive_le hH hΔ h)

include hH hΔ h

/-- **Clusters of the spectrum**: if the spectrum of the self-adjoint `H₀` is a union of finitely
many clusters at distances at least `Δ` and `15 π ‖V‖ ≤ Δ`, there is a unitary `e^S` with
`e^S (H₀ + V) e^{-S} = H₀ + K`, where `K` commutes with the spectral projections of all clusters.
The constants do not depend on the number of the clusters, and the terms `K_n` of the series commute
with the projections as well. -/
theorem exists_unitary_commute_of_clusters (hV : IsSelfAdjoint V) (hε : 15 * π * ‖V‖ ≤ Δ) :
    ∃ S K : A, star S = -S ∧ IsSelfAdjoint K ∧ (∀ i, Commute (clusterProj H₀ c i) K) ∧
      NormedSpace.exp S ∈ unitary A ∧ ‖S‖ ≤ 2 * π / Δ * ‖V‖ ∧ ‖K‖ ≤ 2 * ‖V‖ ∧
      NormedSpace.exp S * (H₀ + V) * NormedSpace.exp (-S) = H₀ + K ∧
      ∀ M, ‖K - ∑ n ∈ range (M + 1), (BlockSplitting.ofClusters hH hΔ h).effectiveCoeff V n‖ ≤
        2 * ‖V‖ * (15 * π / Δ * ‖V‖) ^ M := by
  have hθ : 5 * (1 + 2) * (π / Δ) * ‖V‖ = 15 * π / Δ * ‖V‖ := by ring
  have hp := completeOrthogonalIdempotents_clusterProj hH hΔ h
  have hs : ∀ i, IsSelfAdjoint (clusterProj H₀ c i) := isSelfAdjoint_clusterProj
  obtain ⟨S, K, h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := BlockSplitting.exists_unitary
    (BlockSplitting.isReduced_ofClusters hH hΔ h) (BlockSplitting.hasBounds_ofClusters hH hΔ h)
    (norm_pinching_le hp hs) (fun X ↦ (star_pinching hs X).symm)
    (fun X ↦ by
      rw [BlockSplitting.ofClusters_prim, BlockSplitting.ofClusters_prim,
        LGT.GapAverage.star_primitive, neg_neg, star_sub, star_pinching hs]) hV (by
      rw [hθ, div_mul_eq_mul_div]
      exact (div_le_one hΔ).mpr hε)
  rw [hθ] at h9
  exact ⟨S, K, h1, h3, (mem_range_pinching hp).mp h4, h5, h6.trans_eq (by ring), h7, h8, h9⟩

end Clusters

end ManyBody
