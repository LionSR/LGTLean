/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.RestrictedWalk
import LGTLean.Net.MatrixNet
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Spectral flow on all subsystems in one limit

Take a single subsequence in a finite product, indexed by regions. The resulting
unitaries propagate tails in both directions. The omission estimate works for any
second restriction, with constants independent of the first region. In particular the
same unitaries allow different spatial weights on successive cuts.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Filter Finset Matrix SpectralFilter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}

/-- A family of regional unitaries with two-sided locality and stable under further cuts.
The entry at the full region is prescribed separately. -/
structure IsRegionalFlow (g : Geometry V D m) (p : ℕ) (s M : ℝ)
    (W : Finset V → Matrix (Config X) (Config X) ℂ) : Prop where
  mem : ∀ R, W R ∈ supportedOperators X R
  isUnitary : ∀ R, W R ∈ unitary (Matrix (Config X) (Config X) ℂ)
  transfer : ∀ {ω J}, IsShellWeight (Matrix (Config X) (Config X) ℂ) g p s M ω J →
    ∀ R K {C : ℝ} {O : Matrix (Config X) (Config X) ℂ}, 0 ≤ C → HasTail (matrixNet X) ω C O →
    HasTail (matrixNet X) ω (Real.exp (2 * J) * C) (W R * O * star (W R)) ∧
    HasTail (matrixNet X) ω (Real.exp (2 * J) * C) (star (W R) * O * W R) ∧
    ‖W (R ∩ K) * O * star (W (R ∩ K)) - W R * O * star (W R)‖ ≤
      Real.exp (2 * J) * C * (J * ∑ x ∈ Kᶜ, ω x)

private theorem exists_regional_limit (φ : ℕ → ℕ)
    {Y : Finset V → ℝ → Matrix (Config X) (Config X) ℂ}
    (hY : ∀ R t, (Y R t).IsHermitian) (hy : ∀ R t, Y R t ∈ supportedOperators X R) :
    ∃ W : Finset V → Matrix (Config X) (Config X) ℂ, (∀ R, W R ∈ supportedOperators X R) ∧
      (∀ R, W R ∈ unitary (Matrix (Config X) (Config X) ℂ)) ∧
      ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∀ R,
        Tendsto (fun k ↦ unitaryWalk (Y R) (1 / (φ (τ k) : ℝ)) (φ (τ k))) atTop (𝓝 (W R)) := by
  let f (k : ℕ) (R : Finset V) := unitaryWalk (Y R) (1 / (φ k : ℝ)) (φ k)
  have hu (i R) : f i R ∈ unitary (Matrix (Config X) (Config X) ℂ) := unitaryWalk_unitary (hY R) ..
  have hball (i) : f i ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun R ↦
      CStarRing.norm_le_one_of_mem_unitary (hu i R)
  obtain ⟨W, -, τ, hτ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have hlim := tendsto_pi_nhds.1 ht
  refine ⟨W, fun R ↦ ?_, fun R ↦ ?_, τ, hτ.tendsto_atTop, hlim⟩
  · have hm (j : ℕ) (d : ℝ) : unitaryWalk (Y R) d j ∈ supportedOperators X R := by
      induction j with
      | zero => exact one_mem _
      | succ j ih => exact mul_mem (hermitianUnitaryPath_mem_supportedOperators (hy R _) d) ih
    have hcl := (supportedOperators X R).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
    exact hcl.mem_of_tendsto (hlim R) (Eventually.of_forall fun k ↦ hm _ _)
  · rw [Unitary.mem_iff]
    exact ⟨tendsto_nhds_unique ((hlim R).star.mul (hlim R)) (tendsto_const_nhds.congr fun k ↦
      (Unitary.star_mul_self_of_mem (hu (τ k) R)).symm),
      tendsto_nhds_unique ((hlim R).mul (hlim R).star) (tendsto_const_nhds.congr fun k ↦
        (Unitary.mul_star_self_of_mem (hu (τ k) R)).symm)⟩

/-- **All cuts of an exact transport, with scale-independent comparison.** No continuity
of the chosen shell decomposition, nor uniqueness of a restricted limit, is needed. -/
theorem IsTransport.exists_regionalFlow (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) :
    ∃ W, W univ = U ∧ IsRegionalFlow g p s M W := by
  classical
  let G := fun t ↦ generator p s (H t) F
  have hr (t : ℝ) : ∃ Y : Finset V → Matrix (Config X) (Config X) ℂ, Y univ = G t ∧
      (∀ R, Y R ∈ supportedOperators X R) ∧ (∀ R, (Y R).IsHermitian) ∧
      (t ∈ Set.Ico (0 : ℝ) 1 → IsCutGenerator (matrixNet X) g p s M (G t) Y) := by
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · obtain ⟨Y, hY⟩ := (hT t ht).exists_cutGenerator hF hp hs hD hM
      exact ⟨Y, hY.full, fun R ↦ mem_matrixNet_region.1 (hY.mem R), hY.selfAdjoint, fun _ ↦ hY⟩
    · refine ⟨fun R ↦ if R = univ then G t else 0, ite_eq_left rfl, fun R ↦ ?_, fun R ↦ ?_,
        fun ht' ↦ (ht ht').elim⟩
      · dsimp only
        split
        · subst R
          rw [supportedOperators_univ]
          trivial
        · exact zero_mem _
      · dsimp only
        split
        · exact generator_selfAdjoint p s (hH t) hF.selfAdjoint
        · exact isHermitian_zero
  choose Y hy hm hu hcut using hr
  let Z := fun (R : Finset V) t ↦ Y t R
  obtain ⟨-, φ, hφ, hfull⟩ := hU
  obtain ⟨W, hw, hW, τ, hτ, hlim⟩ := exists_regional_limit φ (Y := Z)
    (fun R t ↦ hu t R) (fun R t ↦ hm t R)
  refine ⟨W, ?_, hw, hW, ?_⟩
  · apply tendsto_nhds_unique (hlim univ)
    simpa only [show Z univ = G from funext hy, G, Function.comp_def, walk_eq_unitaryWalk]
      using hfull.comp hτ
  intro ω J hω R K C O hC hO
  have hpR : Propagates (matrixNet X) ω J (Z R) :=
    fun t ht _ _ hC' hO' ↦ (hcut t ht).propagate hω R hC' hO'
  have hzr (R t) : (Z R t).IsHermitian := hu t R
  let A R k := unitaryWalk (Z R) (1 / (φ (τ k) : ℝ)) (φ (τ k))
  have hev : ∀ᶠ k in atTop, HasTail (matrixNet X) ω (Real.exp (2 * J) * C)
      (A R k * O * star (A R k)) ∧ HasTail (matrixNet X) ω (Real.exp (2 * J) * C)
      (star (A R k) * O * A R k) ∧
      ‖A (R ∩ K) k * O * star (A (R ∩ K) k) - A R k * O * star (A R k)‖ ≤
        Real.exp (2 * J) * C * (J * ∑ x ∈ Kᶜ, ω x) := by
    filter_upwards [(hφ.comp hτ).eventually (eventually_gt_atTop 0)] with k hk
    have hn : 0 < φ (τ k) := hk
    have he : (φ (τ k) : ℝ) * (1 / (φ (τ k) : ℝ)) = 1 := by
      rw [one_div, mul_inv_cancel₀ (by positivity)]
    have h1 := unitaryWalk_comparison (hzr R) (hzr (R ∩ K)) hpR
      (fun t ht _ _ hc ho ↦ (hcut t ht).compare hω R K hc ho)
      hω.nonneg hω.strength_nonneg hC hO (by positivity) he.le
    have h2 := hO.unitaryWalk_star hC (by positivity) (hzr R) hpR he.le
    rw [he, mul_one, one_mul] at h1
    rw [he, mul_one] at h2
    exact ⟨h1.1, h2, h1.2⟩
  have ho := tendsto_const_nhds (f := atTop (α := ℕ)) (x := O)
  have hf (R) := ((hlim R).mul ho).mul (hlim R).star
  have hb := ((hlim R).star.mul ho).mul (hlim R)
  refine ⟨fun B L hL ↦ ?_, fun B L hL ↦ ?_, le_of_tendsto ((hf (R ∩ K)).sub (hf R)).norm
    (hev.mono fun _ h ↦ h.2.2)⟩
  · have hl := tendsto_const_nhds (f := atTop (α := ℕ)) (x := L)
    exact le_of_tendsto ((hl.mul (hf R)).sub ((hf R).mul hl)).norm
      (hev.mono fun _ h ↦ h.1 B L hL)
  · have hl := tendsto_const_nhds (f := atTop (α := ℕ)) (x := L)
    exact le_of_tendsto ((hl.mul hb).sub (hb.mul hl)).norm (hev.mono fun _ h ↦ h.2.1 B L hL)

end ManyBody.SpectralFlow

end
