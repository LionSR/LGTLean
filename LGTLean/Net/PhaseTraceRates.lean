/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseLimit

/-!
# Common phase rates for continuous-time traces on different tori

Fix a physical comparison radius. The rate per cell is bounded uniformly in
the mesh, and the same number works in every ambient torus. Choose one
subsequential limit. For each size and twist separately, pass the differential
inequalities to the limit along that same subsequence. No convergence rate in
the Trotter formula, and no positive lower bound on either phase mass, is needed.
-/

open Filter Topology Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open RandomCluster PottsTrace

variable {M r R : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]
  {q a b η : ℝ}

private theorem col_mean_mem (K : Type*) [CommGroup K] [Finite K] (x : Vertex 2 M M)
    (B : Finset (Vertex 2 M (M * r))) (hR : 3 < R)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    boxMean (fun e ↦ constOn K (ends e)) (constOn K B) (odds q a b r)
      (radialBox r x R) (openCount (spatialColumn r x)) ∈ Set.Icc (0 : ℝ) (6 * a) := by
  classical
  have hw : ∀ e : Bond 2 M (M * r), 0 < odds q a b r e :=
    odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))
  have hsub : spatialColumn r x ⊆ radialBox r x R := fun e he ↦ by
    have hv : e.1 ∈ ends e := mem_ends.mpr (.inl rfl)
    exact mem_radialBox.mpr ⟨_, hv, (dist_of_mem_cellBox (spatialColumn_subset x he) hv).trans_lt
      (by exact_mod_cast (show 0 + 3 < R by omega))⟩
  have hloc : ∀ O, openCount (spatialColumn r x) O =
      openCount (spatialColumn r x) (O ∩ radialBox r x R) := fun O ↦ by
    rw [openCount, openCount, inter_assoc, inter_eq_right.mpr hsub]
  rw [← freeBox_eq hw (openCount_mono _) hloc]
  refine ⟨?_, (mean_card_le hw _).trans (sum_spatialColumn_le ha q b x)⟩
  exact div_nonneg (sum_nonneg fun O _ ↦ mul_nonneg (Nat.cast_nonneg _) (weight_pos hw _).le)
    (sum_nonneg fun _ _ ↦ (weight_pos hw _).le)

private theorem exists_coefficient (K : Type*) [CommGroup K] [Fintype K]
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hR : 3 < R) (r : ℕ) [NeZero r] (u : Bool) :
    ∃ F ∈ Set.Icc (0 : ℝ) (6 * a), ∀ (M : ℕ) [NeZero M], 2 * (R + 1) < M →
      (if u then freeRate K M r q a b R else wiredRate K M r q a b R) = M ^ 3 * F := by
  obtain ⟨F, W, h⟩ := exists_box_rates K hq ha hb r (by omega : 1 ≤ R)
  let N := 2 * (R + 1) + 1
  let c := if u then F else W
  have he (M : ℕ) [NeZero M] (hM : 2 * (R + 1) < M) :
      (if u then freeRate K M r q a b R else wiredRate K M r q a b R) = M ^ 3 * c := by
    unfold c
    rw [(h M hM).1, (h M hM).2]
    split <;> rfl
  refine ⟨c, ?_, he⟩
  let B := fun x : Vertex 2 N N ↦ if u then ∅ else outerEnds (radialBox r x R)
  let m := fun x : Vertex 2 N N ↦ boxMean (fun e ↦ constOn K (ends e)) (constOn K (B x))
    (odds q a b r) (radialBox r x R) (openCount (spatialColumn r x))
  have hm : ∀ x, m x ∈ Set.Icc (0 : ℝ) (6 * a) := fun x ↦ col_mean_mem K x _ hR hq ha hb
  have hc : ∑ x, m x = N ^ 3 * c := by
    rw [← he N (by unfold N; omega)]
    cases u <;> simp only [m, B, Bool.false_eq_true, ite_false, ite_true, freeRate, wiredRate]
  have hN : 0 < (N : ℝ) ^ 3 := by unfold N; positivity
  have h0 := sum_nonneg (s := univ) (fun x _ ↦ (hm x).1)
  have h1 := sum_le_sum (s := univ) (fun x _ ↦ (hm x).2)
  have hcard : Fintype.card (Vertex 2 N N) = N ^ 3 := by simp [Vertex, ZMod.card, pow_succ]
  rw [hc] at h0
  rw [hc, sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow] at h1
  exact ⟨nonneg_of_mul_nonneg_right h0 hN, le_of_mul_le_mul_left h1 hN⟩

private theorem PhaseRates.bound (H : PhaseRates K M r q a b R η)
    {γ : Fin 2 → K} {k : K} (h : γ ≠ 1 ∨ k ≠ 1) {u : Bool} {F : ℝ}
    (hc : (if u then freeRate K M r q a b R else wiredRate K M r q a b R) = M ^ 3 * F) :
    let D := phaseSum K q a b (phaseEvent (M := M) (r := r) γ k u)
    let Z := ∑ O : Finset (Bond 2 M (M * r)), clusterWeight K ends (odds q a b r) ∅ O
    |deriv D 0 - M ^ 3 * F * D 0| ≤ η * Z := by
  intro D Z
  rw [← hc, abs_sub_le_iff]
  cases u
  · exact ⟨sub_le_iff_le_add'.mpr (H γ k h).2.2, sub_le_iff_le_add'.mpr (H γ k h).2.1⟩
  · exact ⟨sub_le_iff_le_add'.mpr (H γ k h).1.2, sub_le_iff_le_add'.mpr (H γ k h).1.1⟩

variable [DecidableEq K]

/-- A common coefficient in continuous time, for all nonidentity twists and all
ambient tori where the finite-mesh estimates hold. -/
theorem exists_trace_coefficient (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (ha : 0 < a) (hb : 0 < b) (hR : 3 < R) (u : Bool) :
    ∃ F ∈ Set.Icc (0 : ℝ) (6 * a), ∀ (M : ℕ) [NeZero M], 2 * (R + 1) < M →
      ∀ η : ℝ, (∀ᶠ r : ℕ in atTop, ∀ [NeZero r], PhaseRates K M r (Fintype.card K) a b R η) →
      ∀ (γ : Fin 2 → K) (k : K), γ ≠ 1 ∨ k ≠ 1 →
        let D := phaseTrace M γ k u a b
        |deriv D 0 - M ^ 3 * F * D 0| ≤ η * twistedTrace M (1 : Fin 2 → K) 1 a b := by
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  choose f hf he using fun m : ℕ ↦ exists_coefficient K hq ha hb hR (m + 1) u
  obtain ⟨F, hF, ρ, hρ, hlim⟩ := isCompact_Icc.tendsto_subseq hf
  refine ⟨F, hF, fun M _ hM η hη γ k h ↦ ?_⟩
  have hd := (tendsto_deriv_meshPhase M γ k u ha hb).comp hρ.tendsto_atTop
  have hx := (tendsto_meshPhase M γ k u a hb 0).comp hρ.tendsto_atTop
  have hz := (tendsto_meshTotal M K a hb).comp hρ.tendsto_atTop
  refine le_of_tendsto_of_tendsto
    (hd.sub ((hlim.const_mul ((M : ℝ) ^ 3)).mul hx)).abs (hz.const_mul η) ?_
  filter_upwards [hρ.tendsto_atTop.eventually ((tendsto_add_atTop_nat 1).eventually hη)]
    with i hi
  have hcoef := he (ρ i) M hM
  have hp := meshFactor_pos M (ρ i + 1) hq hb
  have hbd := mul_le_mul_of_nonneg_left (PhaseRates.bound hi h hcoef) hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_left_comm _ ((M : ℝ) ^ 3 * _),
    mul_left_comm _ η] at hbd
  exact hbd

end LGT.SpaceTime

end
