/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLangevin
import LGTLean.Gauge.CircleDepth

/-!
# Uniform finite-size activation energy for two-dimensional U(1) Wilson theory

At area `V = M N` the barrier is
`2 + (V-2)(1-cos(π/(V-2))) - V(1-cos(2π/V))`.
For each of the five rates the logarithm divided by `β` converges to the
negative of this barrier, uniformly over all rectangular tori with sides
at least two. This includes the zero barrier at area four.

The upper test for angular gradients is constant on connected parts of
energy levels. The gauge group is connected, so the same formula holds
when one restricts to the gauge-invariant test class.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.CircleHeatBath

open HeatBath Landscape AngleModel

variable {M N : ℕ} [NeZero M] [NeZero N] {β : ℝ}

theorem law_dualTorus (hβ : 0 ≤ β) :
    Law (dualTorus M N).circleAction β (M * (N : ℝ)) ((wilson hβ).torus M N) := by
  intro x
  rw [wilson_eq_sum hβ]
  simp only [Lattice.circleAction, ContinuousMap.coe_mk, dualTorus_divergence,
    torusPlaquetteSum, action]

theorem levelTests_subset_gaugeInvariant :
    levelTests (dualTorus M N).circleAction ⊆ gaugeInvariant M N := by
  intro f hf k x
  let u (j : ZMod M × ZMod N → Circle) := GroupElement.gaugeAct (Λ := rectangularTorus M N) j x
  have hu : Continuous u := continuous_pi fun e ↦ by unfold u GroupElement.gaugeAct; fun_prop
  have he (j : ZMod M × ZMod N → Circle) :
      (dualTorus M N).circleAction (u j) = (dualTorus M N).circleAction x := by
    apply sum_congr rfl
    intro v _
    rw [dualTorus_divergence, dualTorus_divergence]
    unfold u
    rw [GroupElement.holonomy_gaugeAct, mul_comm (j v), mul_inv_cancel_right]
  refine hf (Set.range u) (isPreconnected_range hu) _ ⟨k, rfl⟩ x
    ⟨1, GroupElement.gaugeAct_one x⟩ ?_
  rintro _ ⟨j, rfl⟩
  exact (he j).trans (he k).symm

theorem depth_wilson (hM : 2 ≤ M) (hN : 2 ≤ N) :
    depth (dualTorus M N).circleAction 1 = activation (↑(M * N) : ℝ) := by
  have hn : 4 ≤ Fintype.card (ZMod M × ZMod N) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    exact Nat.mul_le_mul hM hN
  rw [Lattice.depth_circleAction (fun v ↦ (dualTorus_connected v).some) hn,
    Fintype.card_prod, ZMod.card, ZMod.card]

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Exact fixed-volume exponents. Both angular test classes can depend on
the coupling, provided they contain the gauge-invariant observables and are
closed under adding constants. -/
theorem tendsto_log_rates_of_fixed_size (hM : 2 ≤ M) (hN : 2 ≤ N)
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) (hb : Tendsto β l atTop)
    {θ : ℝ} (hθ : 0 ≤ θ)
    {S : ι → Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, gaugeInvariant M N ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    let t := 𝓝 (-activation (↑(M * N) : ℝ))
    let W := fun i ↦ (wilson (hβ i)).torus M N
    Tendsto (fun i ↦ Real.log (gap ν M N (hβ i)) / β i) l t ∧
    Tendsto (fun i ↦ Real.log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l t ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l t ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i) l t := by
  have hn : 4 ≤ Fintype.card (ZMod M × ZMod N) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    exact Nat.mul_le_mul hM hN
  have hw : ∀ᶠ i in l, ∃ c, Law (dualTorus M N).circleAction (β i) c
      ((wilson (hβ i)).torus M N) := Eventually.of_forall fun i ↦ ⟨_, law_dualTorus (hβ i)⟩
  have ht := Lattice.tendsto_log_circle_rates (fun v ↦ (dualTorus_connected v).some) hn ν hb hw hθ
    (hS.mono fun _ h ↦ levelTests_subset_gaugeInvariant.trans h) hs
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at ht
  exact ht

/-- **Uniform activation law over all rectangular tori.** One temperature
threshold works simultaneously for every pair of side lengths. For the
heat-bath entropy rate use `θ = 0` for tensorization and `θ = 1` for modified
log-Sobolev. Both the full and gauge-invariant gradient rates are covered.
The threshold is existential. -/
theorem uniform_activation {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {β : ℝ}, B ≤ β → ∀ {M N : ℕ} [NeZero M] [NeZero N],
      2 ≤ M → 2 ≤ N → ∀ (hβ : 0 ≤ β) {S : Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)},
      gaugeInvariant M N ⊆ S → (∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S) →
      let W := (wilson hβ).torus M N
      let close (r : ℝ) := |Real.log r / β + activation (↑(M * N) : ℝ)| < ε
      close (gap ν M N hβ) ∧ close (W.entropyRate (fun _ ↦ ν) univ θ) ∧
      close (W.gradientGap ν S) ∧ close (W.gradientEntropyRate ν S) := by
  let Q (b : ℝ) (m n : ℕ) [NeZero m] [NeZero n] (hb : 0 ≤ b)
      (s : Set C((ZMod m × ZMod n) × Bool → Circle, ℝ)) :=
    let W := (wilson hb).torus m n
    let close (r : ℝ) := |Real.log r / b + activation (↑(m * n) : ℝ)| < ε
    close (gap ν m n hb) ∧ close (W.entropyRate (fun _ ↦ ν) univ θ) ∧
    close (W.gradientGap ν s) ∧ close (W.gradientEntropyRate ν s)
  let P (b : ℝ) (m n : ℕ) := ∃ (_ : NeZero m) (_ : NeZero n) (hb : 0 ≤ b)
      (s : Set C((ZMod m × ZMod n) × Bool → Circle, ℝ)), gaugeInvariant m n ⊆ s ∧
      (∀ f ∈ s, ∀ c, ContinuousMap.const _ c + f ∈ s) ∧ ¬Q b m n hb s
  let U (i : ℕ × ℕ) := 2 ≤ i.1 ∧ 2 ≤ i.2
  suffices hh : ∃ B : ℝ, 0 < B ∧ ∀ b ≥ B, ∀ j, U j → ¬P b j.1 j.2 by
    obtain ⟨B, hp, h⟩ := hh
    refine ⟨B, hp, ?_⟩
    intro b hb m n _ _ hm hn hβ S hS hs
    by_contra he
    exact h b hb (m, n) ⟨hm, hn⟩ ⟨inferInstance, inferInstance, hβ, S, hS, hs, he⟩
  refine uniform_of_sequences (fun i : ℕ × ℕ ↦ i.1 * i.2) U
    (fun b i ↦ P b i.1 i.2) ?_ ?_ ?_
  · intro k
    refine ((Set.finite_Iio k).prod (Set.finite_Iio k)).subset ?_
    rintro ⟨m, n⟩ ⟨⟨hm, hn⟩, h⟩
    exact ⟨(Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans_lt h,
      (Nat.le_mul_of_pos_left _ (by omega : 0 < m)).trans_lt h⟩
  · rintro ⟨m, n⟩ ⟨hm, hn⟩ b hb h
    change ∀ i, P (b i) m n at h
    unfold P at h
    choose em en ht S hS hs he using h
    have := em 0
    have := en 0
    obtain ⟨hg, ha, hd, hl⟩ := tendsto_log_rates_of_fixed_size ν hm hn ht hb hθ
      (Eventually.of_forall hS) (Eventually.of_forall hs)
    have hy : Tendsto (fun _ : ℕ ↦ activation (↑(m * n) : ℝ)) atTop
        (𝓝 (activation (↑(m * n) : ℝ))) := tendsto_const_nhds
    obtain ⟨i, hi⟩ := (eventually_close_rates hε hg ha hd hl hy).exists
    exact he i hi
  · intro b u hb hu' hv h
    let m (i) := (u i).1
    let n (i) := (u i).2
    have hm (i) : 2 ≤ m i := (hu' i).1
    have hn (i) : 2 ≤ n i := (hu' i).2
    change Tendsto (fun i ↦ m i * n i) atTop atTop at hv
    change ∀ i, P (b i) (m i) (n i) at h
    unfold P at h
    choose em en ht S hS hs he using h
    have : ∀ i, NeZero (m i) := em
    have : ∀ i, NeZero (n i) := en
    have hm' := Eventually.of_forall (f := atTop) hm
    have hn' := Eventually.of_forall (f := atTop) hn
    have hu := Eventually.of_forall (f := atTop) fun i ↦
      hS i (totalCharge_mem (cutoff_lt (ht i)))
    have hg := tendsto_log_gap_of_area ν ht hb hm' hn' hv
    have ha := tendsto_log_entropyRate ν ht hb hm' hn' hv hθ
    have hd := tendsto_log_gradient_gap ν ht hb hm' hn' hv hu
    have hl := tendsto_log_gradient_entropy ν ht hb hm' hn' hv hu (Eventually.of_forall hs)
    have hy : Tendsto (fun i ↦ activation (↑(m i * n i) : ℝ)) atTop (𝓝 2) :=
      tendsto_activation.comp (tendsto_natCast_atTop_atTop.comp hv)
    obtain ⟨i, hi⟩ := (eventually_close_rates hε hg ha hd hl hy).exists
    exact he i hi

end LGT.CircleHeatBath
