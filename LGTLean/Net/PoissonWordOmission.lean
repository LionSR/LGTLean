/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.ManyBody.Dynamics.ChannelWord.ComponentOscillation
import QICLean.ManyBody.Dynamics.ChannelWord.ExponentialShells
import QICLean.ManyBody.Dynamics.ChannelWord.GroundVectors
import QICLean.ManyBody.PoissonWord.LatticeOmission
import QICLean.ManyBody.PoissonWord.SpatialGrowth
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
import QICLean.ManyBody.Sites.SiteOscillation

/-!
# Omitting distant channels when their number grows with the distance

Run a Poisson word of root channels of positive contractions `k_i`, `‖k_i‖ ≤ 1`, anchored at the
sites `a_i` of a graph and localized with stretched-exponential tails, on an operator `B` of the
sites `S`, and keep only the events with labels in a set `P`. QICLean bounds the difference by
`A t |S| ‖B‖ e^{v t - γ r^α}`, if the omitted labels are farther than `r` from `S` and every site
carries at most `μ` labels
(`ManyBody.graph_integrable_and_integral_channelWordOmissionDefect_le`); the rate `v` is linear in
`μ`. This file treats a number of labels that grows with the distance from `S`.

* `ManyBody.graph_channelWordOmissionDefect_le_of_growth`: the rate `v` contains only the number of
  the **retained** labels at a site. The number of all labels at a site `x` may grow as
  `ν e^{δ d(x, S)^α}`, `δ` a fixed fraction of the decay rate, and enters by the prefactor `ν` only.
* `ManyBody.domain_channelWordOmissionDefect_le_of_growth`,
  `ManyBody.domainConstraintWord_omission_of_growth`: the same on finite domains of `ℤ²`, for the
  channel words and for the products of the roots `(1 - k_i)^{1/2}` on a common zero vector.
* `ManyBody.graphConstraintWord_omission_of_growth`: the products of the roots on a common zero
  vector, on a finite graph with `|ball(x, l)| ≤ K (l + 1)²`.
* `ManyBody.exp_channelOmissionRate_le`: if the labels within the distance `r` of
  `S` are retained, `μ` bounds their number at a site, and `r^α ≥ (2/γ) v(μ) t_*`, the bound for
  the times `t ≤ t_*` is `A ν t |S| ‖B‖ e^{-γ r^α / 2}`. The size of the domain does not enter.
* `ManyBody.sq_log_add_le`: a number of labels of the order `(log (n + d))²` satisfies the
  hypothesis on the growth, with `ν` of the order `(log n)²`.

*Proof.* The difference of the words is an integral over the time of the omitted event, and before
this event only retained events occur. Hence the growth of the oscillations is that of the retained
word. In the sum over the omitted labels the growth `e^{δ d^α}` is absorbed by a part of the
localization tails, because `d ↦ d^α` is subadditive for `α ≤ 1`.

These statements mention no gauge theory and belong in QICLean, next to
`QICLean/ManyBody/PoissonWord/SpatialOmission.lean`, whose proof they follow.

Source of the uniform case: OpenAI, *A two-dimensional area law from a global spectral gap*,
`09-amplification.tex`, Lemma 10.1, as cited in QICLean.
-/

open QuantumCircuit Matrix MeasureTheory
open scoped BigOperators Kronecker ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder
  ComplexOrder

namespace ManyBody

/-- The number of labels at an anchor, weighted with the profile of the distance from `S`: the
growth with the distance is absorbed by the shell and by a part of the profile. -/
theorem fiber_mul_exponentialDistanceProfile_le {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (S : Finset ι) {δ β α ν m : ℝ} (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (hα : 0 < α) (hα₁ : α ≤ 1)
    {x z : ι} {l : ℕ} (hz : z ∈ graphBall G x l)
    (hm : ∀ s ∈ S, G.Reachable x s → m ≤ ν * Real.exp (δ * (G.dist x s : ℝ) ^ α)) :
    letI := graphPseudoEMetricSpace G
    m * Metric.exponentialDistanceProfile (S : Set ι) β α z ≤
      ν * (Real.exp (δ * (l : ℝ) ^ α) *
        Metric.exponentialDistanceProfile (S : Set ι) (β - δ) α z) := by
  classical
  let := graphPseudoEMetricSpace G
  by_cases hzS : Metric.infEDist z (S : Set ι) = ⊤
  · simp [Metric.exponentialDistanceProfile, hzS]
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hzS (by simp [h])
  obtain ⟨s, hs, hsmin⟩ := S.exists_min_image (fun s ↦ edist z s) hne
  have hinf : Metric.infEDist z (S : Set ι) = edist z s :=
    le_antisymm (Metric.infEDist_le_edist_of_mem hs)
      (Metric.le_infEDist.2 fun s' hs' ↦ hsmin s' hs')
  have hzs : G.Reachable z s := (graphPseudoEMetricSpace_edist_ne_top G z s).1 (hinf ▸ hzS)
  have hxz' : G.edist x z ≠ ⊤ := ne_top_of_le_ne_top (by simp) (mem_graphBall.1 hz)
  have hxz : G.Reachable x z := G.edist_ne_top_iff_reachable.1 hxz'
  have hxzl : G.dist x z ≤ l := by
    exact_mod_cast G.natCast_dist_le_edist.trans (mem_graphBall.1 hz)
  have htri : (G.dist x s : ℝ) ≤ l + G.dist z s := by
    have h1 := hxz.dist_triangle_left s
    exact_mod_cast h1.trans (Nat.add_le_add_right hxzl _)
  have hpow : (G.dist x s : ℝ) ^ α ≤ (l : ℝ) ^ α + (G.dist z s : ℝ) ^ α :=
    (Real.rpow_le_rpow (by positivity) htri hα.le).trans
      (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα.le hα₁)
  rw [Metric.exponentialDistanceProfile_of_ne_top _ _ _ _ hzS,
    Metric.exponentialDistanceProfile_of_ne_top _ _ _ _ hzS, hinf,
    graphPseudoEMetricSpace_edist_toReal]
  refine (mul_le_mul_of_nonneg_right (hm s hs (hxz.trans hzs)) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hν
  nlinarith [mul_le_mul_of_nonneg_left hpow hδ]

/-- **The omitted labels, with a number that grows with the distance.** The bound of
`ManyBody.sum_omitted_graphBall_exponentialDistanceProfile_le` for at most `ν e^{δ d(x, S)^α}`
labels at the site `x`, `δ = min(b, β)/2`, with half of the decay rates. -/
theorem sum_omitted_graphBall_exponentialDistanceProfile_le_of_growth
    {K ν b β α : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν)
    (hb : 0 < b) (hβ : 0 < β) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∀ (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
      (G : SimpleGraph ι) (a : κ → ι),
      (∀ x l, ((graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2) →
      ∀ (E : Finset κ) (S : Finset ι),
        (∀ x, ∀ s ∈ S, G.Reachable x s → ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤
          ν * Real.exp (min b β / 2 * (G.dist x s : ℝ) ^ α)) →
        ∀ (N : ℕ) (r : ℝ), 0 ≤ r →
        (∀ i ∈ E, ∀ s ∈ S, ENNReal.ofReal r < (G.edist (a i) s : ℝ≥0∞)) →
        letI := graphPseudoEMetricSpace G
        (∑ i ∈ E, ∑ l ∈ Finset.range (N + 1), Real.exp (-b * (l : ℝ) ^ α) *
          ∑ z ∈ graphBall G (a i) l, Metric.exponentialDistanceProfile (S : Set ι) β α z) ≤
          ν * omittedAnchorTailConstant K 1 (b / 2) (β / 2) α * S.card *
            Real.exp (-(min b β / 4) * r ^ α) := by
  intro ι κ _ _ _ G a hball E S hgrow N r hr hfar
  classical
  let := graphPseudoEMetricSpace G
  set δ := min b β / 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδb : δ ≤ b / 2 := div_le_div_of_nonneg_right (min_le_left b β) (by norm_num)
  have hδβ : δ ≤ β / 2 := div_le_div_of_nonneg_right (min_le_right b β) (by norm_num)
  -- the sum over the shells, as a function of the anchor
  let F (b β : ℝ) (x : ι) := ∑ l ∈ Finset.range (N + 1), Real.exp (-b * (l : ℝ) ^ α) *
    ∑ z ∈ graphBall G x l, Metric.exponentialDistanceProfile (S : Set ι) β α z
  have hF0 : ∀ x, 0 ≤ F b β x := fun x ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun z _ ↦ Metric.exponentialDistanceProfile_nonneg _ _ _ _)
  let far := Finset.univ.filter fun x ↦ ∀ s ∈ S, ENNReal.ofReal r < (G.edist x s : ℝ≥0∞)
  let m (x : ι) : ℝ := (Finset.univ.filter fun i : κ => a i = x).card
  have h1 : ∑ i ∈ E, F b β (a i) ≤ ∑ x ∈ far, m x * F b β x := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := far) (g := a) fun i hi ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hfar i hi⟩]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hF0 x)
    exact Nat.cast_le.2 (Finset.card_le_card
      (Finset.filter_subset_filter (fun i ↦ a i = x) (Finset.subset_univ E)))
  have h2 : ∀ x, m x * F b β x ≤ ν * F (b / 2) (β / 2) x := fun x ↦ by
    simp only [F, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun z hz ↦ ?_
    have h3 := fiber_mul_exponentialDistanceProfile_le G S (β := β) hδ0 hν hα hα₁ hz (hgrow x)
    have hp := Metric.exponentialDistanceProfile_nonneg (S : Set ι) (β - δ) α z
    have h4 : Metric.exponentialDistanceProfile (S : Set ι) (β - δ) α z ≤
        Metric.exponentialDistanceProfile (S : Set ι) (β / 2) α z := by
      unfold Metric.exponentialDistanceProfile
      split_ifs
      · exact le_rfl
      · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h5 : Real.exp (-b * (l : ℝ) ^ α) * Real.exp (δ * (l : ℝ) ^ α) ≤
        Real.exp (-(b / 2) * (l : ℝ) ^ α) := by
      rw [← Real.exp_add, ← add_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc m x * (Real.exp (-b * (l : ℝ) ^ α) * Metric.exponentialDistanceProfile (S : Set ι) β α z)
        = Real.exp (-b * (l : ℝ) ^ α) *
          (m x * Metric.exponentialDistanceProfile (S : Set ι) β α z) := by ring
      _ ≤ Real.exp (-b * (l : ℝ) ^ α) * (ν * (Real.exp (δ * (l : ℝ) ^ α) *
          Metric.exponentialDistanceProfile (S : Set ι) (β - δ) α z)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = ν * ((Real.exp (-b * (l : ℝ) ^ α) * Real.exp (δ * (l : ℝ) ^ α)) *
          Metric.exponentialDistanceProfile (S : Set ι) (β - δ) α z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h5 h4 hp (Real.exp_pos _).le) hν
  have h3 := sum_omitted_graphBall_exponentialDistanceProfile_le hK zero_le_one (half_pos hb)
    (half_pos hβ) hα hα₁ ι ι G id hball (fun x ↦ by
      have : (Finset.univ.filter fun i : ι => id i = x) = {x} := by ext; simp
      rw [this]; simp) far S N r hr fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hmin : min (b / 2) (β / 2) / 2 = min b β / 4 := by
    rw [min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hmin] at h3
  refine h1.trans ((Finset.sum_le_sum fun x _ ↦ h2 x).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h3 hν).trans (le_of_eq ?_)
  ring

/-- The prefactor of the omission bound for a number of labels that grows with the distance,
without the factor `ν`. -/
noncomputable def growthOmissionPrefactor (C K c α : ℝ) : ℝ :=
  2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2)) *
    omittedAnchorTailConstant K 1 (c / 2 / 2) (c / (4 * (2 : ℝ) ^ α) / 2) α

/-- The spatial exponent `γ = min (c / 2) (c / (4 · 2^α)) / 4` of the omission bound for a number of
labels that grows with the distance. -/
noncomputable def growthOmissionExponent (c α : ℝ) : ℝ :=
  min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 4

theorem growthOmissionPrefactor_nonneg (C K c α : ℝ) : 0 ≤ growthOmissionPrefactor C K c α :=
  mul_nonneg (by positivity) (omittedAnchorTailConstant_nonneg zero_le_one _ _ _ _)

theorem growthOmissionExponent_pos {c : ℝ} (hc : 0 < c) (α : ℝ) :
    0 < growthOmissionExponent c α := by
  unfold growthOmissionExponent
  positivity

/-- **The rate is linear in the number of labels**: `v(μ) = v(1) μ + 1`, up to the `1`. -/
theorem channelOmissionRate_eq (C K μ c α : ℝ) :
    channelOmissionRate C K μ c α = μ * channelEventRowConstant C K 1 c α + 1 := by
  unfold channelOmissionRate channelEventRowConstant graphChannelRowConstant
  ring

open Classical in
/-- **Omission of distant channels whose number grows with the distance.** The effects `k_i`,
`0 ≤ k_i ≤ 1`, anchored at `a_i`, have localization tails `C e^{-c l^α}`, `0 < α ≤ 1`, on a graph
with `|ball(x, l)| ≤ K (l + 1)²`. Every site carries at most `μ` retained labels, and at most
`ν e^{δ d(x, s)^α}` labels for every `s ∈ S`, `δ = min (c / 2) (c / (4 · 2^α)) / 2`. The omitted
labels are farther than `r` from `S`. Then the expected norm of the difference of the full and the
retained word is at most `A ν T |S| ‖B‖ e^{v(μ) T - γ r^α}`, with
`A = ManyBody.growthOmissionPrefactor`, `v = ManyBody.channelOmissionRate`, linear in `μ`, and
`γ = ManyBody.growthOmissionExponent`. -/
theorem graph_channelWordOmissionDefect_le_of_growth
    {C K μ ν c α : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∀ (ι κ Aux : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
      [Fintype Aux] [DecidableEq Aux] (q : ℕ) [NeZero q]
      (G : SimpleGraph ι) (a : κ → ι) (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ 1) →
      (∀ i, k i ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
          (componentFinset G (a i))) →
      (∀ x l, ((ManyBody.graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2) →
      ∀ (P : κ → Prop) [DecidablePred P],
      (∀ x, ((Finset.univ.filter fun i : {i // P i} => a i = x).card : ℝ) ≤ μ) →
      ∀ (N : ℕ), (∀ i, Finset.univ.sup (G.dist (a i)) ≤ N) →
      (∀ i l, l ≤ N → ‖k i - ManyBody.regionExpectation (ManyBody.graphBall G (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ (S : Finset ι),
        (∀ x, ∀ s ∈ S, G.Reachable x s → ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤
          ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 * (G.dist x s : ℝ) ^ α)) →
        ∀ (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ),
        (∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
          ManyBody.supportedOperators (fun _ ↦ Fin q) S) →
        ∀ (r : ℝ), 0 ≤ r →
          (∀ i, ¬ P i → ∀ s ∈ S, ENNReal.ofReal r < (G.edist (a i) s : ℝ≥0∞)) →
          ∀ T : ℝ≥0,
            Integrable (fun w : PoissonWord.Word κ =>
              channelWordOmissionDefect k P (List.ofFn w.2) B) (PoissonWord.measure κ T) ∧
            (∫ w : PoissonWord.Word κ,
              channelWordOmissionDefect k P (List.ofFn w.2) B ∂PoissonWord.measure κ T) ≤
              growthOmissionPrefactor C K c α * ν * T * S.card * ‖B‖ *
                Real.exp (channelOmissionRate C K μ c α * T -
                  growthOmissionExponent c α * r ^ α) := by
  have hv : 0 ≤ channelEventRowConstant C K μ c α := channelEventRowConstant_nonneg hμ C K c α
  have hβ : 0 < c / (4 * (2 : ℝ) ^ α) := by positivity
  have htail := sum_omitted_graphBall_exponentialDistanceProfile_le_of_growth
    hK hν (half_pos hc) hβ hα hα₁
  unfold growthOmissionPrefactor channelOmissionRate growthOmissionExponent
  set v := channelEventRowConstant C K μ c α
  set L₀ := omittedAnchorTailConstant K 1 (c / 2 / 2) (c / (4 * (2 : ℝ) ^ α) / 2) α
  set γ := min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 4
  set A₀ := 2 + 8 * Real.sqrt C * Real.exp (c / 2)
  have hA₀ : 0 ≤ A₀ := by positivity
  have hL₀ : 0 ≤ L₀ := omittedAnchorTailConstant_nonneg zero_le_one _ _ _ _
  set L := ν * L₀ with hLdef
  have hL : 0 ≤ L := mul_nonneg hν hL₀
  intro ι κ Aux _ _ _ _ _ q _ G a k hk₀ hk₁ hk hball P _ hfiber N hN hε
    S hgrow B hB r hr hfar T
  classical
  let := ManyBody.graphPseudoEMetricSpace G
  let a' (i : {i // P i}) := a i
  let k' (i : {i // P i}) := k i
  have hfiber' (x : ι) :
      ((Finset.univ.filter fun i : {i // P i} => a' i = x).card : ℝ) ≤ μ := hfiber x
  let W (u : PoissonWord.Word {i // P i}) := spectatorRootChannelWord k' (List.ofFn u.2) B
  let d (u : PoissonWord.Word {i // P i}) (z : ι) := siteOscillation q z (W u)
  let F (u : PoissonWord.Word {i // P i}) (i : κ) :=
    ‖spectatorRootChannel (k i) (W u) - W u‖
  let p (z : ι) := Metric.exponentialDistanceProfile (S : Set ι)
    (c / (4 * (2 : ℝ) ^ α)) α z
  let E := Finset.univ.filter fun i => ¬ P i
  have hgrowth (t : ℝ≥0) (z : ι) :=
    integrable_and_integral_siteOscillation_le_of_graph_kernel G k'
      (graphChannelEventKernel G a' (2 * (2 + 8 * Real.sqrt C * Real.exp (c / 2))) (c / 2) α N)
      (by positivity) hα hα₁ hv
      (graphChannelEventKernel_nonneg G a' (by positivity) (c / 2) α N)
      (sum_siteOscillation_spectatorRootChannel_sub_le_graphChannelEventKernel G a' k'
        (fun i ↦ hk₀ i) (fun i ↦ hk₁ i) (fun i ↦ hk i) hC hc hα hα₁
        N (fun i ↦ hN i) (fun i ↦ hε i))
      (graphChannelEventKernel_eq_zero_of_not_reachable G a' _ _ _ _)
      (sum_graphChannelEventKernel_mul_exp_le_channelEventRowConstant hK hμ hc hα G a'
        hball hfiber' N) S B hB t z
  have hdint (t : ℝ≥0) (z : ι) : Integrable (fun u => d u z)
      (PoissonWord.measure {i // P i} t) := (hgrowth t z).1
  have hdbound (t : ℝ≥0) (z : ι) :
      (∫ u, d u z ∂PoissonWord.measure {i // P i} t) ≤
        Real.exp (v * t) * (2 * ‖B‖) * p z := (hgrowth t z).2.1
  have hevent (t : ℝ≥0) (i : κ) :
      (∫ u, F u i ∂PoissonWord.measure {i // P i} t) ≤
        A₀ * (Real.exp (v * t) * (2 * ‖B‖)) *
          ∑ l ∈ Finset.range (N + 1), Real.exp (-(c / 2) * (l : ℝ) ^ α) *
            ∑ z ∈ ManyBody.graphBall G (a i) l, p z := by
    let w (l : ℕ) := A₀ * Real.exp (-(c / 2 * (l : ℝ) ^ α))
    have hint (l : ℕ) : Integrable (fun u => w l *
        ∑ z ∈ ManyBody.graphBall G (a i) l, d u z) (PoissonWord.measure {i // P i} t) :=
      (integrable_finsetSum _ fun z _ => hdint t z).const_mul (w l)
    calc
      _ ≤ ∫ u, ∑ l ∈ Finset.range (N + 1), w l *
          ∑ z ∈ ManyBody.graphBall G (a i) l, d u z ∂PoissonWord.measure {i // P i} t := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _)
          (integrable_finsetSum _ fun l _ => hint l)
        apply Filter.Eventually.of_forall
        intro u
        exact norm_spectatorRootChannel_sub_self_le_exp_of_component_support
          G (a i) (hk₀ i) (hk₁ i) (hk i) hC hc hα hα₁ N (hN i) (hε i) (W u)
      _ = ∑ l ∈ Finset.range (N + 1), w l *
          ∑ z ∈ ManyBody.graphBall G (a i) l,
            ∫ u, d u z ∂PoissonWord.measure {i // P i} t := by
        rw [integral_finsetSum _ fun l _ => hint l]
        apply Finset.sum_congr rfl
        intro l _
        rw [integral_const_mul, integral_finsetSum _ fun z _ => hdint t z]
      _ ≤ ∑ l ∈ Finset.range (N + 1), w l *
          ∑ z ∈ ManyBody.graphBall G (a i) l, Real.exp (v * t) * (2 * ‖B‖) * p z := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => hdbound t z) (by dsimp [w]; positivity)
      _ = _ := by
        simp only [w, Finset.mul_sum, neg_mul]
        refine Finset.sum_congr₂ fun l _ z _ ↦ ?_
        ring
  have hspatial : (∑ i ∈ E, ∑ l ∈ Finset.range (N + 1),
      Real.exp (-(c / 2) * (l : ℝ) ^ α) * ∑ z ∈ ManyBody.graphBall G (a i) l, p z) ≤
      L * S.card * Real.exp (-γ * r ^ α) :=
    htail ι κ G a hball E S hgrow N r hr
      (fun i hi => hfar i (Finset.mem_filter.mp hi).2)
  have hsum (s : ℝ) (hs : s ∈ Set.Ioc 0 (T : ℝ)) :
      (∑ i ∈ E, ∫ u, F u i ∂PoissonWord.measure {i // P i} (Real.toNNReal s)) ≤
        (2 * A₀ * L) * S.card * ‖B‖ * Real.exp ((v + 1) * T - γ * r ^ α) := by
    have hexp : Real.exp (v * (Real.toNNReal s : ℝ)) ≤ Real.exp ((v + 1) * T) := by
      rw [Real.toNNReal_of_nonneg hs.1.le]
      have hT : (0 : ℝ) ≤ T := T.coe_nonneg
      refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hs.2 hv).trans ?_)
      rw [add_mul, one_mul]
      linarith
    calc
      _ ≤ ∑ i ∈ E, A₀ * (Real.exp (v * (Real.toNNReal s : ℝ)) * (2 * ‖B‖)) *
          ∑ l ∈ Finset.range (N + 1), Real.exp (-(c / 2) * (l : ℝ) ^ α) *
            ∑ z ∈ ManyBody.graphBall G (a i) l, p z := Finset.sum_le_sum fun i _ => hevent _ i
      _ = A₀ * (Real.exp (v * (Real.toNNReal s : ℝ)) * (2 * ‖B‖)) *
          ∑ i ∈ E, ∑ l ∈ Finset.range (N + 1), Real.exp (-(c / 2) * (l : ℝ) ^ α) *
            ∑ z ∈ ManyBody.graphBall G (a i) l, p z := (Finset.mul_sum _ _ _).symm
      _ ≤ A₀ * (Real.exp (v * (Real.toNNReal s : ℝ)) * (2 * ‖B‖)) *
          (L * S.card * Real.exp (-γ * r ^ α)) :=
        mul_le_mul_of_nonneg_left hspatial (by positivity)
      _ ≤ A₀ * (Real.exp ((v + 1) * T) * (2 * ‖B‖)) *
          (L * S.card * Real.exp (-γ * r ^ α)) := by gcongr
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
  obtain ⟨hi, htime⟩ := integrable_and_integral_channelWordOmissionDefect_le k hk₀ hk₁ P B T
  refine ⟨hi, htime.trans ?_⟩
  change (∫ s : ℝ in Set.Ioc 0 (T : ℝ),
    ∑ i ∈ E, ∫ u, F u i ∂PoissonWord.measure {i // P i} (Real.toNNReal s)) ≤ _
  calc
    _ ≤ ∫ _s : ℝ in Set.Ioc 0 (T : ℝ),
        (2 * A₀ * L) * S.card * ‖B‖ * Real.exp ((v + 1) * T - γ * r ^ α) :=
      setIntegral_mono_of_nonneg
        (fun s _ => Finset.sum_nonneg fun i _ => integral_nonneg fun u => norm_nonneg _)
        hsum (integrable_const _)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul, hLdef]
      ring

section Domain

variable {C μ ν c α : ℝ}

/-- **Omission of distant channels on a finite domain of `ℤ²`, with a number of labels that grows
with the distance.** The channels with an anchor within the distance `r` of `S` are retained. Every
site within this distance carries at most `μ` labels, and every site `x` at most
`ν e^{δ d(x, s)^α}` labels, for every `s ∈ S`. The size of the domain does not enter. -/
theorem domain_channelWordOmissionDefect_le_of_growth (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∀ {q : ℕ} [NeZero q] (Λ : Finset (ℤ × ℤ)) (κ : Type*) [Fintype κ]
      (a : κ → ↥Λ) (k : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ 1) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ (S : Finset ↥Λ) (r : ℕ),
      (∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S r,
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ) →
      (∀ x, ∀ s ∈ S, (planeDomainGraph Λ).Reachable x s →
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤
          ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
            ((planeDomainGraph Λ).dist x s : ℝ) ^ α)) →
      ∀ (Aux : Type*) [Fintype Aux] [DecidableEq Aux]
        (B : Matrix ((↥Λ → Fin q) × Aux) ((↥Λ → Fin q) × Aux) ℂ),
        (∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
          supportedOperators (fun _ ↦ Fin q) S) →
          ∀ t : ℝ≥0,
            let P := fun i : κ => a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
            Integrable (fun w : PoissonWord.Word κ =>
              channelWordOmissionDefect k P (List.ofFn w.2) B) (PoissonWord.measure κ t) ∧
            (∫ w : PoissonWord.Word κ,
              channelWordOmissionDefect k P (List.ofFn w.2) B ∂PoissonWord.measure κ t) ≤
              growthOmissionPrefactor C 2 c α * ν * t * S.card * ‖B‖ *
                Real.exp (channelOmissionRate C 2 μ c α * t -
                  growthOmissionExponent c α * (r : ℝ) ^ α) := by
  intro q _ Λ κ _ a k hk₀ hk₁ htail S r hμx hgrow Aux _ _ B hB t P
  classical
  let N := Finset.univ.sup fun i : κ => Finset.univ.sup ((planeDomainGraph Λ).dist (a i))
  have hN (i : κ) : Finset.univ.sup ((planeDomainGraph Λ).dist (a i)) ≤ N :=
    Finset.le_sup (f := fun j => Finset.univ.sup ((planeDomainGraph Λ).dist (a j)))
      (Finset.mem_univ i)
  have hfiber (x : ↥Λ) :
      ((Finset.univ.filter fun i : {i // P i} => a i = x).card : ℝ) ≤ μ := by
    by_cases hx : x ∈ graphNeighborhood (planeDomainGraph Λ) S r
    · exact (Nat.cast_le.2 (card_anchor_fiber_subtype_le a P x)).trans (hμx x hx)
    · have h0 : (Finset.univ.filter fun i : {i // P i} => a i = x) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ hi ↦ hx (hi ▸ i.property)
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact hμ
  exact graph_channelWordOmissionDefect_le_of_growth hC zero_le_two hμ hν hc hα hα₁ ↥Λ κ Aux q
    (planeDomainGraph Λ) a k hk₀ hk₁
    (fun i => mem_supportedOperators_component_of_forall_tail (planeDomainGraph Λ) (a i)
      hc hα (htail i))
    card_graphBall_planeDomainGraph_le P hfiber N hN (fun i l _ => htail i l) S hgrow B hB
    (r : ℝ) (Nat.cast_nonneg r) (fun i hi s hs => by
      rw [ENNReal.ofReal_natCast, SimpleGraph.edist_comm]
      exact_mod_cast lt_edist_of_notMem_graphNeighborhood
        (G := planeDomainGraph Λ) (S := S) (l := r) hi hs) t

/-- The Euclidean norm of a product vector. -/
private theorem norm_toLp_prod {n m : Type*} [Fintype n] [Fintype m] (Ω : n → ℂ) (ξ : m → ℂ) :
    ‖WithLp.toLp 2 (fun p : n × m => Ω p.1 * ξ p.2)‖ = ‖WithLp.toLp 2 Ω‖ * ‖WithLp.toLp 2 ξ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  simp [mul_pow]

/-- **Omission of distant events from the products of the roots `(1 - k_i)^{1/2}`** on a common zero
vector `Ω` of the constraints, with a number of constraints that grows with the distance from `S`.
The version of `ManyBody.domainConstraintWord_omission` for the hypotheses of
`ManyBody.domain_channelWordOmissionDefect_le_of_growth`. -/
theorem domainConstraintWord_omission_of_growth (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∀ {q : ℕ} [NeZero q] (Λ : Finset (ℤ × ℤ)) (κ : Type*) [Fintype κ]
      (a : κ → ↥Λ) (k : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ 1) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ (S : Finset ↥Λ) (r : ℕ),
      (∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S r,
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ) →
      (∀ x, ∀ s ∈ S, (planeDomainGraph Λ).Reachable x s →
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤
          ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
            ((planeDomainGraph Λ).dist x s : ℝ) ^ α)) →
      ∀ (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → (∀ i, k i *ᵥ WithLp.ofLp Ω = 0) →
      ∀ (Aux : Type*) [Fintype Aux] [DecidableEq Aux]
        (B : Matrix ((↥Λ → Fin q) × Aux) ((↥Λ → Fin q) × Aux) ℂ),
        (∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
          supportedOperators (fun _ ↦ Fin q) S) →
        ∀ (ξ : Aux → ℂ), ‖WithLp.toLp 2 ξ‖ = 1 → ∀ t : ℝ≥0,
          let P := fun i : κ => a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
          let D := fun u : List κ =>
            ((u.reverse.map fun i => CFC.sqrt (1 - k i)).prod ⊗ₖ (1 : Matrix Aux Aux ℂ)) *ᵥ
              (B *ᵥ fun x => WithLp.ofLp Ω x.1 * ξ x.2)
          let F := fun w : PoissonWord.Word κ =>
            ‖WithLp.toLp 2 (D (List.ofFn w.2) -
              D ((List.ofFn w.2).filter fun i => decide (P i)))‖
          Integrable F (PoissonWord.measure κ t) ∧
          (∫ w, F w ∂PoissonWord.measure κ t) ≤
            growthOmissionPrefactor C 2 c α * ν * t * S.card * ‖B‖ *
              Real.exp (channelOmissionRate C 2 μ c α * t -
                growthOmissionExponent c α * (r : ℝ) ^ α) := by
  intro q _ Λ κ _ a k hk₀ hk₁ htail S r hμx hgrow Ω hΩ hkΩ Aux _ _ B hB ξ hξ t P Dw F
  classical
  obtain ⟨hint, hle⟩ := domain_channelWordOmissionDefect_le_of_growth hC hμ hν hc hα hα₁ Λ κ a k
    hk₀ hk₁ htail S r hμx hgrow Aux B hB t
  have hunit : ‖WithLp.toLp 2 (fun x : (↥Λ → Fin q) × Aux =>
      WithLp.ofLp Ω x.1 * ξ x.2)‖ = 1 := by
    rw [norm_toLp_prod, hξ, mul_one]
    exact hΩ
  have hpt (w : PoissonWord.Word κ) :
      F w ≤ channelWordOmissionDefect k P (List.ofFn w.2) B := by
    have := norm_rootProduct_sub_le_channelWord_sub k hk₀ hk₁ hkΩ
      (List.ofFn w.2) ((List.ofFn w.2).filter fun i => decide (P i)) ξ B
    rwa [hunit, mul_one] at this
  have hFint : Integrable F (PoissonWord.measure κ t) :=
    hint.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt w)
  exact ⟨hFint, (integral_mono hFint hint hpt).trans hle⟩

/-- **Omission of distant events from the products of the roots `(1 - k_i)^{1/2}`** on a common zero
vector `Ω` of the constraints, on a finite graph with `|ball(x, l)| ≤ K (l + 1)²`. The version of
`ManyBody.graph_channelWordOmissionDefect_le_of_growth` for the vector `Ω`: the labels are an
arbitrary finite type with anchors `a_i`, and the omitted ones are farther than `r` from `S`. -/
theorem graphConstraintWord_omission_of_growth (hC : 0 ≤ C) {K : ℝ} (hK : 0 ≤ K) (hμ : 0 ≤ μ)
    (hν : 0 ≤ ν) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∀ (ι κ Aux : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
      [Fintype Aux] [DecidableEq Aux] (q : ℕ) [NeZero q]
      (G : SimpleGraph ι) (a : κ → ι) (k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ 1) →
      (∀ x l, ((graphBall G x l).card : ℝ) ≤ K * ((l : ℝ) + 1) ^ 2) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ (P : κ → Prop) [DecidablePred P],
      (∀ x, ((Finset.univ.filter fun i : {i // P i} => a i = x).card : ℝ) ≤ μ) →
      ∀ (S : Finset ι),
      (∀ x, ∀ s ∈ S, G.Reachable x s → ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤
        ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 * (G.dist x s : ℝ) ^ α)) →
      ∀ (r : ℝ), 0 ≤ r →
      (∀ i, ¬ P i → ∀ s ∈ S, ENNReal.ofReal r < (G.edist (a i) s : ℝ≥0∞)) →
      ∀ (Ω : EuclideanSpace ℂ (ι → Fin q)), ‖Ω‖ = 1 → (∀ i, k i *ᵥ WithLp.ofLp Ω = 0) →
      ∀ (B : Matrix ((ι → Fin q) × Aux) ((ι → Fin q) × Aux) ℂ),
        (∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
          supportedOperators (fun _ ↦ Fin q) S) →
        ∀ (ξ : Aux → ℂ), ‖WithLp.toLp 2 ξ‖ = 1 → ∀ t : ℝ≥0,
          let D := fun u : List κ =>
            ((u.reverse.map fun i => CFC.sqrt (1 - k i)).prod ⊗ₖ (1 : Matrix Aux Aux ℂ)) *ᵥ
              (B *ᵥ fun x => WithLp.ofLp Ω x.1 * ξ x.2)
          let F := fun w : PoissonWord.Word κ =>
            ‖WithLp.toLp 2 (D (List.ofFn w.2) -
              D ((List.ofFn w.2).filter fun i => decide (P i)))‖
          Integrable F (PoissonWord.measure κ t) ∧
          (∫ w, F w ∂PoissonWord.measure κ t) ≤
            growthOmissionPrefactor C K c α * ν * t * S.card * ‖B‖ *
              Real.exp (channelOmissionRate C K μ c α * t -
                growthOmissionExponent c α * r ^ α) := by
  classical
  intro ι κ Aux _ _ _ _ _ q _ G a k hk₀ hk₁ hball htail P _ hfiber S hgrow r hr hfar Ω hΩ hkΩ B hB ξ
    hξ t Dw F
  obtain ⟨hint, hle⟩ := graph_channelWordOmissionDefect_le_of_growth hC hK hμ hν hc hα hα₁ ι κ Aux q
    G a k hk₀ hk₁
    (fun i => mem_supportedOperators_component_of_forall_tail G (a i) hc hα (htail i))
    hball P hfiber (Finset.univ.sup fun i => Finset.univ.sup (G.dist (a i)))
    (fun i => Finset.le_sup (f := fun i => Finset.univ.sup (G.dist (a i))) (Finset.mem_univ i))
    (fun i l _ => htail i l) S hgrow B hB r hr hfar t
  have hunit : ‖WithLp.toLp 2 (fun x : (ι → Fin q) × Aux =>
      WithLp.ofLp Ω x.1 * ξ x.2)‖ = 1 := by
    rw [norm_toLp_prod, hξ, mul_one]
    exact hΩ
  have hpt (w : PoissonWord.Word κ) :
      F w ≤ channelWordOmissionDefect k P (List.ofFn w.2) B := by
    have := norm_rootProduct_sub_le_channelWord_sub k hk₀ hk₁ hkΩ
      (List.ofFn w.2) ((List.ofFn w.2).filter fun i => decide (P i)) ξ B
    rwa [hunit, mul_one] at this
  have hFint : Integrable F (PoissonWord.measure κ t) :=
    hint.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt w)
  exact ⟨hFint, (integral_mono hFint hint hpt).trans hle⟩

/-- **The radius for a running time `t_*`**: if `r^α ≥ (2/γ) (μ v₁ + 1) t_*`, with the rate
`μ v₁ + 1 = ManyBody.channelOmissionRate`, linear in the number `μ` of retained labels at a site,
the exponential in the bounds above is at most `e^{-γ r^α / 2}` for all times `t ≤ t_*`. For
`μ = O((log (n + r))²)` the condition holds for `r^α` of the order `t_* (log n)²`, up to logarithms
of `t_*`. -/
theorem exp_channelOmissionRate_le (hμ : 0 ≤ μ) (hc : 0 < c) {K r t t₀ : ℝ} (ht : t ≤ t₀)
    (hr : 2 / growthOmissionExponent c α * ((μ * channelEventRowConstant C K 1 c α + 1) * t₀) ≤
      r ^ α) :
    Real.exp (channelOmissionRate C K μ c α * t - growthOmissionExponent c α * r ^ α) ≤
      Real.exp (-(growthOmissionExponent c α / 2) * r ^ α) := by
  have hγ := growthOmissionExponent_pos hc α
  have hv := channelOmissionRate_pos hμ C K c α
  rw [← channelOmissionRate_eq, div_mul_eq_mul_div, div_le_iff₀ hγ] at hr
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left ht hv.le]

/-- **A number of labels that grows as the square of a logarithm** satisfies the hypothesis on the
growth, for every `δ > 0` and `0 < α ≤ 1`:
`(log (n + ρ))² ≤ 2 ((log n)² + (4 / α²) (1 + 1 / δ)) e^{δ ρ^α}` for `n ≥ 1` and `ρ ≥ 0`. -/
theorem sq_log_add_le {n ρ δ α : ℝ} (hn : 1 ≤ n) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hα : 0 < α)
    (hα₁ : α ≤ 1) : Real.log (n + ρ) ^ 2 ≤
      2 * (Real.log n ^ 2 + 4 / α ^ 2 * (1 + 1 / δ)) * Real.exp (δ * ρ ^ α) := by
  have h0 : 0 ≤ Real.log (n + ρ) := Real.log_nonneg (by linarith)
  have h1 : Real.log (n + ρ) ≤ Real.log n + Real.log (1 + ρ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
  have h3 : Real.log (1 + ρ) ≤ (1 + ρ) ^ (α / 2) / (α / 2) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have hx : 0 ≤ ρ ^ α := Real.rpow_nonneg hρ α
  have hexp : 1 + δ * ρ ^ α ≤ Real.exp (δ * ρ ^ α) := by linarith [Real.add_one_le_exp (δ * ρ ^ α)]
  have h4 : Real.log (1 + ρ) ^ 2 ≤ 4 / α ^ 2 * (1 + ρ ^ α) := by
    calc _ ≤ ((1 + ρ) ^ (α / 2) / (α / 2)) ^ 2 := by gcongr
      _ = 4 / α ^ 2 * (1 + ρ) ^ α := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
          ring
      _ ≤ 4 / α ^ 2 * (1 + ρ ^ α) := by
          have := Real.rpow_add_le_add_rpow (p := α) zero_le_one hρ hα.le hα₁
          rw [Real.one_rpow] at this
          gcongr
  have h5 : 1 + ρ ^ α ≤ (1 + 1 / δ) * Real.exp (δ * ρ ^ α) := by
    have e : (1 + 1 / δ) * (1 + δ * ρ ^ α) = 1 + ρ ^ α + (1 / δ + δ * ρ ^ α) := by
      field_simp
      ring
    have h6 : (1 + 1 / δ) * (1 + δ * ρ ^ α) ≤ (1 + 1 / δ) * Real.exp (δ * ρ ^ α) := by gcongr
    have h7 : 0 ≤ 1 / δ + δ * ρ ^ α := by positivity
    linarith
  have h8 : Real.log (1 + ρ) ^ 2 ≤ 4 / α ^ 2 * (1 + 1 / δ) * Real.exp (δ * ρ ^ α) := by
    refine h4.trans ?_
    rw [mul_assoc]
    gcongr
  have h9 : 1 ≤ Real.exp (δ * ρ ^ α) := Real.one_le_exp (by positivity)
  have h10 : Real.log n ^ 2 ≤ Real.log n ^ 2 * Real.exp (δ * ρ ^ α) :=
    le_mul_of_one_le_right (sq_nonneg _) h9
  calc _ ≤ (Real.log n + Real.log (1 + ρ)) ^ 2 := by gcongr
    _ ≤ 2 * (Real.log n ^ 2 + Real.log (1 + ρ) ^ 2) := by
        nlinarith [sq_nonneg (Real.log n - Real.log (1 + ρ))]
    _ ≤ _ := by nlinarith

end Domain

end ManyBody
