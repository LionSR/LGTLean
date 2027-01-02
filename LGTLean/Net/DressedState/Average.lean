/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DressedState.Shells
import LGTLean.Net.SpectralFlow.Generator

/-!
# Averages of the evolution over the time

Let `w` be a weight and `τ` a time on a measure space, such that all moments
`∫ |w| (1 + |τ|) ^ k` are finite. The average of the evolution of `X` with `H` is
`∫ w • τ^H_τ(X)` (`ManyBody.DressedState.average`).

* `ManyBody.DressedState.IsLocSum.average`, `ManyBody.DressedState.IsLocAt.average`: **if `H` has
  shells (`ManyBody.DressedState.HasShells`), then the average of a local sum is a local sum, and
  the average of an operator localized at a site is localized at this site.** The bounds are linear
  in those of the operator, with a loss of `m + 2` powers.
* `ManyBody.DressedState.IsLocSum.flow`, `ManyBody.DressedState.IsLocSum.generator`,
  `ManyBody.DressedState.IsLocSum.integral_flow`: this holds for the evolution at a fixed time, for
  the generator of the spectral flow, and for weighted integrals over the unit interval.

The constants do not depend on the number of the sites.
-/

open Filter Finset LGT.PeriodicAverage MeasureTheory SpectralFilter

noncomputable section

namespace ManyBody.DressedState

open SpectralFlow

variable {V A : Type*} [Fintype V] [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {D : ℝ} {m : ℕ}
  {g : Geometry V D m} {β : ℕ → ℝ} {H X : A} {x : V}

/-! ### One shell after the other -/

/-- **A map that is computed shell after shell** maps pieces to pieces. -/
theorem IsPieces.map {Y : ℕ → A} (hY : IsPieces 𝔄 g x β Y) (n : ℕ) {Ψ : ℕ → A → A} {c₀ : ℝ}
    {c : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ k, 0 ≤ c k)
    (hsa : ∀ R X, IsSelfAdjoint X → IsSelfAdjoint (Ψ R X))
    (hmem : ∀ R X, X ∈ 𝔄.region (g.ball x R) → Ψ R X ∈ 𝔄.region (g.ball x R))
    (hn : ∀ R X, ‖Ψ R X‖ ≤ c₀ * ‖X‖)
    (hsh : ∀ (r R k : ℕ) (X : A), r ≤ R → X ∈ 𝔄.region (g.ball x r) →
      ‖Ψ (R + 1) X - Ψ R X‖ ≤ ‖X‖ * c k * (1 + r) ^ m * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹) :
    ∃ Z : ℕ → A, IsPieces 𝔄 g x (fun k ↦ (c₀ + 2 ^ (k + 1) * c k) * β (k + m + 2)) Z ∧
      ∀ N, n ≤ N → ∑ R ∈ range (N + 1), Z R = ∑ r ∈ range n, Ψ N (Y r) := by
  let z : ℕ → ℕ → A := fun r R ↦
    if r = R then Ψ R (Y r) else if r < R then Ψ R (Y r) - Ψ (R - 1) (Y r) else 0
  have hz : ∀ r N, r ≤ N → ∑ R ∈ range (N + 1), z r R = Ψ N (Y r) := by
    intro r N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [sum_range_succ, sum_eq_zero fun R hR ↦ ?_, zero_add]
      · simp [z]
      · have := mem_range.1 hR
        simp only [z]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    | succ N hN ih =>
      rw [sum_range_succ, ih]
      simp only [z]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
      abel
  refine ⟨fun R ↦ ∑ r ∈ range n, z r R, ⟨fun R ↦ ?_, fun R ↦ ?_, fun k R ↦ ?_⟩, fun N hN ↦ ?_⟩
  · refine isSelfAdjoint_sum _ fun r _ ↦ ?_
    simp only [z]
    split_ifs
    exacts [hsa _ _ (hY.selfAdjoint r),
      (hsa _ _ (hY.selfAdjoint r)).sub (hsa _ _ (hY.selfAdjoint r)), IsSelfAdjoint.zero _]
  · refine sum_mem fun r _ ↦ ?_
    simp only [z]
    split_ifs with h1 h2
    · exact hmem _ _ (h1 ▸ hY.mem r)
    · exact sub_mem (hmem _ _ (𝔄.mem_region_of_subset (g.ball_mono x h2.le) (hY.mem r)))
        (𝔄.mem_region_of_subset (g.ball_mono x (Nat.sub_le R 1)) (hmem _ _
          (𝔄.mem_region_of_subset (g.ball_mono x (by omega)) (hY.mem r))))
    · exact zero_mem _
  · set B := β (k + m + 2) with hB
    have hB0 : 0 ≤ B := hY.nonneg _
    have h0 : ∀ r, ‖z r R‖ * (1 + (R : ℝ)) ^ k ≤
        (if r = R then c₀ * B else 0) + 2 ^ k * c k * B * ((1 + (r : ℝ)) ^ 2)⁻¹ := fun r ↦ by
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hck := hc k
      have h1 := hY.norm_le (k + m + 2) r
      simp only [z]
      split_ifs with h2 h3
      · subst h2
        have h3 : (1 + (r : ℝ)) ^ k ≤ (1 + (r : ℝ)) ^ (k + m + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc _ ≤ c₀ * ‖Y r‖ * (1 + (r : ℝ)) ^ (k + m + 2) := by
              have := hn r (Y r)
              gcongr
          _ = c₀ * (‖Y r‖ * (1 + (r : ℝ)) ^ (k + m + 2)) := by ring
          _ ≤ c₀ * B + 0 := by rw [add_zero]; gcongr
          _ ≤ _ := by gcongr; positivity
      · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
        rw [Nat.add_sub_cancel, zero_add]
        have h4 := hsh r R' k (Y r) (by omega) (hY.mem r)
        set i := R' - r with hi
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have h5 : (1 + ((R' + 1 : ℕ) : ℝ)) ^ k ≤
            2 ^ k * ((1 + (r : ℝ)) ^ k * (1 + (i : ℝ)) ^ k) := by
          rw [← mul_pow, ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have h6 : ((R' + 1 : ℕ) : ℝ) = r + i + 1 := by
            rw [show R' + 1 = r + i + 1 by omega]
            push_cast
            ring
          rw [h6]
          nlinarith [mul_nonneg hr0 hi0]
        calc _ ≤ ‖Y r‖ * c k * (1 + r) ^ m * ((1 + (i : ℝ)) ^ k)⁻¹ *
              (2 ^ k * ((1 + (r : ℝ)) ^ k * (1 + (i : ℝ)) ^ k)) := by gcongr
          _ = 2 ^ k * c k * (‖Y r‖ * (1 + (r : ℝ)) ^ (k + m + 2)) * ((1 + (r : ℝ)) ^ 2)⁻¹ := by
              simp only [pow_add]
              field_simp
          _ ≤ _ := by gcongr
      · rw [norm_zero, zero_mul]
        positivity
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun r _ ↦ h0 r).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have h1 : ∑ r ∈ range n, (if r = R then c₀ * B else 0) ≤ c₀ * B := by
      rw [sum_ite_eq']
      split_ifs
      exacts [le_rfl, by positivity]
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le n)
      (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two k) (hc k)) hB0)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [pow_succ]
    ring
  · rw [sum_comm]
    exact sum_congr rfl fun r hr ↦ hz r N ((mem_range.1 hr).le.trans hN)

/-! ### Averages -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w τ : Ω → ℝ} {I : Set ℝ} {M c : ℕ → ℝ}

/-- **The average of the evolution** with the weight `w` and the time `τ`. -/
def average (μ : Measure Ω) (w τ : Ω → ℝ) (H X : A) : A := ∫ ω, w ω • flow H (τ ω) X ∂μ

/-- The times are in `I`, and the moments of the weight are at most `M`. -/
structure IsAverage (μ : Measure Ω) (w τ : Ω → ℝ) (I : Set ℝ) (M : ℕ → ℝ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable w μ
  measurable : Measurable τ
  mem : ∀ ω, τ ω ∈ I
  integrable : ∀ k : ℕ, Integrable (fun ω ↦ |w ω| * (1 + |τ ω|) ^ k) μ
  moment_le : ∀ k : ℕ, ∫ ω, |w ω| * (1 + |τ ω|) ^ k ∂μ ≤ M k

namespace IsAverage

variable (h : IsAverage μ w τ I M)
include h

theorem nonneg (k : ℕ) : 0 ≤ M k :=
  (integral_nonneg fun ω ↦ by positivity).trans (h.moment_le k)

theorem integrable_flow (hH : IsSelfAdjoint H) (X : A) :
    Integrable (fun ω ↦ w ω • flow H (τ ω) X) μ := by
  refine ((h.integrable 0).mul_const ‖X‖).mono' (h.aestronglyMeasurable.smul
    ((continuous_flow H X).comp_aestronglyMeasurable
      h.measurable.aestronglyMeasurable)) (.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_flow_le X _ hH) (abs_nonneg _)

theorem average_sum (hH : IsSelfAdjoint H) {ι : Type*} (s : Finset ι) (F : ι → A) :
    average μ w τ H (∑ i ∈ s, F i) = ∑ i ∈ s, average μ w τ H (F i) := by
  unfold average
  rw [← integral_finsetSum s fun i _ ↦ h.integrable_flow hH (F i)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [flow, mul_sum, sum_mul, smul_sum]

omit h in
theorem average_selfAdjoint (hH : IsSelfAdjoint H) (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (average μ w τ H X) := by
  unfold IsSelfAdjoint average
  rw [← starL'_apply (R := ℝ), ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [starL'_apply, star_smul, star_trivial, star_flow _ _ hH, hX.star_eq]

omit [Fintype V] in
theorem average_mem [FiniteDimensional ℂ A] (hH : IsSelfAdjoint H) {S : Finset V}
    (h₁ : H ∈ 𝔄.region S) (h₂ : X ∈ 𝔄.region S) : average μ w τ H X ∈ 𝔄.region S := by
  have hS := (𝔄.region S).toSubmodule.isClosed_of_finiteDimensional
  let _ : CompleteSpace (𝔄.region S) := hS.completeSpace_coe
  have h3 : ∀ ω, w ω • flow H (τ ω) X ∈ 𝔄.region S := fun ω ↦ by
    rw [← Complex.coe_smul]
    exact Subalgebra.smul_mem _ (flow_mem _ hS h₁ h₂) _
  have hf := h.integrable_flow hH X
  have hg : Integrable (fun ω ↦ (⟨_, h3 ω⟩ : 𝔄.region S)) μ :=
    ⟨(Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hf.1, hf.2⟩
  have h4 := ((𝔄.region S).toSubmodule.subtypeL.restrictScalars ℝ).integral_comp_comm hg
  change average μ w τ H X = _ at h4
  rw [h4]
  exact Subtype.property _

theorem norm_average_le (hH : IsSelfAdjoint H) (X : A) : ‖average μ w τ H X‖ ≤ M 0 * ‖X‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.moment_le 0) (norm_nonneg X))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.integrable 0).mul_const ‖X‖) (.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_flow_le X _ hH) (abs_nonneg _)

/-- The difference of two averages. -/
theorem norm_average_sub_le {H' : A} (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H') {C : ℝ}
    {k : ℕ} (hC : 0 ≤ C) (hd : ∀ t ∈ I, ‖flow H t X - flow H' t X‖ ≤ C * (1 + |t|) ^ k) :
    ‖average μ w τ H X - average μ w τ H' X‖ ≤ C * M k := by
  unfold average
  rw [← integral_sub (h.integrable_flow hH X) (h.integrable_flow hH' X)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.moment_le k) hC)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.integrable k).const_mul C) (.of_forall fun ω ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hd _ (h.mem ω)) (abs_nonneg _)

end IsAverage

/-- The constants of an average. -/
def averageConst (c M : ℕ → ℝ) (k : ℕ) : ℝ := M 0 + 2 ^ (k + 1) * (c k * M k)

/-- The pieces of an average. -/
theorem IsPieces.average [FiniteDimensional ℂ A] {Y : ℕ → A} (hY : IsPieces 𝔄 g x β Y) (n : ℕ)
    (h : IsAverage μ w τ I M) (hc : ∀ k, 0 ≤ c k) {K : ℕ → A} (h1 : ∀ R, IsSelfAdjoint (K R))
    (h2 : ∀ R, K R ∈ 𝔄.region (g.ball x R))
    (h3 : ∀ (r R k : ℕ) (t : ℝ) (X : A), t ∈ I → r ≤ R → X ∈ 𝔄.region (g.ball x r) →
      ‖flow (K (R + 1)) t X - flow (K R) t X‖ ≤
        ‖X‖ * c k * (1 + r) ^ m * (1 + |t|) ^ k * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹) :
    ∃ Z : ℕ → A, IsPieces 𝔄 g x (fun k ↦ averageConst c M k * β (k + m + 2)) Z ∧
      ∀ N, n ≤ N → ∑ R ∈ range (N + 1), Z R =
        ∑ r ∈ range n, DressedState.average μ w τ (K N) (Y r) := by
  refine hY.map n (Ψ := fun R ↦ DressedState.average μ w τ (K R)) (h.nonneg 0)
    (fun k ↦ mul_nonneg (hc k) (h.nonneg k)) (fun R X ↦ IsAverage.average_selfAdjoint (h1 R))
    (fun R X ↦ h.average_mem (h1 R) (h2 R)) (fun R ↦ h.norm_average_le (h1 R))
    fun r R k X hr hX ↦ ?_
  have hck := hc k
  refine (h.norm_average_sub_le (h1 _) (h1 _) (k := k) (C := ‖X‖ * c k * (1 + r) ^ m *
    ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹) (by positivity) fun t ht ↦
      (h3 r R k t X ht hr hX).trans_eq (by ring)).trans_eq ?_
  ring

/-- **The average of a local sum is a local sum.** -/
theorem IsLocSum.average [FiniteDimensional ℂ A] (hX : IsLocSum 𝔄 g β X)
    (h : IsAverage μ w τ I M) (hc : ∀ k, 0 ≤ c k) (hH : HasShells 𝔄 g I c H) :
    IsLocSum 𝔄 g (fun k ↦ averageConst c M k * β (k + m + 2)) (average μ w τ H X) := by
  obtain ⟨Y, hY, hX⟩ := hX
  obtain ⟨n, hn⟩ := hX.exists
  obtain ⟨K, h1, h2, h3, h4⟩ := hH
  choose Z hZ h5 using fun x ↦ (hY x).average n h hc (h1 x) (h2 x) (h4 x)
  refine ⟨Z, hZ, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_all.2 h3)
  filter_upwards [eventually_ge_atTop (max N₀ n + 1)] with N hN
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · rw [hn]
    simp [DressedState.average, flow]
  have hHs : IsSelfAdjoint H := hN₀ N (by omega) x₀ ▸ h1 x₀ N
  rw [hn, h.average_sum hHs]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [h.average_sum hHs, h5 x N (by omega), hN₀ N (by omega) x]

/-- **The average of an operator localized at a site** is localized at this site. -/
theorem IsLocAt.average [FiniteDimensional ℂ A] (hX : IsLocAt 𝔄 g x β X)
    (h : IsAverage μ w τ I M) (hc : ∀ k, 0 ≤ c k) (hH : HasShells 𝔄 g I c H) :
    IsLocAt 𝔄 g x (fun k ↦ averageConst c M k * β (k + m + 2)) (average μ w τ H X) := by
  obtain ⟨Y, hY, hX⟩ := hX
  obtain ⟨n, hn⟩ := hX.exists
  obtain ⟨K, h1, h2, h3, h4⟩ := hH
  obtain ⟨Z, hZ, h5⟩ := hY.average n h hc (h1 x) (h2 x) (h4 x)
  refine ⟨Z, hZ, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h3 x)
  filter_upwards [eventually_ge_atTop (max N₀ n + 1)] with N hN
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hHs : IsSelfAdjoint H := hN₀ N (by omega) ▸ h1 x N
  rw [hn, h.average_sum hHs, h5 N (by omega), hN₀ N (by omega)]

/-! ### A fixed time -/

/-- The evolution at a fixed time as an average. -/
theorem isAverage_time {t : ℝ} (ht : t ∈ I) :
    IsAverage (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ t) I fun k ↦ (1 + |t|) ^ k where
  aestronglyMeasurable := aestronglyMeasurable_const
  measurable := measurable_const
  mem _ := ht
  integrable _ := integrable_const _
  moment_le k := by simp

theorem average_time (H X : A) (t : ℝ) :
    average (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ t) H X = flow H t X := by
  simp [average]

/-- **The evolution of a local sum is a local sum.** -/
theorem IsLocSum.flow [FiniteDimensional ℂ A] (hX : IsLocSum 𝔄 g β X) (hc : ∀ k, 0 ≤ c k)
    (hH : HasShells 𝔄 g I c H) {t : ℝ} (ht : t ∈ I) :
    IsLocSum 𝔄 g (fun k ↦ averageConst c (fun k ↦ (1 + |t|) ^ k) k * β (k + m + 2))
      (flow H t X) :=
  average_time H X t ▸ hX.average (isAverage_time ht) hc hH

/-- **The evolution of an operator localized at a site.** -/
theorem IsLocAt.flow [FiniteDimensional ℂ A] (hX : IsLocAt 𝔄 g x β X) (hc : ∀ k, 0 ≤ c k)
    (hH : HasShells 𝔄 g I c H) {t : ℝ} (ht : t ∈ I) :
    IsLocAt 𝔄 g x (fun k ↦ averageConst c (fun k ↦ (1 + |t|) ^ k) k * β (k + m + 2))
      (flow H t X) :=
  average_time H X t ▸ hX.average (isAverage_time ht) hc hH

/-! ### The unit interval -/

/-- A weight on the unit interval. -/
theorem isAverage_unit {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |w θ| ≤ 1)
    {a : ℝ} (ha : |a| ≤ 1) : IsAverage (volume.restrict (Set.Ioc 0 1)) w
      (fun θ ↦ a * max 0 (min θ 1)) (Set.Icc (-1) 1) fun k ↦ 2 ^ k := by
  have h1 : ∀ θ : ℝ, |a * max 0 (min θ 1)| ≤ 1 := fun θ ↦ by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans (abs_le.2 ⟨?_, ?_⟩)
    · linarith [le_max_left 0 (min θ 1)]
    · exact max_le zero_le_one (min_le_right _ _)
  have hcont : ∀ k : ℕ, Continuous fun θ ↦ |w θ| * (1 + |a * max 0 (min θ 1)|) ^ k := by
    intro k
    fun_prop
  have hint : ∀ k : ℕ, IntegrableOn (fun θ ↦ |w θ| * (1 + |a * max 0 (min θ 1)|) ^ k)
      (Set.Ioc 0 1) := fun k ↦ (hcont k).integrableOn_Ioc
  refine ⟨hw.aestronglyMeasurable, by fun_prop, fun θ ↦ abs_le.1 (h1 θ), hint, fun k ↦ ?_⟩
  refine (setIntegral_mono_on (hint k) (integrableOn_const (by simp)) measurableSet_Ioc
    (g := fun _ ↦ (2 : ℝ) ^ k) fun θ hθ ↦ ?_).trans ?_
  · calc _ ≤ 1 * (1 + 1 : ℝ) ^ k := by
          have h2 := hw1 θ ⟨hθ.1.le, hθ.2⟩
          have h3 := h1 θ
          gcongr
      _ = _ := by norm_num
  · simp

/-- **A weighted integral of the evolution over the unit interval.** -/
theorem IsLocSum.integral_flow [FiniteDimensional ℂ A] (hX : IsLocSum 𝔄 g β X)
    (hc : ∀ k, 0 ≤ c k) (hH : HasShells 𝔄 g (Set.Icc (-1) 1) c H) {w : ℝ → ℝ} (hw : Continuous w)
    (hw1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |w θ| ≤ 1) {a : ℝ} (ha : |a| ≤ 1) :
    IsLocSum 𝔄 g (fun k ↦ averageConst c (fun k ↦ 2 ^ k) k * β (k + m + 2))
      (∫ θ in (0 : ℝ)..1, w θ • LGT.PeriodicAverage.flow H (a * θ) X) := by
  convert hX.average (isAverage_unit hw hw1 ha) hc hH using 1
  rw [intervalIntegral.integral_of_le zero_le_one, DressedState.average]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
  rw [min_eq_left hθ.2, max_eq_right hθ.1.le]

/-! ### The generator of the spectral flow -/

/-- The moments of the weight of the generator. -/
def generatorMoment (p : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  ∫ t : ℝ, |balancedKernel p s t| * |t| * (1 + |t|) ^ k

theorem integrable_generatorMoment {p : ℕ} {s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) (k : ℕ) :
    Integrable fun t : ℝ ↦ |balancedKernel p s t| * |t| * (1 + |t|) ^ k := by
  have h1 : (fun t : ℝ ↦ |balancedKernel p s t| * |t| * (1 + |t|) ^ k) = fun t ↦
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (|balancedKernel p s t| * |t| ^ (j + 1)) := by
    funext t
    rw [add_comm (1 : ℝ), add_pow, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, pow_succ]
    ring
  rw [h1]
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_abs_balancedKernel_mul_pow hp hs (j + 1)).const_mul _

theorem isAverage_generator {p : ℕ} {s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    IsAverage ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
      (fun z ↦ balancedKernel p s z.1 * z.1) (fun z ↦ z.1 * max 0 (min z.2 1)) Set.univ
      (generatorMoment p s) := by
  have hcb := continuous_balancedKernel hp s
  have h1 : ∀ z : ℝ × ℝ, |z.1 * max 0 (min z.2 1)| ≤ |z.1| := fun z ↦ by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [le_max_left 0 (min z.2 1)]
    · exact max_le zero_le_one (min_le_right _ _)
  have h2 : ∀ k : ℕ, Integrable (fun z : ℝ × ℝ ↦
      |balancedKernel p s z.1| * |z.1| * (1 + |z.1|) ^ k * 1)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := fun k ↦
    (integrable_generatorMoment hp hs k).mul_prod (integrable_const (1 : ℝ))
  have h3 : ∀ (k : ℕ) (z : ℝ × ℝ), |balancedKernel p s z.1 * z.1| *
      (1 + |z.1 * max 0 (min z.2 1)|) ^ k ≤
        |balancedKernel p s z.1| * |z.1| * (1 + |z.1|) ^ k * 1 := fun k z ↦ by
    rw [abs_mul, mul_one]
    have := h1 z
    gcongr
  have h4 : ∀ k : ℕ, Integrable (fun z : ℝ × ℝ ↦ |balancedKernel p s z.1 * z.1| *
      (1 + |z.1 * max 0 (min z.2 1)|) ^ k)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := fun k ↦ by
    refine (h2 k).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun z ↦ ?_)
    · fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact h3 k z
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), by fun_prop, fun _ ↦ Set.mem_univ _, h4,
    fun k ↦ (integral_mono (h4 k) (h2 k) (h3 k)).trans_eq ?_⟩
  rw [integral_prod_mul (fun t : ℝ ↦ |balancedKernel p s t| * |t| * (1 + |t|) ^ k)
    fun _ : ℝ ↦ (1 : ℝ)]
  simp [generatorMoment]

/-- The generator of the spectral flow as an average. -/
theorem average_generator {p : ℕ} {s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H)
    (X : A) : average ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
      (fun z ↦ balancedKernel p s z.1 * z.1) (fun z ↦ z.1 * max 0 (min z.2 1)) H X =
        generator p s H X := by
  rw [average, integral_prod _ ((isAverage_generator hp hs).integrable_flow hH X), generator]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u ↦ flow H u X) t
  rw [mul_zero, mul_one] at h
  rw [SpectralFlow.primitive, ← h, smul_smul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
  rw [min_eq_left hθ.2, max_eq_right hθ.1.le]

end ManyBody.DressedState

end
