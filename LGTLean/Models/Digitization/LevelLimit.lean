/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LevelsUpper

/-!
# Convergence of min-max levels from sampling and interpolation

Let `q`, `N` be a quadratic form and a squared norm on functions on `X`, and `q m`, `N m` a sequence
of them on functions on `Y m`, for instance the vertices of finer and finer meshes. The min-max
levels converge (`LGT.Digitization.tendsto_minMax`) if

* there are linear sampling maps `R m` such that the bilinear forms of `R m φ`, `R m φ'` converge to
  those of `φ`, `φ'` for fixed `φ`, `φ'`;
* for large `m` there are linear maps `J` back that, on functions of bounded energy, lose
  almost no norm and gain almost no energy.
-/

open Set Filter Topology

noncomputable section

namespace LGT.Digitization

open Orbifold

/-- Linear maps respect linear combinations. -/
theorem map_combo {X Y ι : Type*} [Fintype ι] (R : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (c : ι → ℝ)
    (φ : ι → X → ℝ) : R (combo c φ) = combo c fun i ↦ R (φ i) := by
  have h : ∀ {Z : Type _} (ψ : ι → Z → ℝ), combo c ψ = ∑ i, c i • ψ i := fun ψ ↦ by
    funext z; simp [combo, Finset.sum_apply]
  have h' : combo c φ = ∑ i, c i • φ i := by funext z; simp [combo, Finset.sum_apply]
  rw [h', map_sum, h]
  simp only [map_smul]

/-- Quadratic expressions with converging coefficients converge uniformly on the unit sphere. -/
theorem eventually_abs_quadratic_sub_le {ι : Type*} [Fintype ι] {Q : ℕ → ι → ι → ℝ}
    {Q₀ : ι → ι → ℝ} (hQ : ∀ i j, Tendsto (fun m ↦ Q m i j) atTop (𝓝 (Q₀ i j))) {ω : ℝ}
    (hω : 0 < ω) : ∀ᶠ m in atTop, ∀ c ∈ unitCoeff ι,
      |(∑ i, ∑ j, c i * c j * Q m i j) - ∑ i, ∑ j, c i * c j * Q₀ i j| ≤ ω := by
  have h1 : Tendsto (fun m ↦ ∑ i, ∑ j, |Q m i j - Q₀ i j|) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m ↦ ∑ i, ∑ j, |Q m i j - Q₀ i j|) atTop
        (𝓝 (∑ i : ι, ∑ j : ι, |Q₀ i j - Q₀ i j|)) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        ((hQ i j).sub tendsto_const_nhds).abs
    simpa using h2
  filter_upwards [h1.eventually (gt_mem_nhds hω)] with m hm c hc
  refine le_trans ?_ hm.le
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  exact (mul_le_mul (abs_coeff_le hc i) (abs_coeff_le hc j) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

variable {X : Type*} {Y : ℕ → Type*}

/-- A quadratic form on functions with its bilinear form on the class `𝒜`. -/
structure IsQuadratic (𝒜 : Set (X → ℝ)) (q : (X → ℝ) → ℝ) (B : (X → ℝ) → (X → ℝ) → ℝ) :
    Prop where
  nonneg : ∀ φ, 0 ≤ q φ
  const_mul : ∀ (c : ℝ) φ, q (fun x ↦ c * φ x) = c ^ 2 * q φ
  combo : ∀ {k : ℕ} (c : Fin k → ℝ) (φ : Fin k → X → ℝ), (∀ i, φ i ∈ 𝒜) →
    q (Orbifold.combo c φ) = ∑ i, ∑ j, c i * c j * B (φ i) (φ j)

/-- **Convergence of all min-max levels** from sampling and interpolation. -/
theorem tendsto_minMax {𝒜 : Set (X → ℝ)} {q N : (X → ℝ) → ℝ} {Bq BN : (X → ℝ) → (X → ℝ) → ℝ}
    (hq : IsQuadratic 𝒜 q Bq) (hN : IsQuadratic 𝒜 N BN)
    {𝒜' : ∀ m, Set (Y m → ℝ)} {q' N' : ∀ m, (Y m → ℝ) → ℝ}
    {Bq' BN' : ∀ m, (Y m → ℝ) → (Y m → ℝ) → ℝ}
    (hq' : ∀ m, IsQuadratic (𝒜' m) (q' m) (Bq' m)) (hN' : ∀ m, IsQuadratic (𝒜' m) (N' m) (BN' m))
    (hcombo : ∀ m {k : ℕ} (c : Fin k → ℝ) (f : Fin k → Y m → ℝ), (∀ i, f i ∈ 𝒜' m) →
      combo c f ∈ 𝒜' m)
    (R : ∀ m, (X → ℝ) →ₗ[ℝ] (Y m → ℝ)) (hR : ∀ m, ∀ φ ∈ 𝒜, R m φ ∈ 𝒜' m)
    (hRq : ∀ φ ∈ 𝒜, ∀ φ' ∈ 𝒜, Tendsto (fun m ↦ Bq' m (R m φ) (R m φ')) atTop (𝓝 (Bq φ φ')))
    (hRN : ∀ φ ∈ 𝒜, ∀ φ' ∈ 𝒜, Tendsto (fun m ↦ BN' m (R m φ) (R m φ')) atTop (𝓝 (BN φ φ')))
    (hJ : ∀ ω Λ : ℝ, 0 < ω → 0 ≤ Λ → ∀ᶠ m in atTop, ∃ J : (Y m → ℝ) →ₗ[ℝ] (X → ℝ),
      ∀ f ∈ 𝒜' m, J f ∈ 𝒜 ∧ (q' m f ≤ Λ * N' m f →
        (1 - ω) * N' m f ≤ N (J f) ∧ q (J f) ≤ (1 + ω) * q' m f + ω * N' m f))
    {k : ℕ} (hne : ∃ e φ, IsTrial 𝒜 q N k e φ) :
    Tendsto (fun m ↦ minMax (𝒜' m) (q' m) (N' m) k) atTop (𝓝 (minMax 𝒜 q N k)) := by
  -- the upper bound
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∃ f,
      IsTrial (𝒜' m) (q' m) (N' m) k (minMax 𝒜 q N k + ε) f := by
    intro ε hε
    obtain ⟨e, φ, ⟨h1, h2, h3⟩, he⟩ := exists_isTrial_lt hne (half_pos hε)
    have hcont : Continuous fun c : Fin (k + 1) → ℝ ↦ N (combo c φ) := by
      simp only [hN.combo _ φ h1]
      fun_prop
    obtain ⟨c₀, hc₀, hmin⟩ := isCompact_unitCoeff.exists_isMinOn (nonempty_unitCoeff k)
      hcont.continuousOn
    set a := N (combo c₀ φ) with ha
    have ha0 : 0 < a := h2 c₀ (ne_zero_of_mem_unitCoeff hc₀)
    have he0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((hq.nonneg _).trans (h3 c₀)) ha0
    set ω := min (a / 2) (ε / 2 * a / (1 + e + ε / 2)) with hω
    have hω0 : 0 < ω := lt_min (by positivity) (by positivity)
    have hω1 : ω ≤ a / 2 := min_le_left _ _
    have hω2 : ω * (1 + e + ε / 2) ≤ ε / 2 * a := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    filter_upwards [eventually_abs_quadratic_sub_le
      (fun i j ↦ hRq (φ i) (h1 i) (φ j) (h1 j)) hω0, eventually_abs_quadratic_sub_le
      (fun i j ↦ hRN (φ i) (h1 i) (φ j) (h1 j)) hω0] with m hm1 hm2
    refine ⟨fun i ↦ R m (φ i), isTrial_of_unitCoeff (hN' m).const_mul (hq' m).const_mul
      (fun i ↦ hR m _ (h1 i)) fun c hc ↦ ?_⟩
    have e1 := hm1 c hc
    have e2 := hm2 c hc
    rw [← (hq' m).combo c _ fun i ↦ hR m _ (h1 i), ← hq.combo c φ h1] at e1
    rw [← (hN' m).combo c _ fun i ↦ hR m _ (h1 i), ← hN.combo c φ h1] at e2
    have e3 : a ≤ N (combo c φ) := hmin hc
    have e4 := (abs_le.1 e1).2
    have e5 := (abs_le.1 e2).1
    refine ⟨by linarith, ?_⟩
    have e6 := h3 c
    have e7 : (e + ε / 2) * (N (combo c φ) - ω) ≤
        (minMax 𝒜 q N k + ε) * N' m (combo c fun i ↦ R m (φ i)) := by
      have e8 : N (combo c φ) - ω ≤ N' m (combo c fun i ↦ R m (φ i)) := by linarith
      have e9 : 0 ≤ N (combo c φ) - ω := by linarith
      exact mul_le_mul (by linarith) e8 e9 (by linarith)
    have e10 := mul_le_mul_of_nonneg_left e3 (half_pos hε).le
    nlinarith
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- the parameters of the lower bound
  set μ₀ := minMax 𝒜 q N k with hμ₀
  set Λ := |μ₀| with hΛ
  have hΛ0 : 0 ≤ Λ := abs_nonneg _
  set ω := min (1 / 2) (ε / 2 / (4 * (Λ + 1))) with hω
  have hω0 : 0 < ω := lt_min (by norm_num) (by positivity)
  have hω1 : ω ≤ 1 / 2 := min_le_left _ _
  have hω2 : ω * (4 * (Λ + 1)) ≤ ε / 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  filter_upwards [hup (ε / 2) (half_pos hε), hJ ω Λ hω0 hΛ0] with m ⟨f₀, hf₀⟩ ⟨J, hJm⟩
  have h1 : minMax (𝒜' m) (q' m) (N' m) k ≤ μ₀ + ε / 2 := minMax_le (hq' m).nonneg hf₀
  have h2 : μ₀ - ε / 2 ≤ minMax (𝒜' m) (q' m) (N' m) k := by
    refine le_minMax ⟨_, f₀, hf₀⟩ fun e f ⟨hf, hpos, hle⟩ ↦ ?_
    rcases le_or_gt e Λ with he | he
    · have hb : ∀ c : Fin (k + 1) → ℝ, (1 - ω) * N' m (combo c f) ≤ N (combo c fun i ↦ J (f i)) ∧
          q (combo c fun i ↦ J (f i)) ≤ ((1 + ω) * e + ω) * N' m (combo c f) := fun c ↦ by
        have hN0 := (hN' m).nonneg (combo c f)
        have h3 := (hJm _ (hcombo m c f hf)).2 ((hle c).trans (by gcongr))
        rw [map_combo] at h3
        refine ⟨h3.1, h3.2.trans ?_⟩
        nlinarith [mul_le_mul_of_nonneg_left (hle c) (by linarith : 0 ≤ 1 + ω)]
      have he0 : 0 ≤ e := by
        have h3 : (fun _ ↦ 1 : Fin (k + 1) → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
        exact nonneg_of_mul_nonneg_left (((hq' m).nonneg _).trans (hle _)) (hpos _ h3)
      have h1ω : 0 < 1 - ω := by linarith
      set e' := ((1 + ω) * e + ω) / (1 - ω) with he'
      have he'0 : 0 ≤ e' := by positivity
      have htrial : IsTrial 𝒜 q N k e' fun i ↦ J (f i) := by
        refine ⟨fun i ↦ (hJm _ (hf i)).1, fun c h ↦ ?_, fun c ↦ ?_⟩
        · exact (mul_pos h1ω (hpos c h)).trans_le (hb c).1
        · refine (hb c).2.trans ?_
          calc _ = e' * ((1 - ω) * N' m (combo c f)) := by rw [he']; field_simp
            _ ≤ _ := by gcongr; exact (hb c).1
      have h3 : μ₀ ≤ e' := minMax_le hq.nonneg htrial
      have h4 : e' ≤ e + ε / 2 := by
        rw [he', div_le_iff₀ h1ω]
        nlinarith [mul_le_mul_of_nonneg_left he hω0.le, mul_nonneg hω0.le he0]
      linarith
    · have := le_abs_self μ₀
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem IsQuadratic.mono {X : Type*} {𝒜 𝒜' : Set (X → ℝ)} {q : (X → ℝ) → ℝ}
    {B : (X → ℝ) → (X → ℝ) → ℝ} (h : IsQuadratic 𝒜 q B) (h' : 𝒜' ⊆ 𝒜) : IsQuadratic 𝒜' q B :=
  ⟨h.nonneg, h.const_mul, fun c φ hφ ↦ h.combo c φ fun i ↦ h' (hφ i)⟩

/-- Functions whose combinations have positive norm span a trial space for some bound. -/
theorem exists_isTrial_of_isQuadratic {X : Type*} {𝒜 : Set (X → ℝ)} {q n : (X → ℝ) → ℝ}
    {Bq Bn : (X → ℝ) → (X → ℝ) → ℝ} (hq : IsQuadratic 𝒜 q Bq) (hn : IsQuadratic 𝒜 n Bn) {k : ℕ}
    {φ : Fin (k + 1) → X → ℝ} (hφ : ∀ i, φ i ∈ 𝒜)
    (h0 : ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < n (combo c φ)) : ∃ e, IsTrial 𝒜 q n k e φ := by
  have hcq : Continuous fun c : Fin (k + 1) → ℝ ↦ q (combo c φ) := by
    simp only [hq.combo _ φ hφ]; fun_prop
  have hcn : Continuous fun c : Fin (k + 1) → ℝ ↦ n (combo c φ) := by
    simp only [hn.combo _ φ hφ]; fun_prop
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_unitCoeff.exists_isMinOn (nonempty_unitCoeff k)
    hcn.continuousOn
  obtain ⟨c₁, hc₁, hmax⟩ := isCompact_unitCoeff.exists_isMaxOn (nonempty_unitCoeff k)
    hcq.continuousOn
  have hm : 0 < n (combo c₀ φ) := h0 c₀ (ne_zero_of_mem_unitCoeff hc₀)
  refine ⟨q (combo c₁ φ) / n (combo c₀ φ), isTrial_of_unitCoeff hn.const_mul hq.const_mul hφ
    fun c hc ↦ ⟨h0 c (ne_zero_of_mem_unitCoeff hc), ?_⟩⟩
  have h1 : q (combo c φ) ≤ q (combo c₁ φ) := hmax hc
  have h2 : n (combo c₀ φ) ≤ n (combo c φ) := hmin hc
  calc _ ≤ q (combo c₁ φ) / n (combo c₀ φ) * n (combo c₀ φ) := by
        rwa [div_mul_cancel₀ _ hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg (hq.nonneg _) hm.le)

end LGT.Digitization
