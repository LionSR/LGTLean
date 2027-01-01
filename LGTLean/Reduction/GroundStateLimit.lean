/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundVectorLimit
import LGTLean.Reduction.LocalTail

/-!
# A gapped ground state as the limit of the ground states of finite boxes

Let `H = d + T` on `ℓ²(X)`, with a diagonal part `d ≥ 0` and a bounded operator `T`. Let `ω_i` be
unit vectors, along a directed set, with energies `E_i`, that solve `H ω_i = E_i ω_i` at every point
of `X` from some `i` on, and let every `ω_i` have the gap `δ > 0` above it on the vectors that are
in its box. Then `ω_i` converges up to phases, and the limit is a ground state of `H` with the gap
`δ` (`LGT.FluxTail.exists_isGappedGroundState_of_directed`). No compactness is used: `d` may have
infinitely many values below a level.

*Proof.* For `i ≤ j` the vector `ω_i` lies in the box of `ω_j`, so
`E_i ≥ E_j + δ (1 - |⟨ω_j, ω_i⟩|²)`. The energies decrease and are bounded below, so the projections
onto `ω_i` are a Cauchy net.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology ManyBody LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

/-- The projections onto two unit vectors differ by at most `2 √(1 - |⟨ω, χ⟩|²)`. -/
theorem norm_inner_smul_sub_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {ω χ : 𝓗} (hω : ‖ω‖ = 1) (hχ : ‖χ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : 1 - ‖⟪ω, χ⟫_ℂ‖ ^ 2 ≤ ε ^ 2) (x : 𝓗) :
    ‖⟪χ, x⟫_ℂ • χ - ⟪ω, x⟫_ℂ • ω‖ ≤ 2 * ε * ‖x‖ := by
  have h1 : ‖χ - ⟪ω, χ⟫_ℂ • ω‖ ≤ ε :=
    le_of_sq_le_sq ((norm_sub_inner_smul_sq hω hχ).trans_le h) hε
  have h2 : ‖ω - ⟪χ, ω⟫_ℂ • χ‖ ≤ ε :=
    le_of_sq_le_sq ((norm_sub_inner_smul_sq hχ hω).trans_le (by rwa [norm_inner_symm])) hε
  have h3 : ⟪χ, x⟫_ℂ • χ - ⟪ω, x⟫_ℂ • ω =
      ⟪χ, x⟫_ℂ • (χ - ⟪ω, χ⟫_ℂ • ω) - ⟪ω - ⟪χ, ω⟫_ℂ • χ, x⟫_ℂ • ω := by
    rw [inner_sub_left, inner_smul_left, inner_conj_symm]
    module
  have h4 : ‖⟪χ, x⟫_ℂ‖ ≤ ‖x‖ := by simpa [hχ] using norm_inner_le_norm (𝕜 := ℂ) χ x
  have h5 := norm_inner_le_norm (𝕜 := ℂ) (ω - ⟪χ, ω⟫_ℂ • χ) x
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, hω, mul_one]
  have h6 := mul_le_mul h4 h1 (norm_nonneg _) (norm_nonneg x)
  have h7 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  linarith

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The energy of a unit vector is at least `-‖T‖`. -/
theorem neg_norm_le_energyForm (hd : ∀ x, 0 ≤ d x) {y : ℓ²(X, ℂ)} (hy : ‖y‖ = 1) :
    -‖T‖ ≤ energyForm d T y := by
  have h1 : 0 ≤ ∑' x, d x * ‖y x‖ ^ 2 := tsum_nonneg fun x ↦ mul_nonneg (hd x) (sq_nonneg _)
  have h2 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (T y))
  have h3 := T.le_opNorm y
  rw [hy, one_mul] at h2
  rw [hy, mul_one] at h3
  have h4 := (abs_le.1 (h2.trans h3)).1
  unfold energyForm
  linarith

/-- **A gapped ground state as a limit.** Let `d ≥ 0` and `T` be bounded, and let `ω_i` be unit
vectors along a directed set with energies `E_i` such that

* `ω_i`, for `i ≤ j`, has an energy of at least `E_j + δ (1 - |⟨ω_j, ω_i⟩|²)`;
* `(d + T) ω_i = E_i ω_i` at every point `x`, for all large `i`;
* `E_i ‖y‖² + δ (‖y‖² - |⟨ω_i, y⟩|²) ≤ ⟨y, (d + T) y⟩` for every finitely supported `y`, for all
  large `i`.

Then `d + T` has a ground state `Ω` with the gap `δ`, and `|⟨Ω, ω_i⟩| → 1`. -/
theorem exists_isGappedGroundState_tendsto_of_directed {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (hd : ∀ x, 0 ≤ d x) {ω : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ i, ‖ω i‖ = 1) (hE : ∀ i, energyForm d T (ω i) = E i)
    (hmono : ∀ i j, i ≤ j → E j + δ * (1 - ‖⟪ω j, ω i⟫_ℂ‖ ^ 2) ≤ E i)
    (heig : ∀ x, ∀ᶠ i in atTop, d x * ω i x + T (ω i) x = E i * ω i x)
    (hgap : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite → ∀ᶠ i in atTop,
      E i * ‖y‖ ^ 2 + δ * (‖y‖ ^ 2 - ‖⟪ω i, y⟫_ℂ‖ ^ 2) ≤ energyForm d T y) :
    ∃ (Ω : ℓ²(X, ℂ)) (E₀ : ℝ), IsGappedGroundState d T Ω E₀ δ ∧
      Tendsto (fun i ↦ ‖⟪Ω, ω i⟫_ℂ‖) atTop (𝓝 1) := by
  have hov : ∀ i j, ‖⟪ω j, ω i⟫_ℂ‖ ^ 2 ≤ 1 := fun i j ↦ by
    have := norm_inner_le_norm (𝕜 := ℂ) (ω j) (ω i)
    rw [h1, h1, one_mul] at this
    exact pow_le_one₀ (norm_nonneg _) this
  have hanti : Antitone E := fun i j hij ↦ by
    have := mul_nonneg hδ.le (sub_nonneg.2 (hov i j))
    linarith [hmono i j hij]
  have hbdd : BddBelow (Set.range E) :=
    ⟨-‖T‖, by rintro _ ⟨i, rfl⟩; exact (neg_norm_le_energyForm hd (h1 i)).trans_eq (hE i)⟩
  set E₀ := ⨅ i, E i with hE₀
  have hlim : Tendsto E atTop (𝓝 E₀) := tendsto_atTop_ciInf hanti hbdd
  have hle : ∀ i, E₀ ≤ E i := ciInf_le hbdd
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ i, E i - E₀ < ε := fun ε hε ↦ by
    obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right E₀ hε))).exists
    exact ⟨i, by linarith⟩
  -- a reference vector
  obtain ⟨i₀, hi₀⟩ := hsmall (3 / 4 * δ) (by positivity)
  have hhalf : ∀ i, i₀ ≤ i → 1 / 2 ≤ ‖⟪ω i, ω i₀⟫_ℂ‖ := fun i hi ↦ by
    have h2 := hmono i₀ i hi
    have h3 := hle i
    have h4 : δ * (1 - ‖⟪ω i, ω i₀⟫_ℂ‖ ^ 2) < δ * (3 / 4) := by linarith
    have h5 := lt_of_mul_lt_mul_left h4 hδ.le
    nlinarith [norm_nonneg ⟪ω i, ω i₀⟫_ℂ]
  set η : ι → ℓ²(X, ℂ) := fun i ↦ ⟪ω i, ω i₀⟫_ℂ • ω i with hη
  have hηn : ∀ i, ‖η i‖ = ‖⟪ω i, ω i₀⟫_ℂ‖ := fun i ↦ by rw [hη, norm_smul, h1, mul_one]
  have hcauchy : Cauchy (map η atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨i, hi⟩ := hsmall (δ * (ε / 5) ^ 2) (by positivity)
    have key : ∀ j, i ≤ j → ‖η i - η j‖ ≤ 2 * (ε / 5) := fun j hj ↦ by
      have h2 : 1 - ‖⟪ω j, ω i⟫_ℂ‖ ^ 2 ≤ (ε / 5) ^ 2 := by
        refine le_of_mul_le_mul_left ?_ hδ
        linarith [hmono i j hj, hle j]
      have h3 := norm_inner_smul_sub_le (h1 j) (h1 i) (by positivity) h2 (ω i₀)
      rwa [h1, mul_one] at h3
    refine ⟨η '' Set.Ici i, image_mem_map (Ici_mem_atTop i), ?_⟩
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    rw [dist_eq_norm]
    calc ‖η j - η k‖ = ‖(η i - η k) - (η i - η j)‖ := by congr 1; abel
      _ ≤ ‖η i - η k‖ + ‖η i - η j‖ := norm_sub_le _ _
      _ ≤ 2 * (ε / 5) + 2 * (ε / 5) := add_le_add (key k hk) (key j hj)
      _ < ε := by linarith
  obtain ⟨Ω₀, hΩ₀⟩ := CompleteSpace.complete hcauchy
  change Tendsto η atTop (𝓝 Ω₀) at hΩ₀
  have hn : 1 / 2 ≤ ‖Ω₀‖ := ge_of_tendsto hΩ₀.norm <| by
    filter_upwards [eventually_ge_atTop i₀] with i hi
    rw [hηn]
    exact hhalf i hi
  have hn0 : 0 < ‖Ω₀‖ := by linarith
  have hcoord : ∀ x, Continuous fun f : ℓ²(X, ℂ) ↦ f x := fun x ↦ by
    simpa only [inner_ketL2, id_eq] using
      (continuous_const (y := ketL2 x)).inner (𝕜 := ℂ) continuous_id
  refine ⟨((‖Ω₀‖⁻¹ : ℝ) : ℂ) • Ω₀, E₀, ⟨?_, fun x ↦ ?_, fun y hy hy0 ↦ ?_⟩, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  · have h2 : Tendsto (fun i ↦ (d x : ℂ) * η i x + T (η i) x) atTop
        (𝓝 ((d x : ℂ) * Ω₀ x + T Ω₀ x)) :=
      ((((hcoord x).tendsto _).comp hΩ₀).const_mul _).add
        ((((hcoord x).comp T.continuous).tendsto _).comp hΩ₀)
    have h3 : Tendsto (fun i ↦ (E i : ℂ) * η i x) atTop (𝓝 ((E₀ : ℂ) * Ω₀ x)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hlim).mul (((hcoord x).tendsto _).comp hΩ₀)
    have h4 : (d x : ℂ) * Ω₀ x + T Ω₀ x = (E₀ : ℂ) * Ω₀ x := by
      refine tendsto_nhds_unique h2 (h3.congr' ?_)
      filter_upwards [heig x] with i hi
      change (E i : ℂ) * (⟪ω i, ω i₀⟫_ℂ * ω i x) =
        (d x : ℂ) * (⟪ω i, ω i₀⟫_ℂ * ω i x) + T (⟪ω i, ω i₀⟫_ℂ • ω i) x
      rw [map_smul]
      change _ = _ + ⟪ω i, ω i₀⟫_ℂ * T (ω i) x
      linear_combination -⟪ω i, ω i₀⟫_ℂ * hi
    rw [map_smul]
    change (d x : ℂ) * (((‖Ω₀‖⁻¹ : ℝ) : ℂ) * Ω₀ x) + ((‖Ω₀‖⁻¹ : ℝ) : ℂ) * T Ω₀ x =
      (E₀ : ℂ) * (((‖Ω₀‖⁻¹ : ℝ) : ℂ) * Ω₀ x)
    linear_combination ((‖Ω₀‖⁻¹ : ℝ) : ℂ) * h4
  · have h2 : ⟪Ω₀, y⟫_ℂ = 0 := by
      rw [inner_smul_left] at hy0
      refine (mul_eq_zero.1 hy0).resolve_left ?_
      simpa using hn0.ne'
    have h3 : Tendsto (fun i ↦ E i * ‖y‖ ^ 2 + δ * (‖y‖ ^ 2 - (2 * ‖⟪η i, y⟫_ℂ‖) ^ 2)) atTop
        (𝓝 (E₀ * ‖y‖ ^ 2 + δ * (‖y‖ ^ 2 - (2 * ‖⟪Ω₀, y⟫_ℂ‖) ^ 2))) :=
      (hlim.mul_const _).add ((((((hΩ₀.inner tendsto_const_nhds).norm).const_mul 2).pow
        2).const_sub _).const_mul δ)
    rw [h2, norm_zero, mul_zero, zero_pow two_ne_zero, sub_zero, ← add_mul] at h3
    refine le_of_tendsto h3 ?_
    filter_upwards [hgap y hy, eventually_ge_atTop i₀] with i hi hi0
    refine le_trans ?_ hi
    have h4 : ‖⟪ω i, y⟫_ℂ‖ ≤ 2 * ‖⟪η i, y⟫_ℂ‖ := by
      rw [hη, inner_smul_left, norm_mul, RCLike.norm_conj]
      nlinarith [hhalf i hi0, norm_nonneg ⟪ω i, y⟫_ℂ]
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_left h5 (‖y‖ ^ 2)) hδ.le
    linarith
  · have h2 : Tendsto (fun i ↦ ‖Ω₀‖⁻¹ * (‖η i‖⁻¹ * ‖⟪Ω₀, η i⟫_ℂ‖)) atTop
        (𝓝 (‖Ω₀‖⁻¹ * (‖Ω₀‖⁻¹ * ‖⟪Ω₀, Ω₀⟫_ℂ‖))) :=
      ((hΩ₀.norm.inv₀ hn0.ne').mul (tendsto_const_nhds.inner hΩ₀).norm).const_mul _
    have h3 : ‖Ω₀‖⁻¹ * (‖Ω₀‖⁻¹ * ‖⟪Ω₀, Ω₀⟫_ℂ‖) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      field_simp
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop i₀] with i hi
    have h4 : ‖⟪ω i, ω i₀⟫_ℂ‖ ≠ 0 := by linarith [hhalf i hi]
    rw [hηn, hη, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
      Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel_left₀ h4]

/-- `LGT.FluxTail.exists_isGappedGroundState_tendsto_of_directed` without the convergence. -/
theorem exists_isGappedGroundState_of_directed {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (hd : ∀ x, 0 ≤ d x) {ω : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ i, ‖ω i‖ = 1) (hE : ∀ i, energyForm d T (ω i) = E i)
    (hmono : ∀ i j, i ≤ j → E j + δ * (1 - ‖⟪ω j, ω i⟫_ℂ‖ ^ 2) ≤ E i)
    (heig : ∀ x, ∀ᶠ i in atTop, d x * ω i x + T (ω i) x = E i * ω i x)
    (hgap : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite → ∀ᶠ i in atTop,
      E i * ‖y‖ ^ 2 + δ * (‖y‖ ^ 2 - ‖⟪ω i, y⟫_ℂ‖ ^ 2) ≤ energyForm d T y) :
    ∃ (Ω : ℓ²(X, ℂ)) (E₀ : ℝ), IsGappedGroundState d T Ω E₀ δ :=
  let ⟨Ω, E₀, h, _⟩ := exists_isGappedGroundState_tendsto_of_directed hd hδ h1 hE hmono heig hgap
  ⟨Ω, E₀, h⟩

end FluxTail

end LGT

end
