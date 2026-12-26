/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensity
import LGTLean.Reduction.FilteredOrderParameter

/-!
# The ground energy as a function of a diagonal perturbation

`LGT.FluxTail.subspaceGroundEnergy K d T` is the infimum of the energy `⟨y, H y⟩`, `H = d + T`, of
the finitely supported unit vectors `y` in a subspace `K` of `ℓ²(X)`, for example that of the
gauge-invariant states. On the whole space it is `LGT.FluxTail.groundEnergy` on all configurations
(`LGT.FluxTail.subspaceGroundEnergy_top`).

* `LGT.FluxTail.IsGappedGroundStateOn.subspaceGroundEnergy_eq`: it is the eigenvalue of a
  ground state with a gap;
* `LGT.FluxTail.subspaceGroundEnergy_add_le_of_eigen`: **the variational inequality**: if
  `H Ω = E Ω` with a unit vector `Ω` in `K`, then for a bounded function `g` the ground energy of
  `H + g` is at most `E + ⟨g⟩_Ω`;
* `LGT.FluxTail.subspaceGroundEnergy_add_le`: it changes by at most `sup |g|`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} {d g : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The energies of the finitely supported unit vectors in `K`. -/
def energiesOn (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Set ℝ :=
  {e | ∃ y ∈ K, (Function.support y).Finite ∧ ‖y‖ = 1 ∧
    e = ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re}

/-- **The ground energy** of `d + T` on the subspace `K`: the infimum of the energies of the
finitely supported unit vectors in `K`. -/
def subspaceGroundEnergy (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ℝ :=
  sInf (energiesOn K d T)

theorem subspaceGroundEnergy_top :
    subspaceGroundEnergy ⊤ d T = groundEnergy d T Set.univ := by
  rw [subspaceGroundEnergy, groundEnergy]
  congr 1
  ext e
  constructor
  · rintro ⟨y, -, h1, h2, rfl⟩
    exact ⟨y, ⟨⟨h1, Set.subset_univ _⟩, h2⟩, rfl⟩
  · rintro ⟨y, ⟨⟨h1, -⟩, h2⟩, rfl⟩
    exact ⟨y, Submodule.mem_top, h1, h2, rfl⟩

/-- Sums over finitely supported vectors converge. -/
theorem summable_mul_of_finite {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) (f : X → ℝ) :
    Summable fun x ↦ f x * ‖y x‖ ^ 2 :=
  summable_of_hasFiniteSupport (hy.subset fun x hx h0 ↦ hx (by simp [h0]))

/-- The mean of a bounded function. -/
theorem summable_mul_of_bounded {G : ℝ} (hg : ∀ x, |g x| ≤ G) (y : ℓ²(X, ℂ)) :
    Summable fun x ↦ g x * ‖y x‖ ^ 2 :=
  Summable.of_norm_bounded ((summable_norm_sq y).mul_left G) fun x ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hg x) (sq_nonneg _)

theorem abs_tsum_mul_le {G : ℝ} (hg : ∀ x, |g x| ≤ G) (y : ℓ²(X, ℂ)) :
    |∑' x, g x * ‖y x‖ ^ 2| ≤ G * ‖y‖ ^ 2 := by
  have h1 := summable_mul_of_bounded hg y
  have h2 := (summable_norm_sq y).mul_left G
  rw [← tsum_norm_sq, ← tsum_mul_left, abs_le, ← tsum_neg]
  exact ⟨h2.neg.tsum_le_tsum (fun x ↦ by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (abs_le.1 (hg x)).1 (sq_nonneg _)) h1,
    h1.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (abs_le.1 (hg x)).2 (sq_nonneg _)) h2⟩

/-- The mean of a combination of finitely many bounded functions. -/
theorem tsum_mul_sum_mul {V : Type*} [Fintype V] {f : V → X → ℝ} {G : ℝ}
    (hf : ∀ v x, |f v x| ≤ G) (c : ℝ) (y : ℓ²(X, ℂ)) :
    ∑' x, c * (∑ v, f v x) * ‖y x‖ ^ 2 = c * ∑ v, ∑' x, f v x * ‖y x‖ ^ 2 := by
  rw [← Summable.tsum_finsetSum fun v _ ↦ summable_mul_of_bounded (hf v) y, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by rw [← Finset.sum_mul, mul_assoc]

/-- The energies are bounded below. -/
theorem bddBelow_energiesOn {c : ℝ} (hd : ∀ x, -c ≤ d x) : BddBelow (energiesOn K d T) := by
  refine ⟨-c - ‖T‖, ?_⟩
  rintro _ ⟨y, -, hfin, hy, rfl⟩
  have h1 : -c ≤ ∑' x, d x * ‖y x‖ ^ 2 := by
    have h2 := ((summable_norm_sq y).mul_left (-c)).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (hd x) (sq_nonneg _)) (summable_mul_of_finite hfin d)
    rwa [tsum_mul_left, tsum_norm_sq, hy, one_pow, mul_one] at h2
  have h3 : |(⟪y, T y⟫_ℂ).re| ≤ ‖T‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hy, one_mul]
    exact (T.le_opNorm y).trans (by rw [hy, mul_one])
  linarith [(abs_le.1 h3).1]

/-- **A bounded diagonal operator changes the ground energy by at most its norm.** -/
theorem subspaceGroundEnergy_add_le {G c : ℝ} (hg : ∀ x, |g x| ≤ G) (hd : ∀ x, -c ≤ d x + g x)
    (hne : (energiesOn K d T).Nonempty) :
    subspaceGroundEnergy K (fun x ↦ d x + g x) T ≤ subspaceGroundEnergy K d T + G := by
  rw [← sub_le_iff_le_add]
  refine le_csInf hne ?_
  rintro _ ⟨y, hyK, hfin, hy, rfl⟩
  rw [sub_le_iff_le_add]
  refine (csInf_le (bddBelow_energiesOn hd) ⟨y, hyK, hfin, hy, rfl⟩).trans ?_
  have h1 := (abs_le.1 (abs_tsum_mul_le hg y)).2
  rw [hy, one_pow, mul_one] at h1
  simp only [add_mul]
  rw [(summable_mul_of_finite hfin d).tsum_add (summable_mul_of_finite hfin g)]
  linarith

section Eigen

variable {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
  (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

include hB hmono hex hBK

/-- **The variational inequality.** Let `Ω` be a unit vector in `K` with `(d + T) Ω = E Ω`. Then the
ground energy of `d + g + T` is at most `E` plus the mean of the bounded function `g`. -/
theorem subspaceGroundEnergy_add_le_of_eigen {G c E : ℝ} (hg : ∀ x, |g x| ≤ G)
    (hd : ∀ x, -c ≤ d x + g x) {Ω : ℓ²(X, ℂ)} (hΩ : Ω ∈ K) (hΩ1 : ‖Ω‖ = 1)
    (heig : ∀ x, d x * Ω x + T Ω x = E * Ω x) :
    subspaceGroundEnergy K (fun x ↦ d x + g x) T ≤ E + ∑' x, g x * ‖Ω x‖ ^ 2 := by
  set e := subspaceGroundEnergy K (fun x ↦ d x + g x) T with he
  -- the diagonal part of `H Ω`
  set ρ : ℓ²(X, ℂ) := (E : ℂ) • Ω - T Ω with hρ
  have hρx : ∀ x, ρ x = d x * Ω x := fun x ↦ by
    change (E : ℂ) * Ω x - T Ω x = _
    rw [← heig x, add_sub_cancel_right]
  set M' := mulOp g G hg with hM'
  have hM'x : ∀ ψ x, M' ψ x = (g x : ℂ) * ψ x := fun ψ x ↦ mulOp_apply _ _ _ _ _
  have hlim := tendsto_cut_of_monotone hB hmono hex Ω
  have hρlim := tendsto_cut_of_monotone hB hmono hex ρ
  -- the energy of the restrictions
  have h1 : ∀ M, e * ‖cut (B M) Ω‖ ^ 2 ≤
      (⟪cut (B M) Ω, cut (B M) ρ + M' (cut (B M) Ω) + T (cut (B M) Ω)⟫_ℂ).re := fun M ↦ by
    have hfin : (Function.support (cut (B M) Ω)).Finite :=
      (hB M).subset fun x hx ↦ by_contra fun h0 ↦ hx (cut_apply_of_notMem h0 _)
    have h2 : ∀ x, (cut (B M) ρ + M' (cut (B M) Ω)) x =
        ((d x + g x : ℝ) : ℂ) * cut (B M) Ω x := fun x ↦ by
      change cut (B M) ρ x + M' (cut (B M) Ω) x = _
      rw [hM'x]
      by_cases hx : x ∈ B M
      · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hρx]; push_cast; ring
      · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]; ring
    rw [inner_add_right, Complex.add_re, ← tsum_diag_eq_inner h2]
    rcases (norm_nonneg (cut (B M) Ω)).eq_or_lt with h0 | h0
    · have h3 : cut (B M) Ω = 0 := norm_eq_zero.1 h0.symm
      rw [h3]; simp
    set y := cut (B M) Ω with hy
    set a : ℝ := ‖y‖⁻¹ with ha
    have hay : ‖(a : ℂ) • y‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ha,
        inv_mul_cancel₀ h0.ne']
    have h4 := csInf_le (bddBelow_energiesOn (T := T) (K := K) hd)
      ⟨(a : ℂ) • y, K.smul_mem _ (hBK M Ω hΩ), hfin.subset fun x hx h5 ↦ hx (by
        change (a : ℂ) * y x = 0
        rw [h5, mul_zero]), hay, rfl⟩
    have h5 : ∑' x, (d x + g x) * ‖((a : ℂ) • y) x‖ ^ 2 =
        a ^ 2 * ∑' x, (d x + g x) * ‖y x‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      change _ * ‖(a : ℂ) * y x‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have h6 : (⟪(a : ℂ) • y, T ((a : ℂ) • y)⟫_ℂ).re = a ^ 2 * (⟪y, T y⟫_ℂ).re := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    rw [h5, h6, ← mul_add] at h4
    have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y‖)
    have h8 : a ^ 2 * ‖y‖ ^ 2 = 1 := by rw [ha]; field_simp
    calc e * ‖y‖ ^ 2 ≤ _ := h7
      _ = (a ^ 2 * ‖y‖ ^ 2) * (∑' x, (d x + g x) * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re) := by ring
      _ = _ := by rw [h8, one_mul]
  have h2 : Tendsto (fun M ↦ e * ‖cut (B M) Ω‖ ^ 2) atTop (𝓝 (e * ‖Ω‖ ^ 2)) :=
    (hlim.norm.pow 2).const_mul e
  have h3 : Tendsto (fun M ↦
      (⟪cut (B M) Ω, cut (B M) ρ + M' (cut (B M) Ω) + T (cut (B M) Ω)⟫_ℂ).re) atTop
      (𝓝 (⟪Ω, ρ + M' Ω + T Ω⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (hlim.inner ((hρlim.add
      ((M'.continuous.tendsto Ω).comp hlim)).add ((T.continuous.tendsto Ω).comp hlim)))
  have h4 := le_of_tendsto_of_tendsto' h2 h3 h1
  have h5 : ρ + M' Ω + T Ω = (E : ℂ) • Ω + M' Ω := by rw [hρ]; abel
  rw [h5, inner_add_right, Complex.add_re, ← tsum_diag_eq_inner (hM'x Ω), inner_smul_right,
    inner_self_eq_norm_sq_to_K, hΩ1] at h4
  simpa using h4

/-- **The ground energy is the eigenvalue of the ground state.** -/
theorem IsGappedGroundStateOn.subspaceGroundEnergy_eq {Ω : ℓ²(X, ℂ)} {E₀ Δ c : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hΔ : 0 ≤ Δ) (hT : IsSelfAdjoint T)
    (hd : ∀ x, -c ≤ d x) : subspaceGroundEnergy K d T = E₀ := by
  have hup := subspaceGroundEnergy_add_le_of_eigen (g := 0) (G := 0) (c := c) hB hmono hex hBK
    (by simp) (by simpa using hd) h.mem h.norm_eq_one h.eigen
  simp only [Pi.zero_apply, add_zero, zero_mul, tsum_zero] at hup
  refine le_antisymm hup (le_csInf ?_ ?_)
  · -- some restriction of the ground state does not vanish
    have h1 := (tendsto_cut_of_monotone hB hmono hex Ω).norm
    rw [h.norm_eq_one] at h1
    obtain ⟨M, hM⟩ := (h1.eventually (lt_mem_nhds one_pos)).exists
    refine ⟨_, ((‖cut (B M) Ω‖⁻¹ : ℝ) : ℂ) • cut (B M) Ω, K.smul_mem _ (hBK M Ω h.mem),
      (hB M).subset fun x hx ↦ by_contra fun h0 ↦ hx ?_, ?_, rfl⟩
    · change _ * cut (B M) Ω x = 0
      rw [cut_apply_of_notMem h0, mul_zero]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hM.ne']
  rintro _ ⟨y, hyK, hfin, hy, rfl⟩
  obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
  rw [tsum_diag_eq_inner hη, ← Complex.add_re, ← inner_add_right]
  -- the component along the ground state
  set w : ℂ := ⟪Ω, y⟫_ℂ with hw
  set z := y - w • Ω with hz
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have hΩz : ⟪Ω, z⟫_ℂ = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, hΩΩ, mul_one, ← hw, sub_self]
  have hzΩ : ⟪z, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hΩz, map_zero]
  have hΩH : ⟪Ω, η + T y⟫_ℂ = E₀ * w := by
    have h1 : ⟪Ω, η⟫_ℂ = ⟪(E₀ : ℂ) • Ω - T Ω, y⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      have h2 : ((E₀ : ℂ) • Ω - T Ω) x = d x * Ω x := by
        change (E₀ : ℂ) * Ω x - T Ω x = _
        rw [← h.eigen x, add_sub_cancel_right]
      rw [h2, hη, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have h2 : ⟪Ω, T y⟫_ℂ = ⟪T Ω, y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hT.star_eq]
    rw [inner_add_right, h1, h2, inner_sub_left, sub_add_cancel, inner_smul_left,
      Complex.conj_ofReal, hw]
  have hzeq : ∀ x, (η + T y - ((E₀ : ℂ) * w) • Ω) x = d x * z x + T z x := fun x ↦ by
    have h1 := h.eigen x
    rw [hz, map_sub, map_smul]
    change η x + T y x - (E₀ : ℂ) * w * Ω x =
      d x * (y x - w * Ω x) + (T y x - w * T Ω x)
    rw [hη]
    linear_combination w * h1
  have hgs : IsGappedGroundSpaceOn K d T (fun _ : Unit ↦ Ω) (fun _ ↦ E₀) E₀ 0 Δ :=
    ⟨fun _ ↦ h.mem, ⟨fun _ ↦ h.norm_eq_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩,
      fun _ ↦ h.eigen, fun _ ↦ le_rfl, fun _ ↦ by rw [add_zero],
      fun y hy hf h0 ↦ h.gap y hy hf (h0 ())⟩
  have h3 := hgs.gap_of_forall_eq hB hmono hex hBK hzeq
    (K.sub_mem hyK (K.smul_mem _ h.mem)) fun _ ↦ hΩz
  rw [inner_sub_right, inner_smul_right, hzΩ, mul_zero, sub_zero] at h3
  have hyz : y = z + w • Ω := (sub_add_cancel _ _).symm
  have h4 : ⟪y, η + T y⟫_ℂ = ⟪z, η + T y⟫_ℂ + ((E₀ * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    nth_rw 1 [hyz]
    rw [inner_add_left, inner_smul_left, hΩH]
    have h5 : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    push_cast at h5 ⊢
    linear_combination (E₀ : ℂ) * h5
  have h5 : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h6 := norm_add_sq (𝕜 := ℂ) z (w • Ω)
    rw [← hyz, hy, inner_smul_right, hzΩ, mul_zero, norm_smul, h.norm_eq_one, mul_one] at h6
    simp at h6
    linarith
  rw [h4, Complex.add_re, Complex.ofReal_re]
  have h6 := mul_nonneg hΔ (sq_nonneg ‖z‖)
  have h7 : E₀ * ‖z‖ ^ 2 + E₀ * ‖w‖ ^ 2 = E₀ := by rw [← mul_add, h5, mul_one]
  linarith

end Eigen

end FluxTail

end LGT

end
