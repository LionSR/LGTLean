/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LowStateHeights

/-!
# Finitely supported trial states near several low states

`LGT.FluxTail.IsGappedGroundSpaceOn.exists_cut_energy_le`: let `Ψ_i` be the finitely many low
eigenvectors of `H = d + T`, with energies of at most `E₀ + δ`. For every `ε > 0` there is a finite
set `B` of the exhausting sequence such that the restriction to `B` is injective on the span of the
`Ψ_i`, and the energy of every restricted vector `y` is at most `(E₀ + δ + ε) ‖y‖²`. So the
Rayleigh bounds of `H` on finitely supported functions see the whole low space.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody LGT.LocalCutoff
open scoped lp InnerProductSpace Topology

noncomputable section

namespace LGT

namespace FluxTail

/-- **A form near a positive diagonal one is positive**: if `|M_{ij} - δ_{ij} g_i| ≤ ε / (N + 1)`
and `g_i ≥ ε`, `N` the number of the indices, then `Re ∑ c̄_i c_j M_{ij} ≥ 0`. -/
theorem re_sum_nonneg_of_near {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℂ} {g : ι → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ i, ε ≤ g i)
    (hM : ∀ i j, ‖M i j - if i = j then (g i : ℂ) else 0‖ ≤ ε / (Fintype.card ι + 1)) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, starRingEnd ℂ (c i) * c j * M i j).re := by
  set N := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set R : ι → ι → ℂ := fun i j ↦ M i j - if i = j then (g i : ℂ) else 0 with hR
  have h1 : ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * M i j =
      ((∑ i, g i * ‖c i‖ ^ 2 : ℝ) : ℂ) + ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * R i j := by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : ∀ j, starRingEnd ℂ (c i) * c j * M i j =
        (if i = j then starRingEnd ℂ (c i) * c j * (g i : ℂ) else 0) +
          starRingEnd ℂ (c i) * c j * R i j := fun j ↦ by
      simp only [hR]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ i), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h2 : ‖∑ i, ∑ j, starRingEnd ℂ (c i) * c j * R i j‖ ≤
      (∑ i, ‖c i‖) ^ 2 * (ε / (N + 1)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (?_ : _ ≤ ‖c i‖ * ‖c j‖ * (ε / (N + 1))))).trans (le_of_eq ?_))
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hM i j) (by positivity)
    · simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [sq]
  have h3 : (∑ i, ‖c i‖) ^ 2 ≤ N * ∑ i, ‖c i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖c i‖)
    rwa [Finset.card_univ] at this
  have h4 : ε * ∑ i, ‖c i‖ ^ 2 ≤ ∑ i, g i * ‖c i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hg i) (sq_nonneg _)
  have h5 : (∑ i, ‖c i‖) ^ 2 * (ε / (N + 1)) ≤ ε * ∑ i, ‖c i‖ ^ 2 := by
    have hS : 0 ≤ ∑ i, ‖c i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    calc _ ≤ N * (∑ i, ‖c i‖ ^ 2) * (ε / (N + 1)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = N / (N + 1) * (ε * ∑ i, ‖c i‖ ^ 2) := by field_simp
      _ ≤ 1 * (ε * ∑ i, ‖c i‖ ^ 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = _ := one_mul _
  rw [h1, Complex.add_re, Complex.ofReal_re]
  have h6 := (abs_le.1 (Complex.abs_re_le_norm (∑ i, ∑ j, starRingEnd ℂ (c i) * c j * R i j))).1
  linarith

namespace IsGappedGroundSpaceOn

variable {X ι : Type*} [Fintype ι] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {E₀ δ Δ : ℝ} {B : ℕ → Set X}

/-- **Finitely supported trial states near the low states.** -/
theorem exists_cut_energy_le (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)
    (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ c : ι → ℂ,
      (cut (B M) (∑ i, c i • Ψ i) = 0 → c = 0) ∧
      energyForm d T (cut (B M) (∑ i, c i • Ψ i)) ≤
        (E₀ + δ + ε) * ‖cut (B M) (∑ i, c i • Ψ i)‖ ^ 2 := by
  classical
  -- the diagonal part of the eigenvectors
  set η : ι → ℓ²(X, ℂ) := fun i ↦ (E i : ℂ) • Ψ i - T (Ψ i) with hη
  have hηx : ∀ i x, η i x = d x * Ψ i x := fun i x ↦ by
    change (E i : ℂ) * Ψ i x - T (Ψ i) x = _
    rw [← h.eigen i x, add_sub_cancel_right]
  have hlim := fun u ↦ tendsto_cut_of_monotone hB hmono hex u
  have hon : ∀ i j, ⟪Ψ i, Ψ j⟫_ℂ = if i = j then 1 else 0 := orthonormal_iff_ite.1 h.orthonormal
  have hG : ∀ i j, Tendsto (fun M ↦ ⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ) atTop
      (𝓝 (if i = j then 1 else 0)) := fun i j ↦ hon i j ▸ (hlim _).inner (hlim _)
  have hF : ∀ i j, Tendsto (fun M ↦ ⟪cut (B M) (Ψ i), cut (B M) (η j) + T (cut (B M) (Ψ j))⟫_ℂ)
      atTop (𝓝 (if i = j then (E i : ℂ) else 0)) := fun i j ↦ by
    have h1 := (hlim (Ψ i)).inner (𝕜 := ℂ)
      ((hlim (η j)).add ((T.continuous.tendsto _).comp (hlim (Ψ j))))
    have h2 : ⟪Ψ i, η j + T (Ψ j)⟫_ℂ = if i = j then (E i : ℂ) else 0 := by
      rw [hη, sub_add_cancel, inner_smul_right, hon]
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [hij]
    rwa [h2] at h1
  set N := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- the two matrices
  have h1 : ∀ i j, ∀ᶠ M in atTop, ‖⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ * 2 - 1 * (if i = j then 1
      else 0) - if i = j then ((1 : ℝ) : ℂ) else 0‖ ≤ 1 / (N + 1) := fun i j ↦ by
    have h2 := (((hG i j).mul_const 2).sub_const (1 * if i = j then 1 else 0)).sub_const
      (if i = j then ((1 : ℝ) : ℂ) else 0)
    have h3 : (if i = j then (1 : ℂ) else 0) * 2 - 1 * (if i = j then 1 else 0) -
        (if i = j then ((1 : ℝ) : ℂ) else 0) = 0 := by split_ifs <;> norm_num
    rw [h3] at h2
    have h4 := h2.norm
    rw [norm_zero] at h4
    exact (h4.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  have h2 : ∀ i j, ∀ᶠ M in atTop, ‖(((E₀ + δ + ε : ℝ) : ℂ) * ⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ -
      ⟪cut (B M) (Ψ i), cut (B M) (η j) + T (cut (B M) (Ψ j))⟫_ℂ) -
        if i = j then ((E₀ + δ + ε - E i : ℝ) : ℂ) else 0‖ ≤ ε / (N + 1) := fun i j ↦ by
    have h2 := (((hG i j).const_mul ((E₀ + δ + ε : ℝ) : ℂ)).sub (hF i j)).sub_const
      (if i = j then ((E₀ + δ + ε - E i : ℝ) : ℂ) else 0)
    have h3 : ((E₀ + δ + ε : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) -
        (if i = j then (E i : ℂ) else 0) -
          (if i = j then ((E₀ + δ + ε - E i : ℝ) : ℂ) else 0) = 0 := by
      split_ifs <;> push_cast <;> ring
    rw [h3] at h2
    have h4 := h2.norm
    rw [norm_zero] at h4
    exact (h4.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  obtain ⟨M, hM1, hM2⟩ := ((eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ h1 i j).and
    (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ h2 i j)).exists
  refine ⟨M, fun c ↦ ?_⟩
  set y := cut (B M) (∑ i, c i • Ψ i) with hy
  have hyc : y = ∑ i, c i • cut (B M) (Ψ i) := by simp only [hy, map_sum, map_smul]
  have hn : ((‖y‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, starRingEnd ℂ (c i) * c j *
      ⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ := by
    have h0 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪y, y⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    rw [h0, hyc, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]; ring
  constructor
  · intro h0
    have h3 := re_sum_nonneg_of_near (M := fun i j ↦ ⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ * 2 -
      1 * (if i = j then 1 else 0)) (g := fun _ ↦ 1) zero_le_one (fun _ ↦ le_rfl) hM1 c
    have h4 : ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * (⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ * 2 -
        1 * (if i = j then 1 else 0)) = ((‖y‖ ^ 2 * 2 - ∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, hn, Finset.sum_mul, Complex.ofReal_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h5 : ((‖c i‖ ^ 2 : ℝ) : ℂ) = ∑ j, if i = j then starRingEnd ℂ (c i) * c j else 0 := by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [h5, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> push_cast <;> ring
    rw [h4, Complex.ofReal_re, h0, norm_zero] at h3
    have h5 : ∑ i, ‖c i‖ ^ 2 = 0 := le_antisymm (by linarith)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    funext i
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h5 i (Finset.mem_univ i)
  · have h3 := re_sum_nonneg_of_near (M := fun i j ↦ ((E₀ + δ + ε : ℝ) : ℂ) *
      ⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ -
        ⟪cut (B M) (Ψ i), cut (B M) (η j) + T (cut (B M) (Ψ j))⟫_ℂ)
      (g := fun i ↦ E₀ + δ + ε - E i) hε.le (fun i ↦ by linarith [h.energy_le i]) hM2 c
    have h4 : ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * (((E₀ + δ + ε : ℝ) : ℂ) *
        ⟪cut (B M) (Ψ i), cut (B M) (Ψ j)⟫_ℂ -
          ⟪cut (B M) (Ψ i), cut (B M) (η j) + T (cut (B M) (Ψ j))⟫_ℂ) =
        ((E₀ + δ + ε : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) -
          ⟪y, ∑ j, c j • cut (B M) (η j) + T y⟫_ℂ := by
      have h5 : ∑ j, c j • cut (B M) (η j) + T y =
          ∑ j, c j • (cut (B M) (η j) + T (cut (B M) (Ψ j))) := by
        rw [hyc, map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_add]
      rw [hn, h5, Finset.mul_sum, hyc, sum_inner, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]; ring
    have h5 : ∀ x, (∑ j, c j • cut (B M) (η j)) x = d x * y x := fun x ↦ by
      rw [hyc, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hx : x ∈ B M
      · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hηx]; ring
      · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]; ring
    have h6 : energyForm d T y = (⟪y, ∑ j, c j • cut (B M) (η j) + T y⟫_ℂ).re := by
      rw [energyForm, tsum_diag_eq_inner h5, inner_add_right, Complex.add_re]
    rw [h4, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, ← h6] at h3
    linarith

end IsGappedGroundSpaceOn

end FluxTail

end LGT

end
