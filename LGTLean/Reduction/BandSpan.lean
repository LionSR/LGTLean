/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandFrame
import LGTLean.Reduction.EnergyLevels

/-!
# The basis of a band and its hopping matrix

Let `H = d + T` on `ℓ²(X)`, where `d` is a real function and `T` is bounded and self-adjoint.

* Let `Z` and `k` be as in `LGT.exists_band_frame`: `Z* Z = Q`, `Q k = k`, `H Z = Z k`. An
  orthonormal basis `u_i` of the range of `Q` in a subspace gives the orthonormal vectors
  `Φ_i = Z u_i` with `H Φ_j = ∑_i t_{ij} Φ_i`, `t_{ij} = ⟨u_i, k u_j⟩`, a Hermitian matrix
  (`LGT.exists_hopping_matrix`). The energy on their span is `ε` up to the norm of `k - ε Q`
  (`LGT.exists_energy_of_mem_span`).
* Let `H` have orthonormal eigenvectors `Ψ_0, …, Ψ_m`, and let the energy be at least `γ` on the
  vectors orthogonal to them. If a subspace `W` of dimension `m` is invariant under `H` with
  `‖H v - ε v‖ ≤ r ‖v‖`, and `E_0 < ε - r`, `ε + r < γ`, then `W` is the span of `Ψ_1, …, Ψ_m`
  (`LGT.eq_span_of_gap`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The energy is symmetric** on its domain. -/
theorem inner_energy_comm (hT : IsSelfAdjoint T) {v w z z' : ℓ²(X, ℂ)}
    (hz : ∀ x, z x = d x * v x + T v x) (hz' : ∀ x, z' x = d x * w x + T w x) :
    ⟪z, w⟫_ℂ = ⟪v, z'⟫_ℂ := by
  have h1 : ⟪z - T v, w⟫_ℂ = ⟪v, z' - T w⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, hz, hz', add_sub_cancel_right,
      add_sub_cancel_right, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h2 : ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) v w
  rw [inner_sub_left, inner_sub_right, h2] at h1
  exact sub_left_inj.1 h1

/-- **The hopping matrix of a band.** Let `Z* Z = Q`, `Q k = k` and `(d + T) Z ψ = Z k ψ`, and let
`Z` and `k` preserve the subspace `F`. Let `u_i` be orthonormal vectors in `F` in the range of `Q`
such that a vector of `F` in the range of `Q` that is orthogonal to all `u_i` vanishes. Then
`(d + T) Z u_j = ∑_i ⟨u_i, k u_j⟩ Z u_i`, the vectors `Z u_i` are orthonormal, and the matrix is
Hermitian. -/
theorem exists_hopping_matrix {ι : Type*} [Fintype ι] {Z k Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {F : Submodule ℂ ℓ²(X, ℂ)} {u : ι → ℓ²(X, ℂ)} (hT : IsSelfAdjoint T) (hZ : star Z * Z = Q)
    (hk : Q * k = k) (hH : ∀ ψ x, (d x : ℂ) * Z ψ x + T (Z ψ) x = Z (k ψ) x)
    (hkF : ∀ ψ ∈ F, k ψ ∈ F) (huF : ∀ i, u i ∈ F) (hu : Orthonormal ℂ u) (hQu : ∀ i, Q (u i) = u i)
    (huc : ∀ w ∈ F, Q w = w → (∀ i, ⟪u i, w⟫_ℂ = 0) → w = 0) :
    Orthonormal ℂ (fun i ↦ Z (u i)) ∧ (Matrix.of fun i j ↦ ⟪u i, k (u j)⟫_ℂ).IsHermitian ∧
      ∀ j x, (d x : ℂ) * Z (u j) x + T (Z (u j)) x = ∑ i, ⟪u i, k (u j)⟫_ℂ * Z (u i) x := by
  classical
  have hin : ∀ i ψ, ⟪Z (u i), Z ψ⟫_ℂ = ⟪u i, Q ψ⟫_ℂ := fun i ψ ↦ by
    rw [← hZ, ← ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hko : ∀ j, k (u j) = ∑ i, ⟪u i, k (u j)⟫_ℂ • u i := fun j ↦ by
    refine sub_eq_zero.1 (huc _ (F.sub_mem (hkF _ (huF j)) (Submodule.sum_mem _ fun i _ ↦
      F.smul_mem _ (huF i))) ?_ fun i ↦ ?_)
    · have h1 : Q (k (u j)) = k (u j) := DFunLike.congr_fun hk (u j)
      rw [map_sub, h1, map_sum]
      simp only [map_smul, hQu]
    · rw [inner_sub_right, hu.inner_right_fintype, sub_self]
  refine ⟨orthonormal_iff_ite.2 fun i j ↦ ?_, ?_, fun j x ↦ ?_⟩
  · rw [hin, hQu]
    exact orthonormal_iff_ite.1 hu i j
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
    have h1 := inner_energy_comm hT (v := Z (u i)) (w := Z (u j)) (fun x ↦ (hH (u i) x).symm)
      fun x ↦ (hH (u j) x).symm
    have h2 : Q (k (u j)) = k (u j) := DFunLike.congr_fun hk (u j)
    have h3 : Q (k (u i)) = k (u i) := DFunLike.congr_fun hk (u i)
    rw [hin, h2, ← inner_conj_symm, hin, h3] at h1
    exact h1
  · rw [hH, hko j, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    rw [← hko j]
    rfl

/-- **The energy on the span of the vectors `Z u_i`** in the setting of
`LGT.exists_hopping_matrix`: it is `ε` up to the norm of `k - ε Q`. -/
theorem exists_energy_of_mem_span {ι : Type*} [Finite ι] {Z k Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {F : Submodule ℂ ℓ²(X, ℂ)} {u : ι → ℓ²(X, ℂ)} {ε r : ℝ} (hT : IsSelfAdjoint T)
    (hZ : star Z * Z = Q) (hk : Q * k = k)
    (hH : ∀ ψ x, (d x : ℂ) * Z ψ x + T (Z ψ) x = Z (k ψ) x)
    (hkF : ∀ ψ ∈ F, k ψ ∈ F) (huF : ∀ i, u i ∈ F) (hu : Orthonormal ℂ u) (hQu : ∀ i, Q (u i) = u i)
    (huc : ∀ w ∈ F, Q w = w → (∀ i, ⟪u i, w⟫_ℂ = 0) → w = 0) (hr : ‖k - (ε : ℂ) • Q‖ ≤ r)
    {v : ℓ²(X, ℂ)} (hv : v ∈ Submodule.span ℂ (Set.range fun i ↦ Z (u i))) :
    ∃ z ∈ Submodule.span ℂ (Set.range fun i ↦ Z (u i)),
      (∀ x, z x = d x * v x + T v x) ∧ ‖z - (ε : ℂ) • v‖ ≤ r * ‖v‖ := by
  have _ := Fintype.ofFinite ι
  obtain ⟨-, -, h1⟩ := exists_hopping_matrix hT hZ hk hH hkF huF hu hQu huc
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  set ψ := ∑ i, c i • u i with hψ
  have hv' : ∑ i, c i • Z (u i) = Z ψ := by simp only [hψ, map_sum, map_smul]
  have hQψ : Q ψ = ψ := by simp only [hψ, map_sum, map_smul, hQu]
  have hZn : ∀ χ, ‖Z χ‖ ^ 2 = (⟪χ, Q χ⟫_ℂ).re := fun χ ↦ by
    rw [← hZ]
    change _ = (⟪χ, star Z (Z χ)⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hnorm : ∀ χ, Q χ = χ → ‖Z χ‖ = ‖χ‖ := fun χ hχ ↦ by
    have h2 := hZn χ
    rw [hχ, inner_self_eq_norm_sq_to_K] at h2
    have h3 : ‖Z χ‖ ^ 2 = ‖χ‖ ^ 2 := by
      rw [h2]
      norm_cast
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  have hQk : Q (k ψ) = k ψ := DFunLike.congr_fun hk ψ
  rw [hv']
  refine ⟨Z (k ψ), ?_, fun x ↦ (hH ψ x).symm, ?_⟩
  · have h2 : Z (k ψ) = ∑ j, c j • ∑ i, ⟪u i, k (u j)⟫_ℂ • Z (u i) := by
      have h3 : ∀ j, Z (k (u j)) = ∑ i, ⟪u i, k (u j)⟫_ℂ • Z (u i) := fun j ↦
        lp.ext (funext fun x ↦ by
          rw [← hH, h1, lp.coeFn_sum, Finset.sum_apply]
          rfl)
      simp only [hψ, map_sum, map_smul, h3]
    rw [h2]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · have h2 : Z (k ψ) - (ε : ℂ) • Z ψ = Z ((k - (ε : ℂ) • Q) ψ) := by
      change _ = Z (k ψ - (ε : ℂ) • Q ψ)
      rw [hQψ, map_sub, map_smul]
    have h3 : Q ((k - (ε : ℂ) • Q) ψ) = (k - (ε : ℂ) • Q) ψ := by
      change Q (k ψ - (ε : ℂ) • Q ψ) = k ψ - (ε : ℂ) • Q ψ
      rw [hQψ, map_sub, map_smul, hQk, hQψ]
    rw [h2, hnorm _ h3, hnorm _ hQψ]
    exact ((k - (ε : ℂ) • Q).le_opNorm ψ).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- A function on a subspace that at least grows by the factor `s / r` under a contraction by `r`
vanishes. -/
private theorem eq_zero_of_growth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : Submodule ℂ H} {g : H → ℝ} {c r s : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hrs : r < s)
    (hg : ∀ v ∈ W, g v ≤ c * ‖v‖)
    (h : ∀ v ∈ W, ∃ v' ∈ W, ‖v'‖ ≤ r * ‖v‖ ∧ s * g v ≤ g v') {v : H} (hv : v ∈ W) : g v ≤ 0 := by
  have hs : 0 < s := hr.trans_lt hrs
  have h1 : ∀ n : ℕ, ∀ v ∈ W, g v ≤ c * (r / s) ^ n * ‖v‖ := fun n ↦ by
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      intro v hv
      obtain ⟨v', hv', h2, h3⟩ := h v hv
      have h4 : s * g v ≤ c * (r / s) ^ n * (r * ‖v‖) :=
        h3.trans ((ih v' hv').trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      rw [← le_div_iff₀' hs] at h4
      refine h4.trans (le_of_eq ?_)
      rw [pow_succ]
      field_simp
  have h2 : Tendsto (fun n : ℕ ↦ c * (r / s) ^ n * ‖v‖) atTop (𝓝 (c * 0 * ‖v‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hs).2 hrs)).const_mul
      c).mul_const _
  rw [mul_zero, zero_mul] at h2
  exact ge_of_tendsto' h2 fun n ↦ h1 n v hv

/-- **An invariant subspace with energies in a gap window is the band.** Let `Ψ_0, …, Ψ_m` be
orthonormal eigenvectors of `H = d + T` with eigenvalues `E_i`, and let the energy be at least `γ`
on the vectors of `F` that are orthogonal to them. Let `W ≤ F` have the dimension `m`, and for
`v ∈ W` let `H v ∈ W` and `‖H v - ε v‖ ≤ r ‖v‖`. If `E_0 < ε - r` and `ε + r < γ`, then `W` is the
span of `Ψ_1, …, Ψ_m`. -/
theorem eq_span_of_gap {m : ℕ} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ} {ε r γ : ℝ}
    {F W : Submodule ℂ ℓ²(X, ℂ)} (hT : IsSelfAdjoint T) (hΨF : ∀ i, Ψ i ∈ F)
    (hΨ : Orthonormal ℂ Ψ) (hE : ∀ i x, (d x : ℂ) * Ψ i x + T (Ψ i) x = E i * Ψ i x)
    (hγ : ∀ w ∈ F, ∀ z : ℓ²(X, ℂ), (∀ x, z x = d x * w x + T w x) → (∀ i, ⟪Ψ i, w⟫_ℂ = 0) →
      γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re)
    (hWF : W ≤ F) [FiniteDimensional ℂ W] (hWm : Module.finrank ℂ W = m)
    (hW : ∀ v ∈ W, ∃ z ∈ W, (∀ x, z x = d x * v x + T v x) ∧ ‖z - (ε : ℂ) • v‖ ≤ r * ‖v‖)
    (hr : 0 ≤ r) (h0 : E 0 < ε - r) (h1 : ε + r < γ) :
    W = Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
  classical
  have hΨz : ∀ i x, ((E i : ℂ) • Ψ i) x = d x * Ψ i x + T (Ψ i) x := fun i x ↦ (hE i x).symm
  have hsymm : ∀ i {v z : ℓ²(X, ℂ)}, (∀ x, z x = d x * v x + T v x) →
      ⟪Ψ i, z⟫_ℂ = E i * ⟪Ψ i, v⟫_ℂ := fun i v z hz ↦ by
    rw [← inner_energy_comm hT (hΨz i) hz, inner_smul_left, Complex.conj_ofReal]
  -- the component along `Ψ_0`
  have hzero : ∀ v ∈ W, ⟪Ψ 0, v⟫_ℂ = 0 := fun v hv ↦ by
    refine norm_le_zero_iff.1 (eq_zero_of_growth (W := W) (g := fun v ↦ ‖⟪Ψ 0, v⟫_ℂ‖) zero_le_one hr
      (by linarith : r < ε - E 0) (fun v _ ↦ ?_) (fun v hv ↦ ?_) hv)
    · refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [hΨ.1 0]
    · obtain ⟨z, hzW, hz, hzr⟩ := hW v hv
      refine ⟨_, W.sub_mem hzW (W.smul_mem _ hv), hzr, le_of_eq ?_⟩
      change _ = ‖⟪Ψ 0, z - (ε : ℂ) • v⟫_ℂ‖
      rw [inner_sub_right, inner_smul_right, hsymm 0 hz, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith)]
  -- the component orthogonal to all
  let P : ℓ²(X, ℂ) → ℓ²(X, ℂ) := fun v ↦ v - ∑ i, ⟪Ψ i, v⟫_ℂ • Ψ i
  have hPo : ∀ v i, ⟪Ψ i, P v⟫_ℂ = 0 := fun v i ↦ by
    simp only [P]
    rw [inner_sub_right, hΨ.inner_right_fintype, sub_self]
  have hPsub : ∀ v w (c : ℂ), P (v - c • w) = P v - c • P w := fun v w c ↦ by
    simp only [P, inner_sub_right, inner_smul_right, sub_smul, mul_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, smul_sub]
    abel
  have hPn : ∀ v, ‖P v‖ ≤ 1 * ‖v‖ := fun v ↦ by
    have h2 : ⟪∑ i, ⟪Ψ i, v⟫_ℂ • Ψ i, P v⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, hPo, mul_zero]
    have h3 : ‖P v‖ ^ 2 = (⟪v, P v⟫_ℂ).re := by
      have h4 : ⟪v, P v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
        nth_rewrite 2 [show P v = v - ∑ i, ⟪Ψ i, v⟫_ℂ • Ψ i from rfl]
        rw [inner_sub_left, h2, sub_zero]
      rw [h4, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h5 : (⟪v, P v⟫_ℂ).re ≤ ‖v‖ * ‖P v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases (norm_nonneg (P v)).eq_or_lt with h6 | h6
    · rw [← h6]; positivity
    · nlinarith
  have hPzero : ∀ v ∈ W, P v = 0 := fun v hv ↦ by
    refine norm_le_zero_iff.1 (eq_zero_of_growth (W := W) (g := fun v ↦ ‖P v‖) zero_le_one hr
      (by linarith : r < γ - ε) (fun v _ ↦ hPn v) (fun v hv ↦ ?_) hv)
    obtain ⟨z, hzW, hz, hzr⟩ := hW v hv
    refine ⟨_, W.sub_mem hzW (W.smul_mem _ hv), hzr, ?_⟩
    have h2 : ∀ x, P z x = d x * P v x + T (P v) x := fun x ↦ by
      have h3 : P z = z - ∑ i, ⟪Ψ i, v⟫_ℂ • ((E i : ℂ) • Ψ i) := by
        simp only [P]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [hsymm i hz, smul_smul, mul_comm]
      have h4 : T (P v) = T v - ∑ i, ⟪Ψ i, v⟫_ℂ • T (Ψ i) := by
        simp only [P, map_sub, map_sum, map_smul]
      rw [h3, h4]
      simp only [P, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, hz]
      have h5 : ∀ i, (⟪Ψ i, v⟫_ℂ • ((E i : ℂ) • Ψ i)) x =
          d x * (⟪Ψ i, v⟫_ℂ • Ψ i) x + (⟪Ψ i, v⟫_ℂ • T (Ψ i)) x := fun i ↦ by
        change ⟪Ψ i, v⟫_ℂ * ((E i : ℂ) • Ψ i) x =
          d x * (⟪Ψ i, v⟫_ℂ * Ψ i x) + ⟪Ψ i, v⟫_ℂ * T (Ψ i) x
        rw [hΨz]
        ring
      simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hPF : P v ∈ F := F.sub_mem (hWF hv) (Submodule.sum_mem _ fun i _ ↦ F.smul_mem _ (hΨF i))
    have h3 := hγ _ hPF _ h2 (hPo v)
    change (γ - ε) * ‖P v‖ ≤ ‖P (z - (ε : ℂ) • v)‖
    rw [hPsub]
    have h4 : (⟪P v, P z⟫_ℂ).re = ε * ‖P v‖ ^ 2 + (⟪P v, P z - (ε : ℂ) • P v⟫_ℂ).re := by
      rw [inner_sub_right (P v) (P z), inner_smul_right, inner_self_eq_norm_sq_to_K,
        Complex.sub_re]
      have h5 : ((ε : ℂ) * ((‖P v‖ : ℝ) : ℂ) ^ 2).re = ε * ‖P v‖ ^ 2 := by norm_cast
      have h6 : ((ε : ℂ) * (RCLike.ofReal ‖P v‖ : ℂ) ^ 2).re = ε * ‖P v‖ ^ 2 := h5
      rw [h6]
      ring
    have h5 : (⟪P v, P z - (ε : ℂ) • P v⟫_ℂ).re ≤ ‖P v‖ * ‖P z - (ε : ℂ) • P v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases (norm_nonneg (P v)).eq_or_lt with h6 | h6
    · rw [← h6, mul_zero]; positivity
    · nlinarith
  -- the inclusion, and the dimensions
  have hle : W ≤ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := fun v hv ↦ by
    have h2 : v = ∑ i, ⟪Ψ i, v⟫_ℂ • Ψ i := sub_eq_zero.1 (hPzero v hv)
    rw [h2, Fin.sum_univ_succ, hzero v hv, zero_smul, zero_add]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h2 := finrank_span_eq_card (hΨ.linearIndependent.comp _ (Fin.succ_injective m))
  rw [Fintype.card_fin] at h2
  exact hWm.trans h2.symm

end LGT

end
