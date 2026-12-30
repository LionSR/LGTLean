/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandCovariance

/-!
# The phase of a symmetry on the ground state does not depend on the coupling

Let `H_s = d + s T`, `0 ≤ s ≤ 1`, with `d ≥ 0` on `ℓ²(X)` and `T` bounded, have for every `s` a
ground state `Ψ_s` on a subspace `F` with a gap of at least `Δ > 0`, the same for all `s`, and let
an isometry `C` multiply every `Ψ_s` by a phase `z_s`. If `C` fixes a vector `Ω` of `F` with
`d Ω = 0`, then `z_1 = 1` (`LGT.eq_one_of_uniform_gap`).

*Proof.* If the ground states for two couplings are orthogonal, the one with the smaller energy
violates the gap above the other one, unless `|s - s'| ‖T‖ ≥ Δ`. So for close couplings they are
not orthogonal, and then the phases are equal. At `s = 0` the ground state is not orthogonal to `Ω`.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

variable {X : Type*} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ} {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- A lower bound on the orthogonal complement of a finite family of
eigenvectors also holds on vectors orthogonal just to the eigenvectors
in the family below the proposed bound. -/
theorem le_inner_of_orthogonal_low (hT : IsSelfAdjoint T) {I : Type*} [Finite I] {Ψ : I → ℓ²(X, ℂ)}
    {E : I → ℝ} {e : ℝ} (hΨF : ∀ k, Ψ k ∈ F) (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ k x, (d x : ℂ) * Ψ k x + T (Ψ k) x = E k * Ψ k x)
    (hgap : ∀ w ∈ F, ∀ y : ℓ²(X, ℂ), (∀ x, y x = (d x : ℂ) * w x + T w x) →
      (∀ k, ⟪Ψ k, w⟫_ℂ = 0) → e * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re) {w y : ℓ²(X, ℂ)} (hw : w ∈ F)
    (hw0 : ∀ k, E k < e → ⟪Ψ k, w⟫_ℂ = 0) (hy : ∀ x, y x = (d x : ℂ) * w x + T w x) :
    e * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re := by
  let := Fintype.ofFinite I
  set c : I → ℂ := fun k ↦ ⟪Ψ k, w⟫_ℂ with hc
  set v := ∑ k, c k • Ψ k with hv
  set v' := ∑ k, ((E k : ℂ) * c k) • Ψ k with hv'
  set w' := w - v with hw'
  have h1 : ∀ k, ⟪Ψ k, w'⟫_ℂ = 0 := fun k ↦ by
    rw [hw', inner_sub_right, hv, hΨ.inner_right_fintype, sub_self]
  have h2 : ∀ x, (y - v') x = (d x : ℂ) * w' x + T w' x := fun x ↦ by
    have h3 : (d x : ℂ) * v x + T v x = v' x := by
      simp only [hv, hv', map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination c k * hE k x
    rw [hw', map_sub, lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply,
      Pi.sub_apply, hy, ← h3]
    ring
  have h4 := hgap w' (F.sub_mem hw (F.sum_mem fun k _ ↦ F.smul_mem _ (hΨF k))) _ h2 h1
  have h6 : ∀ k, ⟪Ψ k, y - v'⟫_ℂ = 0 := fun k ↦ by
    rw [← inner_energy_comm hT (z := (E k : ℂ) • Ψ k) (fun x ↦ (hE k x).symm) h2,
      inner_smul_left, h1, mul_zero]
  have h5 : ∀ (a : I → ℂ) (u : ℓ²(X, ℂ)), (∀ k, ⟪Ψ k, u⟫_ℂ = 0) →
      ⟪∑ k, a k • Ψ k, u⟫_ℂ = 0 := fun a u hu ↦ by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [inner_smul_left, hu, mul_zero]
  have h7 : ⟪w', v'⟫_ℂ = 0 := by rw [← inner_conj_symm, hv', h5 _ _ h1, map_zero]
  have h8 : ⟪w', v⟫_ℂ = 0 := by rw [← inner_conj_symm, hv, h5 _ _ h1, map_zero]
  have h9 : ⟪v, v'⟫_ℂ = ((∑ k, E k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv, hv', hΨ.inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [← Complex.conj_mul']
    ring
  have h10 : ‖v‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := by
    have h : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((∑ k, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      have h' : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      rw [h', hv, hΨ.inner_sum, Complex.ofReal_sum]
      simp only [Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun k _ ↦ Complex.conj_mul' _
    exact_mod_cast h
  have hwv : w = w' + v := (sub_add_cancel w v).symm
  have h11 : ‖w‖ ^ 2 = ‖w'‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hwv, @norm_add_sq ℂ, h8]
    simp
  have h12 : ⟪w, y⟫_ℂ = ⟪w', y - v'⟫_ℂ + ⟪v, v'⟫_ℂ := by
    have h13 : ⟪v, y - v'⟫_ℂ = 0 := h5 _ _ h6
    have h14 : y = (y - v') + v' := (sub_add_cancel y v').symm
    conv_lhs => rw [hwv, h14]
    rw [inner_add_left, inner_add_right, inner_add_right, h7, h13, add_zero, zero_add]
  have h15 : e * ∑ k, ‖c k‖ ^ 2 ≤ ∑ k, E k * ‖c k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases lt_or_ge (E k) e with hk | hk
    · simp [hc, hw0 k hk]
    · exact mul_le_mul_of_nonneg_right hk (by positivity)
  rw [h11, h12, h9, Complex.add_re, Complex.ofReal_re, h10]
  linarith

/-- **The gap above the lowest of finitely many eigenvectors.** Let `H = d + T` have orthonormal
eigenvectors `Ψ_0, …, Ψ_m` in `F`, those with `k ≠ 0` with at least the energy `e`, and let the
energy be at least `e` on the vectors of `F` that are orthogonal to all of them. Then it is at least
`e` on the vectors of `F` that are orthogonal to `Ψ_0`. -/
theorem le_inner_of_orthogonal_zero (hT : IsSelfAdjoint T) {m : ℕ} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)}
    {E : Fin (m + 1) → ℝ} {e : ℝ} (hΨF : ∀ k, Ψ k ∈ F) (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ k x, (d x : ℂ) * Ψ k x + T (Ψ k) x = E k * Ψ k x) (he : ∀ k, k ≠ 0 → e ≤ E k)
    (hgap : ∀ w ∈ F, ∀ y : ℓ²(X, ℂ), (∀ x, y x = (d x : ℂ) * w x + T w x) →
      (∀ k, ⟪Ψ k, w⟫_ℂ = 0) → e * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re) {w y : ℓ²(X, ℂ)} (hw : w ∈ F)
    (hw0 : ⟪Ψ 0, w⟫_ℂ = 0) (hy : ∀ x, y x = (d x : ℂ) * w x + T w x) :
    e * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re := by
  refine le_inner_of_orthogonal_low hT hΨF hΨ hE hgap hw (fun k hk ↦ ?_) hy
  have h : k = 0 := by
    by_contra hn
    exact (he k hn).not_gt hk
  subst k
  exact hw0

/-- **A ground state with a gap on a subspace, and the phase of a symmetry on it**: `Ψ` is a unit
vector of `F` with `(d + T) Ψ = E Ψ`, the energy of the vectors of `F` that are orthogonal to `Ψ` is
at least `E + Δ`, and `C Ψ = z Ψ`. -/
structure IsPhaseState (F : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (Δ : ℝ) (Ψ : ℓ²(X, ℂ)) (E : ℝ) (z : ℂ) : Prop where
  mem : Ψ ∈ F
  norm_eq_one : ‖Ψ‖ = 1
  eigen : ∀ x, (d x : ℂ) * Ψ x + T Ψ x = E * Ψ x
  gap : ∀ w ∈ F, ⟪Ψ, w⟫_ℂ = 0 → ∀ y : ℓ²(X, ℂ), (∀ x, y x = (d x : ℂ) * w x + T w x) →
    (E + Δ) * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re
  phase : C Ψ = z • Ψ

/-- An eigenvector for a nearby operator, with an energy that is not larger, is not orthogonal to
the ground state. -/
theorem IsPhaseState.inner_ne_zero {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Δ E E' : ℝ} {Ψ Ψ' : ℓ²(X, ℂ)}
    {z : ℂ} (h : IsPhaseState F d T C Δ Ψ E z) (hF : Ψ' ∈ F) (h1 : ‖Ψ'‖ = 1)
    (hE : ∀ x, (d x : ℂ) * Ψ' x + T' Ψ' x = E' * Ψ' x) (hEE : E' ≤ E) (hTT : ‖T - T'‖ < Δ) :
    ⟪Ψ, Ψ'⟫_ℂ ≠ 0 := by
  intro h0
  have h2 := h.gap Ψ' hF h0 ((E' : ℂ) • Ψ' + (T - T') Ψ') fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hE,
      _root_.sub_apply, lp.coeFn_sub, Pi.sub_apply]
    ring
  have h3 : (⟪Ψ', (T - T') Ψ'⟫_ℂ).re ≤ ‖T - T'‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h4 := (T - T').le_opNorm Ψ'
    rw [h1, mul_one] at h4
    rwa [h1, one_mul]
  rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1, Complex.add_re] at h2
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re] at h2
  linarith

/-- The phases of an isometry on two vectors that are not orthogonal are equal. -/
theorem phase_eq_of_inner_ne_zero {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hC : ∀ u v, ⟪C u, C v⟫_ℂ = ⟪u, v⟫_ℂ) {Ψ Ψ' : ℓ²(X, ℂ)} {z z' : ℂ} (h : C Ψ = z • Ψ)
    (h' : C Ψ' = z' • Ψ') (h0 : ⟪Ψ, Ψ'⟫_ℂ ≠ 0) : z = z' := by
  have h1 := hC Ψ Ψ
  have h2 := hC Ψ Ψ'
  rw [h, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  rw [h, h', inner_smul_left, inner_smul_right, ← mul_assoc] at h2
  have h3 : ⟪Ψ, Ψ⟫_ℂ ≠ 0 := fun h3 ↦ h0 (by rw [inner_self_eq_zero.1 h3, inner_zero_left])
  have h4 : starRingEnd ℂ z * z = 1 := mul_right_cancel₀ h3 (by rw [h1, one_mul])
  have h5 : starRingEnd ℂ z * z' = 1 := mul_right_cancel₀ h0 (by rw [h2, one_mul])
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h4) (h4.trans h5.symm)

/-- **The phase of a symmetry on the ground state does not depend on the coupling.** Let `d ≥ 0`,
let `C` be an isometry, and suppose that for all `0 ≤ s ≤ 1` the operator `d + s T` has on `F` a
ground state on which `C` is a phase, with a gap of at least `Δ > 0`. If `C` fixes a vector `Ω ∈ F`
of norm one with `d Ω = 0`, then `C` fixes the ground state of `d + T`. -/
theorem eq_one_of_uniform_gap (hd : ∀ x, 0 ≤ d x) {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hC : ∀ u v, ⟪C u, C v⟫_ℂ = ⟪u, v⟫_ℂ) {Δ : ℝ} (hΔ : 0 < Δ)
    (H : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃ Ψ E z, IsPhaseState F d ((s : ℂ) • T) C Δ Ψ E z)
    {Ω : ℓ²(X, ℂ)} (hΩ : Ω ∈ F) (hΩ1 : ‖Ω‖ = 1) (hdΩ : ∀ x, (d x : ℂ) * Ω x = 0) (hCΩ : C Ω = Ω)
    {Ψ : ℓ²(X, ℂ)} {E : ℝ} {z : ℂ} (h : IsPhaseState F d T C Δ Ψ E z) : z = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖T‖ / Δ)
  have hn0 : (0 : ℝ) < n := (div_nonneg (norm_nonneg _) hΔ.le).trans_lt hn
  have key : ∀ k : ℕ, k ≤ n → ∀ Ψ E z,
      IsPhaseState F d (((k / n : ℝ) : ℂ) • T) C Δ Ψ E z → z = 1 := by
    intro k
    induction k with
    | zero =>
      intro _ Ψ E z h
      have h0 : (((0 : ℕ) / n : ℝ) : ℂ) • T = 0 := by simp
      rw [h0] at h
      have hE : 0 ≤ E := by
        have h1 : ((E : ℂ)) = ⟪Ψ, (E : ℂ) • Ψ⟫_ℂ := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
          simp
        have h2 : E = (⟪Ψ, (E : ℂ) • Ψ⟫_ℂ).re := by rw [← h1, Complex.ofReal_re]
        rw [h2, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
        refine tsum_nonneg fun x ↦ ?_
        have h3 := h.eigen x
        rw [_root_.zero_apply, lp.coeFn_zero, Pi.zero_apply, add_zero] at h3
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h3, RCLike.inner_apply, mul_assoc,
          Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_nonneg (hd x) (Complex.normSq_nonneg _)
      refine phase_eq_of_inner_ne_zero hC h.phase (hCΩ.trans (one_smul ℂ Ω).symm)
        (h.inner_ne_zero (T' := 0) (E' := 0) hΩ hΩ1 (fun x ↦ ?_) hE (by simpa using hΔ))
      rw [hdΩ, _root_.zero_apply, lp.coeFn_zero]
      simp
    | succ k ih =>
      intro hk Ψ E z h
      obtain ⟨Ψ', E', z', h'⟩ := H (k / n) (by positivity)
        ((div_le_one hn0).2 (by exact_mod_cast (Nat.le_succ k).trans hk))
      have hz' := ih ((Nat.le_succ k).trans hk) _ _ _ h'
      have h1 : ‖(((k + 1 : ℕ) / n : ℝ) : ℂ) • T - ((k / n : ℝ) : ℂ) • T‖ < Δ := by
        rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Nat.cast_succ,
          ← sub_div, add_sub_cancel_left, Real.norm_of_nonneg (by positivity), one_div,
          inv_mul_lt_iff₀ hn0]
        exact (div_lt_iff₀ hΔ).1 hn
      rcases le_total E' E with hE | hE
      · exact (phase_eq_of_inner_ne_zero hC h.phase h'.phase
          (h.inner_ne_zero h'.mem h'.norm_eq_one h'.eigen hE h1)).trans hz'
      · exact (phase_eq_of_inner_ne_zero hC h'.phase h.phase (h'.inner_ne_zero h.mem h.norm_eq_one
          h.eigen hE (by rwa [norm_sub_rev]))).symm.trans hz'
  refine key n le_rfl Ψ E z ?_
  rwa [div_self hn0.ne', Complex.ofReal_one, one_smul]

end LGT

end
