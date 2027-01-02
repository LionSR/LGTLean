/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DressedState.Iteration

/-!
# Local means in a dressed state change slowly

Let `H₀` and `N` be sums of terms of range one with norms of at most `M`, and let `φ` be a state,
stationary for `H₀`, such that `φ` is also stationary for `B + i [H₀, G]` for every self-adjoint
`B` and its generator `G` of the spectral flow. A ground state with a gap has this property.

* `ManyBody.DressedState.exists_slow_state`: **for every `n` there is a number `C`, independent of
  the number of the sites, such that for every `0 ≤ η ≤ 1` there is a unitary `U` with the
  property**: in the state `X ↦ φ(U X U*)` the mean of an observable `X` on a ball of radius `r`,
  evolved with `H₀ + η N`, differs at all times `t ≤ η ^ (-n)` from `φ(X)` at most by
  `C η ‖X‖ (1 + r) ^ (2 m + 4)`.

*Proof.* Let `U` be a dressing of the order `j + 1` (`ManyBody.DressedState.exists_isDressing`),
`U (H₀ + η N) U* = H₀ + η B + η ^ (j + 1) R`. The first two terms do not change the mean. So the
derivative of the mean is at most `η ^ (j + 1)` times the norm of the commutator of the local sum
`U* R U` with the evolved observable. This grows at most like `(1 + t) ^ (m + 2)`, by the
propagation bound. The choice `j = n (m + 3)` gives the theorem. The order has to be larger than `n`
because of this growth.
-/

open Filter Finset LGT.PeriodicAverage

noncomputable section

namespace ManyBody.DressedState

open SpectralFlow

/-! ### The stationary operators of a state -/

section State

variable {A : Type*} [CStarAlgebra A]

/-- The operators `B` with `φ(B X) = φ(X B)` for all `X`. -/
def stationary (φ : A →L[ℂ] ℂ) : Submodule ℝ A where
  carrier := {B | ∀ X, φ (B * X) = φ (X * B)}
  add_mem' {B B'} h h' X := by rw [add_mul, mul_add, map_add, map_add, h X, h' X]
  zero_mem' X := by rw [zero_mul, mul_zero]
  smul_mem' c B h X := by
    rw [← Complex.coe_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h X]

theorem mem_stationary {φ : A →L[ℂ] ℂ} {B : A} : B ∈ stationary φ ↔ ∀ X, φ (B * X) = φ (X * B) :=
  Iff.rfl

theorem apply_lie_eq_zero {φ : A →L[ℂ] ℂ} {B : A} (h : B ∈ stationary φ) (X : A) :
    φ ⁅B, X⁆ = 0 := by
  rw [Ring.lie_def, map_sub, h X, sub_self]

/-- **The derivative of a mean.** -/
theorem norm_apply_flow_sub_le {φ : A →L[ℂ] ℂ} (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) {H U K R X : A}
    (hU : U ∈ unitary A) (hK : K ∈ stationary φ) (hUH : U * H * star U = K + R) {t C : ℝ}
    (ht : 0 ≤ t) (hC : ∀ u ∈ Set.Icc 0 t, ‖⁅star U * R * U, flow H u X⁆‖ ≤ C) :
    ‖φ (U * flow H t X * star U) - φ (U * X * star U)‖ ≤ C * t := by
  have hU1 := (Unitary.mem_iff.1 hU).1
  have hU2 := (Unitary.mem_iff.1 hU).2
  let f : ℝ → ℂ := fun u ↦ φ (U * flow H u X * star U)
  have hf : ∀ u, HasDerivAt f (φ (U * (Complex.I • ⁅H, flow H u X⁆) * star U)) u := fun u ↦
    (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (((hasDerivAt_flow_const H X u).const_mul U).mul_const (star U))
  have h1 : ∀ u ∈ Set.Ico 0 t, ‖φ (U * (Complex.I • ⁅H, flow H u X⁆) * star U)‖ ≤ C := by
    intro u hu
    set Z := flow H u X with hZ
    have h2 : U * ⁅H, Z⁆ * star U = ⁅K, U * Z * star U⁆ + U * ⁅star U * R * U, Z⁆ * star U := by
      have h3 : U * ⁅H, Z⁆ * star U = ⁅U * H * star U, U * Z * star U⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
        rw [← mul_assoc (star U) U, ← mul_assoc (star U) U, hU1, one_mul, one_mul]
      have h4 : U * ⁅star U * R * U, Z⁆ * star U = ⁅R, U * Z * star U⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
        rw [← mul_assoc U (star U) (R * _), hU2, one_mul, mul_one]
      rw [h3, h4, hUH, Ring.lie_def, Ring.lie_def, Ring.lie_def]
      noncomm_ring
    rw [mul_smul_comm, smul_mul_assoc, map_smul, norm_smul, Complex.norm_I, one_mul, h2, map_add,
      apply_lie_eq_zero hK, zero_add]
    refine (hφ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU), CStarRing.norm_mem_unitary_mul _ hU]
    exact hC u ⟨hu.1, hu.2.le⟩
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := 0) (b := t)
    (fun u _ ↦ (hf u).hasDerivWithinAt) h1 t ⟨ht, le_rfl⟩
  rw [sub_zero] at h2
  simpa only [f, flow_zero] using h2

end State

/-! ### The theorem -/

/-- The constant of the change of a mean, per power of `η` and of the time. -/
def driftConst (D : ℝ) (m : ℕ) (M : ℝ) (p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  8 * D * ((constants D m M p s j).conj (m + 2) *
    (constants D m M p s j).rest (m + 2 + (constants D m M p s j).loss)) *
      (1 + 2 ^ (m + 3) * rangeOneConst D m (2 * M) (m + 2))

/-- The constant of the lifetime of the order `n`. -/
def lifetimeConst (D : ℝ) (m : ℕ) (M : ℝ) (p : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  (constants D m M p s (n * (m + 3))).near +
    2 ^ (m + 3) * driftConst D m M p s (n * (m + 3))

theorem driftConst_nonneg {D : ℝ} (hD : 0 ≤ D) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (p : ℕ) (s : ℝ)
    (j : ℕ) : 0 ≤ driftConst D m M p s j := by
  obtain ⟨-, h1, h2, -⟩ := constants_nonneg hD m hM p s j
  have h3 := h1 (m + 2 + (constants D m M p s j).loss)
  have h4 := h2 (m + 2)
  have h5 := rangeOneConst_nonneg hD m (M := 2 * M) (by positivity) (m + 2)
  unfold driftConst
  positivity

theorem lifetimeConst_nonneg {D : ℝ} (hD : 0 ≤ D) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (p : ℕ) (s : ℝ)
    (n : ℕ) : 0 ≤ lifetimeConst D m M p s n :=
  add_nonneg (constants_nonneg hD m hM p s _).2.2.2
    (mul_nonneg (by positivity) (driftConst_nonneg hD m hM p s _))

variable {V A : Type*} [Fintype V] [CStarAlgebra A] [FiniteDimensional ℂ A] {𝔄 : LocalNet ℂ V A}
  {D : ℝ} {m : ℕ} {g : Geometry V D m} {M : ℝ} {p : ℕ} {s : ℝ} {T W : V → A} {φ : A →L[ℂ] ℂ}

/-- **The drift of a local mean in a dressed state.** -/
theorem IsDressing.norm_drift_le (hD : 0 ≤ D) (hM : 0 ≤ M) (hT : IsLocal 𝔄 g M T)
    (hW : IsLocal 𝔄 g M W) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (hst : ∑ x, T x ∈ stationary φ) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) {j : ℕ} {U : A}
    (hU : IsDressing 𝔄 g (stationary φ) (∑ x, T x) (∑ x, W x) η j (constants D m M p s j) U)
    {x : V} {r : ℕ} {X : A} (hXs : IsSelfAdjoint X) (hX : X ∈ 𝔄.region (g.ball x r)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖φ (U * flow (∑ x, T x + η • ∑ x, W x) t X * star U) - φ (U * X * star U)‖ ≤
      η ^ (j + 1) * driftConst D m M p s j * (1 + t) ^ (m + 3) * ‖X‖ * (1 + r) ^ (2 * m + 4) := by
  obtain ⟨B, R, hB, hB𝒱, hR, hUH⟩ := hU.exists_eq
  have hH : IsLocal 𝔄 g (2 * M) fun x ↦ T x + η • W x := by
    refine ⟨fun x ↦ (hT.selfAdjoint x).add ((IsSelfAdjoint.all η).smul (hW.selfAdjoint x)),
      fun x ↦ add_mem (hT.mem x) ?_, fun x ↦ (norm_add_le _ _).trans ?_⟩
    · rw [← Complex.coe_smul]
      exact Subalgebra.smul_mem _ (hW.mem x) _
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, two_mul]
      exact add_le_add (hT.norm_le x)
        ((mul_le_of_le_one_left (norm_nonneg _) hη1).trans (hW.norm_le x))
  have hHe : ∑ x, T x + η • ∑ x, W x = ∑ x, (T x + η • W x) := by
    rw [sum_add_distrib, smul_sum]
  set H := ∑ x, T x + η • ∑ x, W x with hHd
  have h2M : 0 ≤ 2 * M := by positivity
  have hc0 := rangeOneConst_nonneg hD m h2M
  set c := rangeOneConst D m (2 * M) with hcd
  have hsh : HasShells 𝔄 g Set.univ c H := hHe ▸ hasShells_of_range_one hD h2M hH
  set C := constants D m M p s j with hCd
  have hV := hU.conj _ _ hR
  have hp0 : ∀ u : ℝ, (1 : ℝ) ≤ 1 + |u| := fun u ↦ by linarith [abs_nonneg u]
  have key : ∀ u ∈ Set.Icc 0 t, ‖⁅star U * (η ^ (j + 1) • R) * U, flow H u X⁆‖ ≤
      η ^ (j + 1) * driftConst D m M p s j * (1 + t) ^ (m + 2) * ‖X‖ * (1 + r) ^ (2 * m + 4) := by
    intro u hu
    have h1 := (isLocAt_of_mem hXs hX).flow hc0 hsh (Set.mem_univ u)
    have h2 := hV.norm_lie_le hD h1
    have h3 : ⁅star U * (η ^ (j + 1) • R) * U, flow H u X⁆ =
        η ^ (j + 1) • ⁅star U * R * U, flow H u X⁆ := by
      rw [mul_smul_comm, smul_mul_assoc, real_smul_lie]
    have h4 : averageConst c (fun k ↦ (1 + |u|) ^ k) (m + 2) ≤
        (1 + 2 ^ (m + 3) * c (m + 2)) * (1 + t) ^ (m + 2) := by
      have h5 : (1 + |u|) ^ (m + 2) ≤ (1 + t) ^ (m + 2) := by
        rw [abs_of_nonneg hu.1]
        have := hu.1
        have := hu.2
        gcongr
      have h6 : (1 : ℝ) ≤ (1 + t) ^ (m + 2) := one_le_pow₀ (by linarith)
      have h7 := hc0 (m + 2)
      calc _ = 1 + 2 ^ (m + 3) * c (m + 2) * (1 + |u|) ^ (m + 2) := by
            rw [averageConst, pow_zero]
            ring
        _ ≤ (1 + t) ^ (m + 2) + 2 ^ (m + 3) * c (m + 2) * (1 + t) ^ (m + 2) := by gcongr
        _ = _ := by ring
    have hr0 : 0 ≤ C.conj (m + 2) * C.rest (m + 2 + C.loss) :=
      mul_nonneg ((constants_nonneg hD m hM p s j).2.2.1 _) ((constants_nonneg hD m hM p s j).2.1 _)
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ η ^ (j + 1) * (8 * D * (C.conj (m + 2) * C.rest (m + 2 + C.loss)) *
          ((1 + 2 ^ (m + 3) * c (m + 2)) * (1 + t) ^ (m + 2) *
            (‖X‖ * (1 + (r : ℝ)) ^ (m + 2 + m + 2)))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          gcongr
      _ = _ := by
          rw [driftConst, show m + 2 + m + 2 = 2 * m + 4 by ring]
          ring
  have hK : ∑ x, T x + η • B ∈ stationary φ :=
    (stationary φ).add_mem hst ((stationary φ).smul_mem η hB𝒱)
  refine (norm_apply_flow_sub_le hφ hU.mem_unitary hK hUH ht key).trans ?_
  have h5 := driftConst_nonneg hD m hM p s j
  calc _ ≤ η ^ (j + 1) * driftConst D m M p s j * (1 + t) ^ (m + 2) * ‖X‖ *
        (1 + r) ^ (2 * m + 4) * (1 + t) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Local means in a dressed state change slowly**: for every `n` the change is at most of the
order `η` until the time `η ^ (-n)`, uniformly in the number of the sites. -/
theorem exists_slow_state (hD : 0 ≤ D) (hM : 0 ≤ M) (hp : 1 ≤ p) (hs : 0 < s)
    (hT : IsLocal 𝔄 g M T) (hW : IsLocal 𝔄 g M W) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖)
    (hst : ∑ x, T x ∈ stationary φ)
    (hgap : ∀ B, IsSelfAdjoint B →
      B + Complex.I • ⁅∑ x, T x, generator p s (∑ x, T x) B⁆ ∈ stationary φ)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (n : ℕ) :
    ∃ U ∈ unitary A, ∀ (x : V) (r : ℕ) (X : A), IsSelfAdjoint X → X ∈ 𝔄.region (g.ball x r) →
      ∀ t : ℝ, 0 ≤ t → η ^ n * t ≤ 1 →
        ‖φ (U * flow (∑ x, T x + η • ∑ x, W x) t X * star U) - φ X‖ ≤
          lifetimeConst D m M p s n * η * ‖X‖ * (1 + r) ^ (2 * m + 4) := by
  obtain ⟨U, hU⟩ := exists_isDressing hD hM hp hs hT hW hgap hη hη1 (n * (m + 3))
  refine ⟨U, hU.mem_unitary, fun x r X hXs hX t ht htn ↦ ?_⟩
  have h1 := hU.norm_drift_le hD hM hT hW hφ hst hη hη1 hXs hX ht
  have h2 := hU.near _ x X (isLocAt_of_mem hXs hX)
  have h3 : ‖φ (U * X * star U) - φ X‖ ≤ η * ((constants D m M p s (n * (m + 3))).near *
      (‖X‖ * (1 + r) ^ (m + 2))) := by
    rw [← map_sub]
    exact (hφ _).trans h2
  have h4 : η ^ (n * (m + 3)) * (1 + t) ^ (m + 3) ≤ 2 ^ (m + 3) := by
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := pow_le_one₀ hη hη1 (n := n)
    linarith
  have h5 := driftConst_nonneg hD m hM p s (n * (m + 3))
  have h6 := (constants_nonneg hD m hM p s (n * (m + 3))).2.2.2
  have h7 : (1 + (r : ℝ)) ^ (m + 2) ≤ (1 + (r : ℝ)) ^ (2 * m + 4) :=
    pow_le_pow_right₀ (by simp) (by omega)
  rw [← sub_add_sub_cancel _ (φ (U * X * star U))]
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
  calc _ = η * driftConst D m M p s (n * (m + 3)) * (η ^ (n * (m + 3)) * (1 + t) ^ (m + 3)) *
        ‖X‖ * (1 + r) ^ (2 * m + 4) + η * ((constants D m M p s (n * (m + 3))).near *
          (‖X‖ * (1 + r) ^ (m + 2))) := by ring
    _ ≤ η * driftConst D m M p s (n * (m + 3)) * 2 ^ (m + 3) *
        ‖X‖ * (1 + r) ^ (2 * m + 4) + η * ((constants D m M p s (n * (m + 3))).near *
          (‖X‖ * (1 + r) ^ (2 * m + 4))) := by gcongr
    _ = _ := by
        rw [lifetimeConst]
        ring

end ManyBody.DressedState

end
