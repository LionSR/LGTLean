/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusLower
import LGTLean.Models.Digitization.TorusWave

/-!
# The levels of `ℤ_N` lattice gauge theory converge to those of `U(1)`

On a finite set of links let `H_N = (a N² / 2) ∑_l (2 - P_l - P_lᴴ) + S` be the Hamiltonian of the
`ℤ_N` theory and `H = -(a / 2) ∑_l ∂_l² + S` the Kogut–Susskind Hamiltonian of `U(1)`, with angles in
units of `2 π` and the same continuous potential `S ≥ 0`, for instance the sum of the plaquette
terms. Then every min-max level of `H_N` converges to that of `H` as `N → ∞`, with Gauss's law at any
set `W` of vertices (`LGT.Digitization.tendsto_gridLevel`), in particular for the plaquette terms
(`LGT.Digitization.tendsto_gridLevel_plaquette`) and without Gauss's law, `W = ∅`
(`LGT.Digitization.tendsto_gridLevel_empty`).

The levels are the min-max values of the energy forms over gauge-invariant functions, all of them
for `ℤ_N` and the `C¹` ones for `U(1)`. The functions are real; the Hamiltonians have real
coefficients, so this does not change the min-max values. No rate is given and the lattice is fixed.
No source with a precise statement and a proof was found (`docs/conjectures/`).

The upper bound samples `C¹` functions at the grid points. The lower bound interpolates functions on
the grid without a gain of energy (`LGT.Digitization.exists_gaugeInterpolation`).
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

open Orbifold

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] {s t : L → V} {W : Set V}
  {a : ℝ} {S : UnitAddTorus L → ℝ}

/-- **The levels of the `U(1)` theory** with coupling `a`, potential `S` and Gauss's law at the
vertices of `W`. -/
def circleLevel (s t : L → V) (W : Set V) (a : ℝ) (S : UnitAddTorus L → ℝ) (k : ℕ) : ℝ :=
  minMax {φ : UnitAddTorus L → ℝ | IsC1 φ ∧ IsGaugeInvariant s t W φ} (circleForm a S) circleNorm k

/-- **The levels of the `ℤ_N` theory** with coupling `a`, potential `S` and Gauss's law at the
vertices of `W`. -/
def gridLevel (s t : L → V) (W : Set V) (a : ℝ) (S : UnitAddTorus L → ℝ) (N : ℕ) [NeZero N]
    (k : ℕ) : ℝ :=
  minMax {f : (L → ZMod N) → ℝ | IsGaugeInvariant s t W f} (gridForm a S) gridNorm k

theorem IsQuadratic.mono {X : Type*} {𝒜 𝒜' : Set (X → ℝ)} {q : (X → ℝ) → ℝ}
    {B : (X → ℝ) → (X → ℝ) → ℝ} (h : IsQuadratic 𝒜 q B) (h' : 𝒜' ⊆ 𝒜) : IsQuadratic 𝒜' q B :=
  ⟨h.nonneg, h.const_mul, fun c φ hφ ↦ h.combo c φ fun i ↦ h' (hφ i)⟩

/-- The electric energy is at most the energy. -/
theorem hopEnergy_le {N : ℕ} [NeZero N] (ha : 0 < a) (hS : ∀ y, 0 ≤ S y)
    (f : (L → ZMod N) → ℝ) : hopEnergy f ≤ 2 / a * gridForm a S f := by
  have h1 : a / 2 * hopEnergy f ≤ gridForm a S f := by
    rw [hopEnergy, ← gridMean_sum, ← gridMean_const_mul]
    exact gridMean_mono fun x ↦ le_add_of_nonneg_right (mul_nonneg (hS _) (sq_nonneg _))
  calc hopEnergy f = 2 / a * (a / 2 * hopEnergy f) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The norm of a function near a step function. -/
theorem gridNorm_le {N : ℕ} [NeZero N] {φ : UnitAddTorus L → ℝ} (hφ : Continuous φ)
    (f : (L → ZMod N) → ℝ) {η : ℝ} (hη : 0 < η) :
    gridNorm f ≤ (1 + η) * circleNorm φ + (1 + 1 / η) * ∫ y, (φ y - f (cell N y)) ^ 2 := by
  have hF : Integrable fun y ↦ f (cell N y) ^ 2 := integrable_comp_cell fun x ↦ f x ^ 2
  have hφ2 : Integrable fun y ↦ φ y ^ 2 := integrable_of_continuous (hφ.pow 2)
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace φ).exists_bound_of_continuous hφ
  have hd : Integrable fun y ↦ (φ y - f (cell N y)) ^ 2 := by
    refine Integrable.of_bound ((hφ.measurable.sub (measurable_comp_cell f)).pow_const
      2).aestronglyMeasurable ((C + ∑ x, ‖f x‖) ^ 2) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hC y) (abs_comp_cell_le f y))) 2
  have e : gridNorm f = ∫ y, f (cell N y) ^ 2 := (integral_cell fun x ↦ f x ^ 2).symm
  rw [e, circleNorm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hφ2.const_mul _) (hd.const_mul _)]
  refine integral_mono hF ((hφ2.const_mul _).add (hd.const_mul _)) fun y ↦ ?_
  change f (cell N y) ^ 2 ≤ (1 + η) * φ y ^ 2 + (1 + 1 / η) * (φ y - f (cell N y)) ^ 2
  set u := φ y
  set v := u - f (cell N y) with hv
  have h1 : f (cell N y) = u - v := by rw [hv]; ring
  rw [h1]
  have h2 : (1 + η) * u ^ 2 + (1 + 1 / η) * v ^ 2 - (u - v) ^ 2 = (η * u + v) ^ 2 / η := by
    field_simp; ring
  have h3 : 0 ≤ (η * u + v) ^ 2 / η := by positivity
  linarith

/-- **The interpolation loses almost no norm and gains almost no energy.** -/
theorem eventually_interpolation (ha : 0 < a) (hS : ∀ y, 0 ≤ S y) (hSc : Continuous S)
    (hSi : IsGaugeInvariant s t W S) {ω Λ : ℝ} (hω : 0 < ω) (hΛ : 0 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop, ∃ J : ((L → ZMod (m + 1)) → ℝ) →ₗ[ℝ] (UnitAddTorus L → ℝ),
      ∀ f, IsGaugeInvariant s t W f → (IsC1 (J f) ∧ IsGaugeInvariant s t W (J f)) ∧
        (gridForm a S f ≤ Λ * gridNorm f → (1 - ω) * gridNorm f ≤ circleNorm (J f) ∧
          circleForm a S (J f) ≤ (1 + ω) * gridForm a S f + ω * gridNorm f) := by
  obtain ⟨δ, hδ, h⟩ := exists_uniform_shift hSc (half_pos hω)
  have hη : 0 < ω / 2 := half_pos hω
  set K : ℝ := (1 + 1 / (ω / 2)) * (interpolationConst L * (2 / a * Λ)) with hK
  have hlim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hl1 : Tendsto (fun m : ℕ ↦ 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hlim.const_mul 2
  have hl2 : Tendsto (fun m : ℕ ↦ K * (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  filter_upwards [hl1.eventually (gt_mem_nhds hδ), hl2.eventually (gt_mem_nhds hη)] with m h1 h2
  have h2N : (2 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ δ := by
    push_cast
    calc (2 : ℝ) / (m + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
      _ ≤ δ := h1.le
  obtain ⟨J, hJ⟩ := exists_gaugeInterpolation (N := m + 1) (s := s) (t := t) (W := W) ha.le hS hSc
    hSi (ω₀ := ω / 2) fun y σ hσ ↦ h _ h2N y σ hσ
  refine ⟨J, fun f hf ↦ ?_⟩
  obtain ⟨j1, j2, j3, j4⟩ := hJ f hf
  refine ⟨⟨j1, j2⟩, fun hΛf ↦ ⟨?_, ?_⟩⟩
  · have hN0 : 0 ≤ gridNorm f := gridMean_nonneg fun _ ↦ sq_nonneg _
    have e1 := gridNorm_le j1.continuous f hη
    have e2 : ∫ y, (J f y - f (cell (m + 1) y)) ^ 2 ≤ interpolationConst L *
        ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (2 / a * (Λ * gridNorm f))) := by
      refine j4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hopEnergy_le ha hS f).trans (mul_le_mul_of_nonneg_left hΛf (by positivity)))
          (by positivity)) interpolationConst_nonneg)
    have e3 : (1 + 1 / (ω / 2)) * (interpolationConst L *
        ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (2 / a * (Λ * gridNorm f)))) =
          K * (1 / ((m : ℝ) + 1)) ^ 2 * gridNorm f := by
      have e : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ = (1 / ((m : ℝ) + 1)) ^ 2 := by
        push_cast; rw [one_div, inv_pow]
      rw [hK, e]; ring
    have e4 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 + 1 / (ω / 2) by positivity)
    rw [e3] at e4
    have e5 := mul_le_mul_of_nonneg_right h2.le hN0
    have e6 : (1 - ω / 2) * gridNorm f ≤ (1 + ω / 2) * circleNorm (J f) := by linarith
    have e7 : (1 + ω / 2) * ((1 - ω) * gridNorm f) ≤ (1 + ω / 2) * circleNorm (J f) := by
      nlinarith [mul_nonneg (sq_nonneg ω) hN0]
    exact le_of_mul_le_mul_left e7 (by positivity)
  · have hq0 : 0 ≤ gridForm a S f := (isQuadratic_gridForm univ ha.le hS).nonneg f
    nlinarith [mul_nonneg hω.le hq0]

/-- **The levels of the `ℤ_N` theory converge to those of the `U(1)` theory.** On a finite lattice,
for every coupling `a > 0`, every continuous gauge-invariant potential `S ≥ 0` and Gauss's law at
the vertices of `W`, the `k`-th min-max level of the `ℤ_N` Hamiltonian converges to that of the
`U(1)` Kogut–Susskind Hamiltonian as `N → ∞`. The hypothesis is that some nonzero integer combination
of links has no boundary in `W`, for instance a plaquette; otherwise the invariant functions of
`U(1)` may be constant and have no level with `k ≥ 1`. -/
theorem tendsto_gridLevel [DecidableEq V] (ha : 0 < a) (hS : ∀ y, 0 ≤ S y) (hSc : Continuous S)
    (hSi : IsGaugeInvariant s t W S) (hp : ∃ p : L → ℤ, p ≠ 0 ∧ IsCycle s t W p) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ gridLevel s t W a S (m + 1) k) atTop (𝓝 (circleLevel s t W a S k)) := by
  have hq := (isQuadratic_circleForm ha.le hS hSc).mono
    (𝒜' := {φ : UnitAddTorus L → ℝ | IsC1 φ ∧ IsGaugeInvariant s t W φ}) fun φ h ↦ h.1
  have hn := (isQuadratic_circleNorm (L := L)).mono
    (𝒜' := {φ : UnitAddTorus L → ℝ | IsC1 φ ∧ IsGaugeInvariant s t W φ}) fun φ h ↦ h.1
  refine tendsto_minMax (Y := fun m ↦ L → ZMod (m + 1)) hq hn
    (𝒜' := fun m ↦ {f : (L → ZMod (m + 1)) → ℝ | IsGaugeInvariant s t W f})
    (fun m ↦ isQuadratic_gridForm _ ha.le hS) (fun m ↦ isQuadratic_gridNorm _)
    (fun m _ c f hf ↦ IsGaugeInvariant.combo c hf) (fun m ↦ sample (m + 1))
    (fun m φ hφ ↦ hφ.2.sample) (fun φ hφ φ' hφ' ↦ tendsto_gridBilin_sample hSc hφ.1 hφ'.1)
    (fun φ hφ φ' hφ' ↦ tendsto_gridMean_mul_sample hφ.1 hφ'.1)
    (fun ω Λ hω hΛ ↦ eventually_interpolation ha hS hSc hSi hω hΛ) ?_
  obtain ⟨p, hp0, hp⟩ := hp
  have hinv := isGaugeInvariant_wilsonCos hp
  obtain ⟨e, he⟩ := exists_isTrial_of_isQuadratic hq hn (k := k)
    (φ := fun (i : Fin (k + 1)) y ↦ wilsonCos p y ^ (i : ℕ))
    (fun i ↦ ⟨(isC1_wilsonCos p).pow i, fun g y ↦ by
      change wilsonCos p (y + coboundary s t W g) ^ (i : ℕ) = wilsonCos p y ^ (i : ℕ)
      rw [hinv g y]⟩)
    fun c hc ↦ circleNorm_combo_pow_pos (isC1_wilsonCos p).continuous
      (infinite_range_wilsonCos hp0) hc
  exact ⟨e, _, he⟩

/-- **Without Gauss's law**: every level converges for every continuous potential `S ≥ 0` on at
least one link. -/
theorem tendsto_gridLevel_empty [Nonempty L] [DecidableEq V] (ha : 0 < a) (hS : ∀ y, 0 ≤ S y)
    (hSc : Continuous S) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ gridLevel s t ∅ a S (m + 1) k) atTop (𝓝 (circleLevel s t ∅ a S k)) :=
  tendsto_gridLevel ha hS hSc (isGaugeInvariant_empty S)
    ⟨1, one_ne_zero, fun _ h ↦ absurd h (notMem_empty _)⟩ k

/-- The plaquette terms `∑_p κ_p (1 - cos (∑_l p_l θ_l))`. -/
def plaquettePotential {F : Type*} [Fintype F] (κ : F → ℝ) (p : F → L → ℤ)
    (y : UnitAddTorus L) : ℝ := ∑ i, κ i * (1 - wilsonCos (p i) y)

/-- **The levels of `ℤ_N` lattice gauge theory converge to those of `U(1)`** with plaquette terms of
weights `κ ≥ 0` on a finite set of cycles, one of them nonzero, and Gauss's law at the vertices of
`W`. -/
theorem tendsto_gridLevel_plaquette [DecidableEq V] {F : Type*} [Fintype F] (ha : 0 < a)
    {κ : F → ℝ} (hκ : ∀ i, 0 ≤ κ i) {p : F → L → ℤ} (hp : ∀ i, IsCycle s t W (p i))
    (hp0 : ∃ i, p i ≠ 0) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ gridLevel s t W a (plaquettePotential κ p) (m + 1) k) atTop
      (𝓝 (circleLevel s t W a (plaquettePotential κ p) k)) := by
  obtain ⟨i, hi⟩ := hp0
  refine tendsto_gridLevel ha
    (fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hκ i) (sub_nonneg.2 (wilsonCos_le_one _ _)))
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_const.sub (isC1_wilsonCos (p i)).continuous)) (fun g y ↦ ?_) ⟨p i, hi, hp i⟩ k
  exact Finset.sum_congr rfl fun i _ ↦ by rw [isGaugeInvariant_wilsonCos (hp i) g y]

end LGT.Digitization
