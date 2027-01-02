/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DressedState.Average
import LGTLean.Net.GraphLiebRobinson

/-!
# One step of the dressing

Let `H₀` be a sum of terms of range one, and let `𝒱` be a space of operators such that
`B + i [H₀, G] ∈ 𝒱` for every self-adjoint `B` and its generator `G` of the spectral flow
(`ManyBody.SpectralFlow.generator`). For a ground state with a gap `𝒱` is the space of the operators
which have the ground state as an eigenvector.

* `ManyBody.DressedState.flow_eq_add_integral`, `ManyBody.DressedState.flow_eq_add_add_integral`:
  the evolution to the first and to the second order, with the integral form of the remainder;
* `ManyBody.DressedState.dressing_step`: **one step**: for `H₀ + η D + η ^ (j + 1) V` with `D ∈ 𝒱`
  the evolution with the generator `G` of `V` for the time `-η ^ (j + 1)` gives
  `H₀ + η D' + η ^ (j + 2) V'` with `D' ∈ 𝒱`. If `D` and `V` are local sums, then so are `D'` and
  `V'`, with bounds that do not depend on `η` and not on the number of the sites.
-/

open Filter Finset LGT.PeriodicAverage MeasureTheory

noncomputable section

namespace ManyBody.DressedState

open SpectralFlow

/-! ### The evolution to the second order -/

section Taylor

variable {A : Type*} [CStarAlgebra A]

theorem flow_real_smul (G X : A) (t c : ℝ) : flow G t (c • X) = c • flow G t X := by
  rw [← Complex.coe_smul, flow_smul, Complex.coe_smul]

theorem hasDerivAt_flow_mul (G X : A) (a θ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ flow G (a * θ) X) (a • flow G (a * θ) (Complex.I • ⁅G, X⁆)) θ := by
  have h1 := hasDerivAt_flow_apply G (X := fun _ ↦ X) (s := a * θ) (hasDerivAt_const _ X)
  rw [add_zero] at h1
  have h2 := h1.scomp θ ((hasDerivAt_id θ).const_mul a)
  rwa [mul_one] at h2

/-- **The first order.** -/
theorem flow_eq_add_integral (G X : A) (a : ℝ) : flow G a X =
    X + a • ∫ θ in (0 : ℝ)..1, (1 : ℝ) • flow G (a * θ) (Complex.I • ⁅G, X⁆) := by
  have hc : ∀ Z : A, Continuous fun θ : ℝ ↦ flow G (a * θ) Z := fun Z ↦
    (LGT.PeriodicAverage.continuous_flow G Z).comp (continuous_const.mul continuous_id)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ ↦ hasDerivAt_flow_mul G X a θ) (((hc _).const_smul a).intervalIntegrable _ _)
  simp only [one_smul]
  rw [← intervalIntegral.integral_smul, h1, mul_one, mul_zero, flow_zero]
  abel

/-- **The second order.** -/
theorem flow_eq_add_add_integral (G X : A) (a : ℝ) : flow G a X =
    X + a • (Complex.I • ⁅G, X⁆) + (a * a) • ∫ θ in (0 : ℝ)..1, (1 - θ) •
      flow G (a * θ) (Complex.I • ⁅G, Complex.I • ⁅G, X⁆⁆) := by
  set Z := Complex.I • ⁅G, X⁆ with hZ
  have hc : ∀ Z : A, Continuous fun θ : ℝ ↦ flow G (a * θ) Z := fun Z ↦
    (LGT.PeriodicAverage.continuous_flow G Z).comp (continuous_const.mul continuous_id)
  have h1 : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ ↦ flow G (a * θ) X + (a * (1 - θ)) • flow G (a * θ) Z)
      ((a * a) • ((1 - θ) • flow G (a * θ) (Complex.I • ⁅G, Z⁆))) θ := fun θ ↦ by
    have h2 : HasDerivAt (fun θ : ℝ ↦ a * (1 - θ)) (-a) θ := by
      simpa using ((hasDerivAt_id θ).const_sub 1).const_mul a
    refine ((hasDerivAt_flow_mul G X a θ).add (h2.smul (hasDerivAt_flow_mul G Z a θ))).congr_deriv
      ?_
    rw [neg_smul, smul_smul, smul_smul, ← hZ, show a * (1 - θ) * a = a * a * (1 - θ) by ring]
    abel
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ ↦ h1 θ) ((((continuous_const.sub continuous_id).smul (hc _)).const_smul
      (a * a)).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_smul, h3]
  simp only [mul_one, sub_self, mul_zero, zero_smul, add_zero, flow_zero, sub_zero]
  abel

end Taylor

/-! ### The constants -/

/-- The bounds of the generator. -/
def generatorBound (D : ℝ) (m : ℕ) (M : ℝ) (p : ℕ) (s : ℝ) (ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  averageConst (rangeOneConst D m M) (generatorMoment p s) k * ν (k + m + 2)

/-- The bounds of a commutator. -/
def lieBound (D : ℝ) (m : ℕ) (β γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 ^ (k + 2) * D * β (k + m + 2) * γ (k + m + 2)

/-- The constants for the evolution with a local sum. -/
def flowConst (D : ℝ) (m : ℕ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  averageConst (sumConst D m γ) (fun k ↦ 2 ^ k) k

/-- The bounds after an evolution with a local sum. -/
def flowBound (D : ℝ) (m : ℕ) (γ β : ℕ → ℝ) (k : ℕ) : ℝ := flowConst D m γ k * β (k + m + 2)

/-- The new bounds of `D`. -/
def nextDiag (D : ℝ) (m : ℕ) (M : ℝ) (p : ℕ) (s : ℝ) (δ ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  δ k + (ν k + lieBound D m (fun k ↦ M * 2 ^ k) (generatorBound D m M p s ν) k)

/-- The new bounds of `V`. -/
def nextRest (D : ℝ) (m : ℕ) (M : ℝ) (p : ℕ) (s : ℝ) (δ ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  flowBound D m (generatorBound D m M p s ν) (lieBound D m (generatorBound D m M p s ν)
      (lieBound D m (fun k ↦ M * 2 ^ k) (generatorBound D m M p s ν))) k +
    (flowBound D m (generatorBound D m M p s ν) (lieBound D m (generatorBound D m M p s ν) δ) k +
      flowBound D m (generatorBound D m M p s ν) (lieBound D m (generatorBound D m M p s ν) ν) k)

section Nonneg

variable {D : ℝ} {m : ℕ} {M : ℝ} {p : ℕ} {s : ℝ} {δ ν β γ c μ : ℕ → ℝ}

theorem averageConst_nonneg (hc : ∀ k, 0 ≤ c k) (hμ : ∀ k, 0 ≤ μ k) (k : ℕ) :
    0 ≤ averageConst c μ k :=
  add_nonneg (hμ 0) (mul_nonneg (by positivity) (mul_nonneg (hc k) (hμ k)))

theorem generatorMoment_nonneg (p : ℕ) (s : ℝ) (k : ℕ) : 0 ≤ generatorMoment p s k :=
  integral_nonneg fun t ↦ by positivity

theorem generatorBound_nonneg (hD : 0 ≤ D) (hM : 0 ≤ M) (hν : ∀ k, 0 ≤ ν k) (k : ℕ) :
    0 ≤ generatorBound D m M p s ν k :=
  mul_nonneg (averageConst_nonneg (rangeOneConst_nonneg hD m hM) (generatorMoment_nonneg p s) k)
    (hν _)

theorem lieBound_nonneg (hD : 0 ≤ D) (hβ : ∀ k, 0 ≤ β k) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) :
    0 ≤ lieBound D m β γ k :=
  mul_nonneg (mul_nonneg (by positivity) (hβ _)) (hγ _)

theorem sumConst_nonneg (hD : 0 ≤ D) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) : 0 ≤ sumConst D m γ k := by
  have h1 := hγ (2 * m + (k + m + 2) + 2)
  unfold sumConst sumStrength
  positivity

theorem flowConst_nonneg (hD : 0 ≤ D) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) : 0 ≤ flowConst D m γ k :=
  averageConst_nonneg (sumConst_nonneg hD hγ) (fun k ↦ by positivity) k

theorem flowBound_nonneg (hD : 0 ≤ D) (hγ : ∀ k, 0 ≤ γ k) (hβ : ∀ k, 0 ≤ β k) (k : ℕ) :
    0 ≤ flowBound D m γ β k :=
  mul_nonneg (flowConst_nonneg hD hγ k) (hβ _)

theorem nextDiag_nonneg (hD : 0 ≤ D) (hM : 0 ≤ M) (hδ : ∀ k, 0 ≤ δ k) (hν : ∀ k, 0 ≤ ν k)
    (k : ℕ) : 0 ≤ nextDiag D m M p s δ ν k :=
  add_nonneg (hδ k) (add_nonneg (hν k) (lieBound_nonneg hD (fun k ↦ by positivity)
    (generatorBound_nonneg hD hM hν) k))

theorem nextRest_nonneg (hD : 0 ≤ D) (hM : 0 ≤ M) (hδ : ∀ k, 0 ≤ δ k) (hν : ∀ k, 0 ≤ ν k)
    (k : ℕ) : 0 ≤ nextRest D m M p s δ ν k := by
  have hG := generatorBound_nonneg (m := m) (p := p) (s := s) hD hM hν
  have hW := lieBound_nonneg (m := m) hD (β := fun k ↦ M * 2 ^ k) (fun k ↦ by positivity) hG
  exact add_nonneg (flowBound_nonneg hD hG (lieBound_nonneg hD hG hW) k)
    (add_nonneg (flowBound_nonneg hD hG (lieBound_nonneg hD hG hδ) k)
      (flowBound_nonneg hD hG (lieBound_nonneg hD hG hν) k))

end Nonneg

/-! ### The step -/

variable {V A : Type*} [Fintype V] [CStarAlgebra A] [FiniteDimensional ℂ A] {𝔄 : LocalNet ℂ V A}
  {D : ℝ} {m : ℕ} {g : Geometry V D m} {M : ℝ} {p : ℕ} {s : ℝ} {δ ν β γ : ℕ → ℝ} {T : V → A}
  {G X B R : A}

/-- The generator of a local sum is a local sum. -/
theorem IsLocSum.generator (hD : 0 ≤ D) (hM : 0 ≤ M) (hp : 1 ≤ p) (hs : 0 < s)
    (hT : IsLocal 𝔄 g M T) (hB : IsLocSum 𝔄 g ν B) :
    IsLocSum 𝔄 g (generatorBound D m M p s ν) (generator p s (∑ x, T x) B) :=
  average_generator hp hs hT.sum_selfAdjoint B ▸ hB.average (isAverage_generator hp hs)
    (rangeOneConst_nonneg hD m hM) (hasShells_of_range_one hD hM hT)

/-- A remainder of the evolution is a local sum. -/
theorem IsLocSum.remainder (hD : 0 ≤ D) (hγ : ∀ k, 0 ≤ γ k) (hG : IsLocSum 𝔄 g γ G)
    (hX : IsLocSum 𝔄 g β X) {w : ℝ → ℝ} (hw : Continuous w)
    (hw1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |w θ| ≤ 1) {a : ℝ} (ha : |a| ≤ 1) :
    IsLocSum 𝔄 g (flowBound D m γ (lieBound D m γ β))
      (∫ θ in (0 : ℝ)..1, w θ • LGT.PeriodicAverage.flow G (a * θ) (Complex.I • ⁅G, X⁆)) :=
  (hG.lie hD hX).integral_flow (sumConst_nonneg hD hγ) (hG.hasShells hD) hw hw1 ha

/-- **One step of the dressing.** -/
theorem dressing_step (hD : 0 ≤ D) (hM : 0 ≤ M) (hp : 1 ≤ p) (hs : 0 < s)
    (hT : IsLocal 𝔄 g M T) {𝒱 : Submodule ℝ A}
    (h𝒱 : ∀ B, IsSelfAdjoint B →
      B + Complex.I • ⁅∑ x, T x, SpectralFlow.generator p s (∑ x, T x) B⁆ ∈ 𝒱)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (j : ℕ) (hν0 : ∀ k, 0 ≤ ν k) (hδ : IsLocSum 𝔄 g δ B)
    (hB : B ∈ 𝒱) (hν : IsLocSum 𝔄 g ν R) :
    ∃ B' R', IsLocSum 𝔄 g (nextDiag D m M p s δ ν) B' ∧ B' ∈ 𝒱 ∧
      IsLocSum 𝔄 g (nextRest D m M p s δ ν) R' ∧
      flow (SpectralFlow.generator p s (∑ x, T x) R) (-η ^ (j + 1))
        (∑ x, T x + η • B + η ^ (j + 1) • R) = ∑ x, T x + η • B' + η ^ (j + 2) • R' := by
  set H := ∑ x, T x with hH
  set G := SpectralFlow.generator p s H R with hGd
  set a := -η ^ (j + 1) with ha
  have hηj : ∀ i : ℕ, |η ^ i| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ hη hη1
  have ha1 : |a| ≤ 1 := by rw [ha, abs_neg]; exact hηj _
  have hG : IsLocSum 𝔄 g (generatorBound D m M p s ν) G := hν.generator hD hM hp hs hT
  have hG0 := generatorBound_nonneg (m := m) (p := p) (s := s) hD hM hν0
  have hHl : IsLocSum 𝔄 g (fun k ↦ M * 2 ^ k) H :=
    isLocSum_of_range_one hT.selfAdjoint hT.mem hT.norm_le
  set W := Complex.I • ⁅H, G⁆ with hW
  have hWl : IsLocSum 𝔄 g (lieBound D m (fun k ↦ M * 2 ^ k) (generatorBound D m M p s ν)) W :=
    hHl.lie hD hG
  have hGH : Complex.I • ⁅G, H⁆ = -W := by
    rw [hW, Ring.lie_def, Ring.lie_def, ← smul_neg, neg_sub]
  have hw1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |1 - θ| ≤ 1 := fun θ hθ ↦
    abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  set R₁ := ∫ θ in (0 : ℝ)..1, (1 - θ) • flow G (a * θ) (Complex.I • ⁅G, W⁆) with hR₁
  set R₂ := ∫ θ in (0 : ℝ)..1, (1 : ℝ) • flow G (a * θ) (Complex.I • ⁅G, B⁆) with hR₂
  set R₃ := ∫ θ in (0 : ℝ)..1, (1 : ℝ) • flow G (a * θ) (Complex.I • ⁅G, R⁆) with hR₃
  have h1 : IsLocSum 𝔄 g _ R₁ :=
    hG.remainder hD hG0 hWl (continuous_const.sub continuous_id) hw1 ha1
  have h2 : IsLocSum 𝔄 g _ R₂ :=
    hG.remainder hD hG0 hδ (w := fun _ ↦ 1) continuous_const (fun _ _ ↦ by simp) ha1
  have h3 : IsLocSum 𝔄 g _ R₃ :=
    hG.remainder hD hG0 hν (w := fun _ ↦ 1) continuous_const (fun _ _ ↦ by simp) ha1
  refine ⟨B + η ^ j • (R + W), η ^ j • (-R₁) + (-R₂ + η ^ j • (-R₃)),
    hδ.add ((hν.add hWl).smul (hηj j)),
    𝒱.add_mem hB (𝒱.smul_mem _ (h𝒱 R hν.selfAdjoint)),
    (h1.neg.smul (hηj j)).add (h2.neg.add (h3.neg.smul (hηj j))), ?_⟩
  have h4 : flow G a H = H + a • (-W) + (a * a) • (-R₁) := by
    have h5 := flow_eq_add_add_integral G H a
    have h6 : Complex.I • ⁅G, -W⁆ = -(Complex.I • ⁅G, W⁆) := by
      rw [Ring.lie_def, Ring.lie_def, mul_neg, neg_mul, ← smul_neg, neg_sub, sub_neg_eq_add,
        neg_add_eq_sub]
    rw [hGH, h6] at h5
    rw [h5, hR₁, ← intervalIntegral.integral_neg]
    simp only [flow_neg_apply, smul_neg]
  rw [flow_add, flow_add, flow_real_smul, flow_real_smul, h4, flow_eq_add_integral G B a,
    flow_eq_add_integral G R a, ← hR₂, ← hR₃, ha]
  simp only [smul_add, smul_neg, neg_smul, smul_smul, neg_mul, mul_neg, neg_neg, pow_succ]
  module

end ManyBody.DressedState

end
