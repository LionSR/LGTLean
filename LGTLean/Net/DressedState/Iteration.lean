/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DressedState.Step
import LGTLean.Net.LocalProductFormula

/-!
# The dressing to every order

Let `H₀` and `N` be sums of terms of range one with norms of at most `M`, and let `𝒱` be as in
`LGTLean/Net/DressedState/Step.lean`.

* `ManyBody.DressedState.exists_isDressing`: **for every `j` and `0 ≤ η ≤ 1` there is a unitary `U`
  with `U (H₀ + η N) U* = H₀ + η B + η ^ (j + 1) R`, where `B ∈ 𝒱` and `B` and `R` are local sums
  with bounds that do not depend on `η` and not on the number of the sites.** Moreover `U` changes
  an operator localized at a site by at most a constant times `η`, and the conjugation with `U*`
  maps local sums to local sums.

The constants (`ManyBody.DressedState.constants`) are defined by recursion on `j`. Nothing is said
on their growth with `j`.
-/

open Filter Finset LGT.PeriodicAverage

noncomputable section

namespace ManyBody.DressedState

open SpectralFlow

/-- The constants of a dressing: the bounds of the two local sums, the constants and the loss of
powers of the conjugation, and the constant of the change of an operator at a site. -/
structure Constants where
  /-- The bounds of the part in `𝒱`. -/
  diag : ℕ → ℝ
  /-- The bounds of the remainder. -/
  rest : ℕ → ℝ
  /-- The constants of the conjugation. -/
  conj : ℕ → ℝ
  /-- The loss of powers in the conjugation. -/
  loss : ℕ
  /-- The change of an operator at a site. -/
  near : ℝ

/-- The constants after `j` steps. -/
def constants (D : ℝ) (m : ℕ) (M : ℝ) (p : ℕ) (s : ℝ) : ℕ → Constants
  | 0 => ⟨fun _ ↦ 0, fun k ↦ M * 2 ^ k, fun _ ↦ 1, 0, 0⟩
  | j + 1 =>
    let c := constants D m M p s j
    let γ := generatorBound D m M p s c.rest
    ⟨nextDiag D m M p s c.diag c.rest, nextRest D m M p s c.diag c.rest,
      fun k ↦ c.conj k * flowConst D m γ (k + c.loss), c.loss + m + 2,
      c.near + 8 * D * γ (m + 2)⟩

theorem constants_nonneg {D : ℝ} (hD : 0 ≤ D) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (p : ℕ) (s : ℝ)
    (j : ℕ) : (∀ k, 0 ≤ (constants D m M p s j).diag k) ∧
      (∀ k, 0 ≤ (constants D m M p s j).rest k) ∧ (∀ k, 0 ≤ (constants D m M p s j).conj k) ∧
        0 ≤ (constants D m M p s j).near := by
  induction j with
  | zero => exact ⟨fun _ ↦ le_rfl, fun k ↦ by simp only [constants]; positivity,
      fun _ ↦ zero_le_one, le_rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hG := generatorBound_nonneg (m := m) (p := p) (s := s) hD hM h2
    exact ⟨nextDiag_nonneg hD hM h1 h2, nextRest_nonneg hD hM h1 h2,
      fun k ↦ mul_nonneg (h3 k) (flowConst_nonneg hD hG _),
      add_nonneg h4 (mul_nonneg (by positivity) (hG _))⟩

variable {V A : Type*} [Fintype V] [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {D : ℝ} {m : ℕ}
  {g : Geometry V D m} {M : ℝ} {p : ℕ} {s : ℝ} {T W : V → A}

/-- **A dressing of the order `j + 1`** of `H₀ + η N` with the constants `c`. -/
structure IsDressing (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (𝒱 : Submodule ℝ A) (H₀ N : A)
    (η : ℝ) (j : ℕ) (c : Constants) (U : A) : Prop where
  mem_unitary : U ∈ unitary A
  /-- The dressed Hamiltonian. -/
  exists_eq : ∃ B R, IsLocSum 𝔄 g c.diag B ∧ B ∈ 𝒱 ∧ IsLocSum 𝔄 g c.rest R ∧
    U * (H₀ + η • N) * star U = H₀ + η • B + η ^ (j + 1) • R
  /-- The conjugation of a local sum. -/
  conj : ∀ (γ : ℕ → ℝ) (X : A), IsLocSum 𝔄 g γ X →
    IsLocSum 𝔄 g (fun k ↦ c.conj k * γ (k + c.loss)) (star U * X * U)
  /-- The change of an operator localized at a site. -/
  near : ∀ (γ : ℕ → ℝ) (x : V) (X : A), IsLocAt 𝔄 g x γ X →
    ‖U * X * star U - X‖ ≤ η * (c.near * γ (m + 2))

/-- The evolution changes little in a short time. -/
theorem norm_flow_sub_self_le (hD : 0 ≤ D) {γ ν : ℕ → ℝ} {G X : A} (hG : IsLocSum 𝔄 g ν G) {x : V}
    (hX : IsLocAt 𝔄 g x γ X) (a : ℝ) :
    ‖flow G a X - X‖ ≤ |a| * (8 * D * ν (m + 2) * γ (m + 2)) :=
  (norm_flow_sub_le X a hG.selfAdjoint).trans
    (mul_le_mul_of_nonneg_left (hG.norm_lie_le hD hX) (abs_nonneg a))

/-- The evolution with a local sum in a short time. -/
theorem IsLocSum.flow_unit [FiniteDimensional ℂ A] (hD : 0 ≤ D) {γ ν : ℕ → ℝ} {G X : A}
    (hν : ∀ k, 0 ≤ ν k) (hG : IsLocSum 𝔄 g ν G) (hX : IsLocSum 𝔄 g γ X) {a : ℝ} (ha : |a| ≤ 1) :
    IsLocSum 𝔄 g (flowBound D m ν γ) (LGT.PeriodicAverage.flow G a X) := by
  have h0 : a ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ha
  have h1 : IsAverage (MeasureTheory.Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ a) (Set.Icc (-1) 1)
      fun k ↦ 2 ^ k := by
    have h2 := isAverage_time h0
    refine ⟨h2.aestronglyMeasurable, h2.measurable, h2.mem, h2.integrable, fun k ↦
      (h2.moment_le k).trans (pow_le_pow_left₀ (by positivity) ?_ k)⟩
    linarith
  exact average_time G X a ▸ hX.average h1 (sumConst_nonneg hD hν) (hG.hasShells hD)

/-- **There is a dressing of every order.** -/
theorem exists_isDressing [FiniteDimensional ℂ A] (hD : 0 ≤ D) (hM : 0 ≤ M) (hp : 1 ≤ p)
    (hs : 0 < s) (hT : IsLocal 𝔄 g M T) (hW : IsLocal 𝔄 g M W) {𝒱 : Submodule ℝ A}
    (h𝒱 : ∀ B, IsSelfAdjoint B → B + Complex.I • ⁅∑ x, T x, generator p s (∑ x, T x) B⁆ ∈ 𝒱)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (j : ℕ) :
    ∃ U, IsDressing 𝔄 g 𝒱 (∑ x, T x) (∑ x, W x) η j (constants D m M p s j) U := by
  induction j with
  | zero =>
    refine ⟨1, one_mem _, ⟨0, ∑ x, W x, ?_, zero_mem _,
      isLocSum_of_range_one hW.selfAdjoint hW.mem hW.norm_le, by simp⟩, fun γ X hX ↦ ?_,
      fun γ x X _ ↦ by simp [constants]⟩
    · refine ⟨fun _ _ ↦ 0, fun x ↦ ⟨fun _ ↦ IsSelfAdjoint.zero _, fun _ ↦ zero_mem _,
        fun k r ↦ by simp [constants]⟩, .of_forall fun n ↦ by simp⟩
    · simpa [constants] using hX
  | succ j ih =>
    obtain ⟨U, hU, ⟨B, R, hB, hB𝒱, hR, hUH⟩, hconj, hnear⟩ := ih
    obtain ⟨-, hr0, -, -⟩ := constants_nonneg hD m hM p s j
    set c := constants D m M p s j with hc
    set G := generator p s (∑ x, T x) R with hGd
    have hG : IsLocSum 𝔄 g (generatorBound D m M p s c.rest) G := hR.generator hD hM hp hs hT
    have hG0 := generatorBound_nonneg (m := m) (p := p) (s := s) hD hM hr0
    have hGs := hG.selfAdjoint
    obtain ⟨B', R', hB', hB𝒱', hR', hflow⟩ :=
      dressing_step hD hM hp hs hT h𝒱 hη hη1 j hr0 hB hB𝒱 hR
    set a := -η ^ (j + 1) with ha
    have ha1 : |a| ≤ η := by
      rw [ha, abs_neg, abs_of_nonneg (by positivity), pow_succ]
      exact mul_le_of_le_one_left hη (pow_le_one₀ hη hη1)
    set u := NormedSpace.exp ((a : ℂ) • (Complex.I • G)) with hu
    have hu1 : u ∈ unitary A := exp_mem_unitary hGs a
    have hu2 : star u = NormedSpace.exp ((-a : ℂ) • (Complex.I • G)) := by
      rw [hu, ← star_exp_neg hGs, star_star]
    have hu3 : ∀ X, u * X * star u = flow G a X := fun X ↦ by
      rw [hu2, flow_eq_exp_mul_mul_exp]
    have hu4 : ∀ X, star u * X * u = flow G (-a) X := fun X ↦ by
      rw [hu2, flow_eq_exp_mul_mul_exp, hu]
      push_cast
      rw [neg_neg]
    refine ⟨u * U, mul_mem hu1 hU, ⟨B', R', hB', hB𝒱', hR', ?_⟩, fun γ X hX ↦ ?_,
      fun γ x X hX ↦ ?_⟩
    · rw [star_mul, show u * U * (∑ x, T x + η • ∑ x, W x) * (star U * star u) =
        u * (U * (∑ x, T x + η • ∑ x, W x) * star U) * star u by simp only [mul_assoc], hUH, hu3]
      exact hflow
    · have h1 : star (u * U) * X * (u * U) = star U * flow G (-a) X * U := by
        rw [← hu4, star_mul]
        simp only [mul_assoc]
      rw [h1]
      have ha2 : |(-a)| ≤ 1 := by rw [abs_neg]; exact ha1.trans hη1
      have h2 := hconj _ _ (hG.flow_unit hD hG0 hX ha2)
      refine h2.mono fun k ↦ le_of_eq ?_
      simp only [constants, flowBound, ← hc, mul_assoc]
      rw [show k + c.loss + m + 2 = k + (c.loss + m + 2) by ring]
    · have h1 : u * U * X * star (u * U) - X =
          flow G a (U * X * star U - X) + (flow G a X - X) := by
        rw [star_mul, flow_sub, ← hu3, ← hu3]
        simp only [mul_assoc]
        abel
      rw [h1]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_flow_le _ _ hGs).trans (hnear γ x X hX))
        ((norm_flow_sub_self_le hD hG hX a).trans (mul_le_mul_of_nonneg_right ha1 ?_))).trans_eq ?_)
      · exact (norm_nonneg _).trans (hG.norm_lie_le hD hX)
      · simp only [constants]
        ring

end ManyBody.DressedState

end
