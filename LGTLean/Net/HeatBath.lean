/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConditionalProjection
import QICLean.Analysis.Projection.DetectabilityLemma

/-!
# Heat baths of the regions of a finite system, and their gaps

Let `W > 0` be a weight on the configurations `ω : E → S` of a finite set `E` of sites (for a gauge
theory, the links) with values in a finite set `S`. The heat bath `P_A` of a region `A` is the
conditional expectation given the configuration outside `A`, as an orthogonal projection on
`ℓ²(E → S)`. The number
```
variance W A v = ‖v - P_A v‖²
```
is the expectation of `1 - P_A` in `v`. The region `A` has a **heat-bath gap** `c` if
```
c ‖v - P_A v‖² ≤ ∑ e ∈ A, ‖v - P_{e} v‖²     for all v,
```
that is `c (1 - P_A) ≤ ∑ e ∈ A, (1 - P_{e})` (`HasHeatBathGap`). The operator on the right is
frustration free, its kernel is the range of `P_A`, and `c` bounds its other eigenvalues from below.

* If `‖P_B P_A - P_{A ∪ B}‖ ≤ δ`, then `(1 - δ) variance (A ∪ B) ≤ variance A + variance B`
  (`one_sub_mul_variance_union_le`).
* **Bisection** (`HasHeatBathGap.of_bisections`). If a region is the union `A_t ∪ B_t` in `s`
  different ways, with pairwise disjoint overlaps `A_t ∩ B_t` and `δ` as above, and all the `A_t`
  and `B_t` have gap `c`, then the region has gap `c (1 - δ) s / (s + 1)`.
* **Every finite region has a gap** (`hasHeatBathGap_pow_card`): at least `m^{|A|}` if the weight
  changes by a bounded factor when the configuration is changed at one site.

This file mentions no gauge theory and belongs in QICLean.

Source: F. Martinelli, *Lectures on Glauber dynamics for discrete spin models*, Lecture Notes in
Math. 1717 (1999), section 3; F. Cesi, *Quasi-factorization of the entropy and logarithmic Sobolev
inequalities for Gibbs random fields*, Probab. Theory Relat. Fields 120 (2001) 569.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace LGT.HeatBath

open ConditionalProjection ContinuousLinearMap

/-! ### Two projections -/

section TwoProjections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- If the projection `R` is below `P` and `Q` and `‖Q P - R‖ ≤ δ`, then
`(1 - δ)(1 - R) ≤ (1 - P) + (1 - Q)`. -/
theorem one_sub_mul_norm_sub_sq_le {P Q R : V →L[ℂ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hR : R * R = R) (hRP : R * P = R) (hPR : P * R = R)
    (hQR : Q * R = R) {δ : ℝ} (hδ : ‖Q * P - R‖ ≤ δ) (v : V) :
    (1 - δ) * ‖v - R v‖ ^ 2 ≤ ‖v - P v‖ ^ 2 + ‖v - Q v‖ ^ 2 := by
  have hRR : R (R v) = R v := congr($hR v)
  set u := v - R v with hu
  have hRu : R u = 0 := by rw [hu, map_sub, hRR, sub_self]
  have hPu : u - P u = v - P v := by
    have : P (R v) = R v := congr($hPR v)
    rw [hu, map_sub, this]
    abel
  have hQu : u - Q u = v - Q v := by
    have : Q (R v) = R v := congr($hQR v)
    rw [hu, map_sub, this]
    abel
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hinner : ‖⟪Q u, P u⟫_ℂ‖ ≤ δ * (‖P u‖ * ‖Q u‖) := by
    have h₁ : ⟪Q u, P u⟫_ℂ = ⟪Q u, (Q * P - R) (P u)⟫_ℂ := by
      have hr : R (P u) = 0 := by rw [show R (P u) = R u from congr($hRP u), hRu]
      have hp : P (P u) = P u := IsStarProjection.apply_apply_self hP u
      rw [sub_apply, hr, sub_zero, mul_apply_eq_comp, hp,
        ← IsStarProjection.inner_apply_left hQ, IsStarProjection.apply_apply_self hQ]
    rw [h₁]
    calc ‖⟪Q u, (Q * P - R) (P u)⟫_ℂ‖ ≤ ‖Q u‖ * ‖(Q * P - R) (P u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Q u‖ * (δ * ‖P u‖) := by
          gcongr
          exact ((Q * P - R).le_opNorm _).trans (by gcongr)
      _ = _ := by ring
  have hS : ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 := by
    set S := ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 with hSdef
    have hS0 : 0 ≤ S := by positivity
    have h₁ : S ≤ ‖u‖ * ‖P u + Q u‖ := by
      have hre : RCLike.re ⟪u, P u + Q u⟫_ℂ = S := by
        rw [inner_add_right, map_add, IsStarProjection.re_inner_apply_self hP,
          IsStarProjection.re_inner_apply_self hQ]
      rw [← hre]
      exact re_inner_le_norm _ _
    have h₂ : ‖P u + Q u‖ ^ 2 ≤ (1 + δ) * S := by
      have h₃ := norm_add_sq (𝕜 := ℂ) (Q u) (P u)
      have h₄ : RCLike.re ⟪Q u, P u⟫_ℂ ≤ δ * (‖P u‖ * ‖Q u‖) :=
        (RCLike.re_le_norm _).trans hinner
      rw [add_comm (P u), h₃]
      nlinarith [sq_nonneg (‖P u‖ - ‖Q u‖),
        mul_nonneg hδ0 (sq_nonneg (‖P u‖ - ‖Q u‖))]
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      calc S * S ≤ (‖u‖ * ‖P u + Q u‖) * (‖u‖ * ‖P u + Q u‖) :=
            mul_le_mul h₁ h₁ hS0 (hS0.trans h₁)
        _ = ‖u‖ ^ 2 * ‖P u + Q u‖ ^ 2 := by ring
        _ ≤ ‖u‖ ^ 2 * ((1 + δ) * S) := by gcongr
        _ = (1 + δ) * ‖u‖ ^ 2 * S := by ring
  have e₁ := IsStarProjection.norm_sq_eq hP u
  have e₂ := IsStarProjection.norm_sq_eq hQ u
  rw [hPu] at e₁
  rw [hQu] at e₂
  linarith

end TwoProjections

/-! ### The heat bath of a region -/

variable {E S : Type*} [DecidableEq E] [One S]

/-- The configuration outside the region `A`, with the value one inside. -/
def keep (A : Finset E) (ω : E → S) : E → S :=
  A.piecewise 1 ω

theorem keep_of_mem {A : Finset E} (ω : E → S) {e : E} (he : e ∈ A) : keep A ω e = 1 :=
  piecewise_eq_of_mem _ _ _ he

theorem keep_of_notMem {A : Finset E} (ω : E → S) {e : E} (he : e ∉ A) : keep A ω e = ω e :=
  piecewise_eq_of_notMem _ _ _ he

theorem keep_eq_keep_iff {A : Finset E} {ω ω' : E → S} :
    keep A ω = keep A ω' ↔ ∀ e ∉ A, ω e = ω' e := by
  refine ⟨fun h e he ↦ ?_, fun h ↦ funext fun e ↦ ?_⟩
  · have := congrFun h e
    rwa [keep_of_notMem _ he, keep_of_notMem _ he] at this
  · by_cases he : e ∈ A
    · rw [keep_of_mem _ he, keep_of_mem _ he]
    · rw [keep_of_notMem _ he, keep_of_notMem _ he, h e he]

theorem keep_keep_of_subset {A B : Finset E} (h : A ⊆ B) (ω : E → S) :
    keep B (keep A ω) = keep B ω :=
  keep_eq_keep_iff.mpr fun _ he ↦ keep_of_notMem _ fun hA ↦ he (h hA)

variable [Fintype E] [Fintype S] [DecidableEq S]

/-- **The heat bath of the region `A`**: the conditional expectation given the configuration outside
`A`, as a projection on `ℓ²` of the configurations. -/
noncomputable def heatBath (W : (E → S) → ℝ) (A : Finset E) :
    EuclideanSpace ℂ (E → S) →L[ℂ] EuclideanSpace ℂ (E → S) :=
  toEuclideanCLM (n := E → S) (𝕜 := ℂ) (condProj W (keep A))

/-- The expectation of `1 - P_A` in `v`. -/
noncomputable def variance (W : (E → S) → ℝ) (A : Finset E) (v : EuclideanSpace ℂ (E → S)) : ℝ :=
  ‖v - heatBath W A v‖ ^ 2

theorem variance_nonneg (W : (E → S) → ℝ) (A : Finset E) (v : EuclideanSpace ℂ (E → S)) :
    0 ≤ variance W A v :=
  sq_nonneg _

variable {W : (E → S) → ℝ}

theorem isStarProjection_heatBath (hW : ∀ ω, 0 < W ω) (A : Finset E) :
    IsStarProjection (heatBath W A) :=
  (isStarProjection_condProj hW (keep A)).map (toEuclideanCLM (n := E → S) (𝕜 := ℂ))

theorem heatBath_mul_of_subset (hW : ∀ ω, 0 < W ω) {A B : Finset E} (h : A ⊆ B) :
    heatBath W B * heatBath W A = heatBath W B := by
  rw [heatBath, heatBath, ← map_mul,
    condProj_mul_of_comp hW (keep B) fun ω ↦ (keep_keep_of_subset h ω).symm]

theorem heatBath_mul_of_subset' (hW : ∀ ω, 0 < W ω) {A B : Finset E} (h : A ⊆ B) :
    heatBath W A * heatBath W B = heatBath W B := by
  rw [heatBath, heatBath, ← map_mul,
    condProj_mul_of_comp' hW (keep B) fun ω ↦ (keep_keep_of_subset h ω).symm]

/-- The variance over the empty region vanishes. -/
theorem variance_empty (hW : ∀ ω, 0 < W ω) (v : EuclideanSpace ℂ (E → S)) :
    variance W ∅ v = 0 := by
  have h : condProj W (keep (∅ : Finset E)) = 1 := by
    ext ω ω'
    have hk : ∀ ω : E → S, keep ∅ ω = ω := fun ω ↦ piecewise_empty _ _
    simp only [condProj_apply, fiberWeight, hk]
    by_cases hω : ω = ω'
    · subst hω
      have hf : (univ.filter fun η ↦ η = ω) = {ω} := by ext; simp
      simp [hf, Real.mul_self_sqrt (hW ω).le, (hW ω).ne']
    · simp [hω]
  rw [variance, heatBath, h, map_one]
  simp

/-- **Two regions.** -/
theorem one_sub_mul_variance_union_le (hW : ∀ ω, 0 < W ω) {A B : Finset E} {δ : ℝ}
    (h : ‖condProj W (keep B) * condProj W (keep A) - condProj W (keep (A ∪ B))‖ ≤ δ)
    (v : EuclideanSpace ℂ (E → S)) :
    (1 - δ) * variance W (A ∪ B) v ≤ variance W A v + variance W B v := by
  refine one_sub_mul_norm_sub_sq_le (isStarProjection_heatBath hW A)
    (isStarProjection_heatBath hW B) (isStarProjection_heatBath hW _).isIdempotentElem.eq
    (heatBath_mul_of_subset hW subset_union_left)
    (heatBath_mul_of_subset' hW subset_union_left)
    (heatBath_mul_of_subset' hW subset_union_right) ?_ v
  rwa [heatBath, heatBath, heatBath, ← map_mul, ← map_sub, ← cstar_norm_def]

/-- **The joint weight of two overlapping regions** is a sum over the configurations of the overlap.
Here `x` and `y` are configurations outside `A` and outside `B`, equal outside `A ∪ B`, and the
overlap is parametrized by an injective map `ι`. -/
theorem jointWeight_keep_eq_sum {I : Type*} [Fintype I] [DecidableEq I] {A B : Finset E}
    {ι : I → E} (hι : Function.Injective ι) (hrange : ∀ e, e ∈ A ∩ B ↔ ∃ i, ι i = e) {x y : E → S}
    (hx : keep A x = x) (hy : keep B y = y) (hxy : keep (A ∪ B) x = keep (A ∪ B) y) :
    jointWeight W (keep A) (keep B) x y =
      ∑ s : I → S, W (Function.extend ι s (A.piecewise y x)) := by
  have hxy' := keep_eq_keep_iff.mp hxy
  have hA : ∀ (s : I → S), ∀ e ∉ A, Function.extend ι s (A.piecewise y x) e = x e := by
    intro s e he
    have hi : ¬∃ i, ι i = e := fun h ↦ he (mem_inter.mp ((hrange e).mpr h)).1
    rw [Function.extend_apply' _ _ _ hi, piecewise_eq_of_notMem _ _ _ he]
  have hB : ∀ (s : I → S), ∀ e ∉ B, Function.extend ι s (A.piecewise y x) e = y e := by
    intro s e he
    have hi : ¬∃ i, ι i = e := fun h ↦ he (mem_inter.mp ((hrange e).mpr h)).2
    rw [Function.extend_apply' _ _ _ hi]
    by_cases hA : e ∈ A
    · exact piecewise_eq_of_mem _ _ _ hA
    · rw [piecewise_eq_of_notMem _ _ _ hA, hxy' e (by simp [hA, he])]
  rw [jointWeight]
  refine sum_bij' (fun ω _ ↦ ω ∘ ι) (fun s _ ↦ Function.extend ι s (A.piecewise y x))
    (fun _ _ ↦ mem_univ _) (fun s _ ↦ ?_) (fun ω hω ↦ ?_)
    (fun s _ ↦ funext fun i ↦ hι.extend_apply s _ i) fun ω hω ↦ ?_
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact (keep_eq_keep_iff.mpr (hA s)).trans hx
    · exact (keep_eq_keep_iff.mpr (hB s)).trans hy
  all_goals
    obtain ⟨hωx, hωy⟩ : keep A ω = x ∧ keep B ω = y := by simpa using hω
    have hω : Function.extend ι (ω ∘ ι) (A.piecewise y x) = ω := by
      funext e
      by_cases hi : ∃ i, ι i = e
      · obtain ⟨i, rfl⟩ := hi
        rw [hι.extend_apply, Function.comp_apply]
      · rw [Function.extend_apply' _ _ _ hi]
        by_cases hA : e ∈ A
        · have hB : e ∉ B := fun hB ↦ hi ((hrange e).mp (mem_inter.mpr ⟨hA, hB⟩))
          rw [piecewise_eq_of_mem _ _ _ hA, ← hωy, keep_of_notMem _ hB]
        · rw [piecewise_eq_of_notMem _ _ _ hA, ← hωx, keep_of_notMem _ hA]
    rw [hω]

/-! ### Gaps -/

/-- The region `A` has the heat-bath gap `c`: `c (1 - P_A) ≤ ∑ e ∈ A, (1 - P_{e})`, as quadratic
forms. -/
def HasHeatBathGap (W : (E → S) → ℝ) (A : Finset E) (c : ℝ) : Prop :=
  ∀ v, c * variance W A v ≤ ∑ e ∈ A, variance W {e} v

theorem HasHeatBathGap.mono {A : Finset E} {c c' : ℝ} (h : HasHeatBathGap W A c) (hc : c' ≤ c) :
    HasHeatBathGap W A c' := fun v ↦
  (mul_le_mul_of_nonneg_right hc (variance_nonneg W A v)).trans (h v)

/-- **Bisection.** If the region `R` is `A_t ∪ B_t` for `t < s`, with pairwise disjoint overlaps and
`‖P_{B_t} P_{A_t} - P_R‖ ≤ δ`, and all `A_t` and `B_t` have gap `c`, then `R` has gap
`c (1 - δ) s / (s + 1)`. -/
theorem HasHeatBathGap.of_bisections (hW : ∀ ω, 0 < W ω) {R : Finset E} {c δ : ℝ} (hc : 0 ≤ c)
    {s : ℕ} (A B : ℕ → Finset E) (hR : ∀ t < s, A t ∪ B t = R)
    (hdisj : ∀ t < s, ∀ t' < s, t ≠ t' → Disjoint (A t ∩ B t) (A t' ∩ B t'))
    (hδ : ∀ t < s, ‖condProj W (keep (B t)) * condProj W (keep (A t)) - condProj W (keep R)‖ ≤ δ)
    (hA : ∀ t < s, HasHeatBathGap W (A t) c) (hB : ∀ t < s, HasHeatBathGap W (B t) c) :
    HasHeatBathGap W R (c * (1 - δ) * (s / (s + 1))) := by
  intro v
  set D : Finset E → ℝ := fun X ↦ ∑ e ∈ X, variance W {e} v with hD
  have hone : ∀ t ∈ range s, c * ((1 - δ) * variance W R v) ≤ D R + D (A t ∩ B t) := by
    intro t ht
    have ht := mem_range.mp ht
    have h₁ := one_sub_mul_variance_union_le hW (A := A t) (B := B t) (δ := δ)
      (by rw [hR t ht]; exact hδ t ht) v
    rw [hR t ht] at h₁
    have h₂ : D (A t) + D (B t) = D R + D (A t ∩ B t) := by
      rw [← hR t ht]
      exact (sum_union_inter).symm
    have h₃ : c * variance W (A t) v ≤ D (A t) := hA t ht v
    have h₄ : c * variance W (B t) v ≤ D (B t) := hB t ht v
    nlinarith [mul_le_mul_of_nonneg_left h₁ hc]
  have hoverlap : ∑ t ∈ range s, D (A t ∩ B t) ≤ D R := by
    rw [hD, ← sum_biUnion fun t ht t' ht' hne ↦
      hdisj t (mem_range.mp ht) t' (mem_range.mp ht') hne]
    refine sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ variance_nonneg W _ v
    obtain ⟨t, ht, he⟩ := mem_biUnion.mp he
    rw [← hR t (mem_range.mp ht)]
    exact mem_union_left _ (mem_inter.mp he).1
  have hsum := sum_le_sum hone
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hs : (0 : ℝ) < s + 1 := by positivity
  change _ ≤ D R
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hs]
  nlinarith

/-! ### Every finite region has a gap -/

private theorem fiberWeight_keep_eq_zero (W : (E → S) → ℝ) {A : Finset E} {x : E → S}
    (hx : keep A x ≠ x) : fiberWeight W (keep A) x = 0 := by
  rw [fiberWeight, filter_eq_empty_iff.mpr, sum_empty]
  rintro ω - rfl
  exact hx (keep_keep_of_subset subset_rfl ω)

/-- **Two disjoint regions.** If exchanging the configurations inside `A` between two
configurations which agree outside `A ∪ B` changes the product of their weights by a factor of at
least `m`, then `‖P_B P_A - P_{A ∪ B}‖ ≤ 1 - m`. -/
theorem norm_condProj_keep_sub_le_of_disjoint (hW : ∀ ω, 0 < W ω) {A B : Finset E}
    (hAB : Disjoint A B) {m : ℝ} (hm : m ≤ 1)
    (h : ∀ σ τ : E → S, (∀ e ∉ A ∪ B, σ e = τ e) →
      m * (W (A.piecewise σ τ) * W (B.piecewise σ τ)) ≤ W σ * W τ) :
    ‖condProj W (keep B) * condProj W (keep A) - condProj W (keep (A ∪ B))‖ ≤ 1 - m := by
  refine norm_condProj_mul_condProj_sub_le_of_minorization hW (keep (A ∪ B)) (keep (A ∪ B))
    (fun ω ↦ (keep_keep_of_subset subset_union_left ω).symm)
    (fun ω ↦ (keep_keep_of_subset subset_union_right ω).symm) hm fun x y hxy ↦ ?_
  have hW0 : ∀ s : Finset (E → S), 0 ≤ ∑ ω ∈ s, W ω := fun s ↦ sum_nonneg fun ω _ ↦ (hW ω).le
  by_cases hx : keep A x = x
  swap
  · rw [fiberWeight_keep_eq_zero W hx, zero_mul, mul_zero]
    exact mul_nonneg (hW0 _) (hW0 _)
  by_cases hy : keep B y = y
  swap
  · rw [fiberWeight_keep_eq_zero W hy, mul_zero, mul_zero]
    exact mul_nonneg (hW0 _) (hW0 _)
  -- the only configuration over `(x, y)`
  set τ : E → S := A.piecewise y x with hτ
  have hxy' := keep_eq_keep_iff.mp hxy
  have hτA : ∀ e ∉ A, τ e = x e := fun e he ↦ piecewise_eq_of_notMem _ _ _ he
  have hτB : ∀ e ∉ B, τ e = y e := fun e he ↦ by
    by_cases hA : e ∈ A
    · exact piecewise_eq_of_mem _ _ _ hA
    · rw [hτA e hA, hxy' e (by simp [hA, he])]
  have hτx : keep A τ = x := by rw [← hx]; exact keep_eq_keep_iff.mpr hτA
  have hτy : keep B τ = y := by rw [← hy]; exact keep_eq_keep_iff.mpr hτB
  have hJ : W τ ≤ jointWeight W (keep A) (keep B) x y :=
    single_le_sum (f := W) (fun ω _ ↦ (hW ω).le) (by simp [hτx, hτy])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hJ (hW0 _))
  rw [fiberWeight, fiberWeight, fiberWeight, sum_mul_sum, ← sum_product', mul_sum, mul_sum]
  -- the pair `(ω, ω')` over `(x, y)` is sent to the configuration equal to `ω` on `A`, `ω'` off `A`
  set φ : (E → S) × (E → S) → E → S := fun ω ↦ A.piecewise ω.1 ω.2 with hφ
  set F := (univ.filter fun ω ↦ keep A ω = x) ×ˢ univ.filter fun ω ↦ keep B ω = y with hF
  have hF₁ : ∀ ω ∈ F, A.piecewise (φ ω) τ = ω.1 := by
    intro ω hω
    have h₁ : keep A ω.1 = x := (mem_filter.mp (mem_product.mp hω).1).2
    funext e
    by_cases hA : e ∈ A
    · simp [hφ, hA]
    · rw [piecewise_eq_of_notMem _ _ _ hA, hτA e hA, ← h₁, keep_of_notMem _ hA]
  have hF₂ : ∀ ω ∈ F, B.piecewise (φ ω) τ = ω.2 := by
    intro ω hω
    have h₂ : keep B ω.2 = y := (mem_filter.mp (mem_product.mp hω).2).2
    funext e
    by_cases hB : e ∈ B
    · simp [hφ, hB, disjoint_right.mp hAB hB]
    · rw [piecewise_eq_of_notMem _ _ _ hB, hτB e hB, ← h₂, keep_of_notMem _ hB]
  have hφτ : ∀ ω ∈ F, ∀ e ∉ A ∪ B, φ ω e = τ e := by
    intro ω hω e he
    have hA : e ∉ A := fun h ↦ he (mem_union_left _ h)
    have hB : e ∉ B := fun h ↦ he (mem_union_right _ h)
    have h₂ := congrFun (hF₂ ω hω) e
    rw [piecewise_eq_of_notMem _ _ _ hB] at h₂
    rw [h₂]
    exact piecewise_eq_of_notMem _ _ _ hA
  have hinj : Set.InjOn φ F := fun ω hω ω' hω' heq ↦
    Prod.ext ((hF₁ ω hω).symm.trans ((congrArg (A.piecewise · τ) heq).trans (hF₁ ω' hω')))
      ((hF₂ ω hω).symm.trans ((congrArg (B.piecewise · τ) heq).trans (hF₂ ω' hω')))
  calc ∑ ω ∈ F, m * (W ω.1 * W ω.2) ≤ ∑ ω ∈ F, W τ * W (φ ω) := by
        refine sum_le_sum fun ω hω ↦ ?_
        have := h (φ ω) τ (hφτ ω hω)
        rwa [hF₁ ω hω, hF₂ ω hω, mul_comm (W (φ ω))] at this
    _ = ∑ σ ∈ F.image φ, W τ * W σ := (sum_image (f := fun σ ↦ W τ * W σ) hinj).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun σ hσ ↦ ?_) fun σ _ _ ↦
          mul_nonneg (hW τ).le (hW σ).le
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hσ
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [keep_eq_keep_iff.mpr (hφτ ω hω), ← hτx, keep_keep_of_subset subset_union_left]

/-- **Two regions which cover the system.** If the joint weight of the configurations outside `A`
and outside `B` is between `α` and `β`, then `‖P_B P_A - P_{A ∪ B}‖ ≤ 1 - (α / β)²`. -/
theorem norm_condProj_keep_sub_le_of_union_eq_univ (hW : ∀ ω, 0 < W ω) {A B : Finset E}
    (hAB : A ∪ B = univ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (h : ∀ x y, keep A x = x → keep B y = y →
      α ≤ jointWeight W (keep A) (keep B) x y ∧ jointWeight W (keep A) (keep B) x y ≤ β) :
    ‖condProj W (keep B) * condProj W (keep A) - condProj W (keep (A ∪ B))‖ ≤
      1 - (α / β) ^ 2 := by
  have hβ : 0 < β := hα.trans_le hαβ
  refine norm_condProj_mul_condProj_sub_le_of_minorization hW (keep (A ∪ B)) (keep (A ∪ B))
    (fun ω ↦ (keep_keep_of_subset subset_union_left ω).symm)
    (fun ω ↦ (keep_keep_of_subset subset_union_right ω).symm)
    (pow_le_one₀ (by positivity) ((div_le_one hβ).mpr hαβ)) fun x y _ ↦ ?_
  have hW0 : ∀ s : Finset (E → S), 0 ≤ ∑ ω ∈ s, W ω := fun s ↦ sum_nonneg fun ω _ ↦ (hW ω).le
  by_cases hx : keep A x = x
  swap
  · rw [fiberWeight_keep_eq_zero W hx, zero_mul, mul_zero]
    exact mul_nonneg (hW0 _) (hW0 _)
  by_cases hy : keep B y = y
  swap
  · rw [fiberWeight_keep_eq_zero W hy, mul_zero, mul_zero]
    exact mul_nonneg (hW0 _) (hW0 _)
  set X := univ.filter fun x : E → S ↦ keep A x = x with hX
  set Y := univ.filter fun y : E → S ↦ keep B y = y with hY
  have hkeep : ∀ (A : Finset E) (ω : E → S), keep A ω ∈ univ.filter fun x ↦ keep A x = x :=
    fun A ω ↦ mem_filter.mpr ⟨mem_univ _, keep_keep_of_subset subset_rfl ω⟩
  have h₁ : ∀ x, fiberWeight W (keep A) x = ∑ y ∈ Y, jointWeight W (keep A) (keep B) x y :=
    fun x ↦ by
      rw [fiberWeight, ← sum_fiberwise_of_maps_to (g := keep B) (t := Y) fun ω _ ↦ hkeep B ω]
      exact sum_congr rfl fun y _ ↦ by rw [filter_filter, jointWeight]
  have h₂ : fiberWeight W (keep B) y = ∑ x ∈ X, jointWeight W (keep A) (keep B) x y := by
    rw [fiberWeight, ← sum_fiberwise_of_maps_to (g := keep A) (t := X) fun ω _ ↦ hkeep A ω]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [filter_filter, jointWeight]
    simp only [and_comm]
  have h₃ : fiberWeight W (keep (A ∪ B)) (keep (A ∪ B) x) =
      ∑ x ∈ X, ∑ y ∈ Y, jointWeight W (keep A) (keep B) x y := by
    have huniv : (univ.filter fun ω : E → S ↦ keep (A ∪ B) ω = keep (A ∪ B) x) = univ :=
      filter_true_of_mem fun ω _ ↦ keep_eq_keep_iff.mpr fun e he ↦ absurd (hAB ▸ mem_univ e) he
    rw [fiberWeight, huniv,
      ← sum_fiberwise_of_maps_to (g := keep A) (t := X) fun ω _ ↦ hkeep A ω]
    exact sum_congr rfl fun x _ ↦ h₁ x
  have b₁ : fiberWeight W (keep A) x ≤ #Y * β := by
    rw [h₁, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy ↦ (h x y hx (mem_filter.mp hy).2).2
  have b₂ : fiberWeight W (keep B) y ≤ #X * β := by
    rw [h₂, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx ↦ (h x y (mem_filter.mp hx).2 hy).2
  have b₃ : #X * (#Y * α) ≤ fiberWeight W (keep (A ∪ B)) (keep (A ∪ B) x) := by
    rw [h₃, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx ↦ card_nsmul_le_sum _ _ _ fun y hy ↦
      (h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2).1
  calc (α / β) ^ 2 * (fiberWeight W (keep A) x * fiberWeight W (keep B) y)
      ≤ (α / β) ^ 2 * ((#Y * β) * (#X * β)) := by
        gcongr
        exact hW0 _
    _ = α * (#X * (#Y * α)) := by field_simp
    _ ≤ _ := mul_le_mul (h x y hx hy).1 b₃ (by positivity) (hα.le.trans (h x y hx hy).1)

/-- **Every finite region has a gap.** Suppose that for every site `e` of `A` the weight is, up to
factors between `α > 0` and `β`, independent of the configuration at `e`. Then `A` has the gap
`(α / β)^{2 |A|}`, whatever the configuration outside `A` and the rest of the system are. -/
theorem hasHeatBathGap_pow_card (hW : ∀ ω, 0 < W ω) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (A : Finset E)
    (h : ∀ e ∈ A, ∃ V : (E → S) → ℝ, (∀ ω ω', (∀ e' ≠ e, ω e' = ω' e') → V ω = V ω') ∧
      (∀ ω, 0 ≤ V ω) ∧ ∀ ω, α * V ω ≤ W ω ∧ W ω ≤ β * V ω) :
    HasHeatBathGap W A (((α / β) ^ 2) ^ #A) := by
  have hβ : 0 < β := hα.trans_le hαβ
  set m := (α / β) ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hβ).mpr hαβ)
  induction A using Finset.induction_on with
  | empty =>
    intro v
    rw [variance_empty hW, mul_zero, sum_empty]
  | insert e A he ih =>
    intro v
    obtain ⟨V, hV, hV0, hWV⟩ := h e (mem_insert_self e A)
    have hih := ih (fun e' he' ↦ h e' (mem_insert_of_mem he')) v
    have hdisj : Disjoint A {e} := disjoint_singleton_right.mpr he
    have hδ := norm_condProj_keep_sub_le_of_disjoint hW hdisj hm1 fun σ τ hστ ↦ by
      have h₁ : V (A.piecewise σ τ) = V σ := hV _ _ fun e' he' ↦ by
        by_cases hA : e' ∈ A
        · exact piecewise_eq_of_mem _ _ _ hA
        · rw [piecewise_eq_of_notMem _ _ _ hA, hστ e' (by simp [hA, he'])]
      have h₂ : V (({e} : Finset E).piecewise σ τ) = V τ := hV _ _ fun e' he' ↦
        piecewise_eq_of_notMem _ _ _ (by simpa using he')
      have b₁ := (hWV (A.piecewise σ τ)).2
      have b₂ := (hWV (({e} : Finset E).piecewise σ τ)).2
      rw [h₁] at b₁
      rw [h₂] at b₂
      calc m * (W (A.piecewise σ τ) * W (({e} : Finset E).piecewise σ τ))
          ≤ m * ((β * V σ) * (β * V τ)) := by
            gcongr
            · exact (hW _).le
            · exact mul_nonneg hβ.le (hV0 σ)
        _ = (α * V σ) * (α * V τ) := by
            rw [hm]
            field_simp
        _ ≤ W σ * W τ := mul_le_mul (hWV σ).1 (hWV τ).1 (mul_nonneg hα.le (hV0 τ)) (hW σ).le
    have htwo := one_sub_mul_variance_union_le hW hδ v
    rw [sub_sub_cancel, union_comm, ← insert_eq] at htwo
    rw [card_insert_of_notMem he, sum_insert he, pow_succ]
    have hp0 : 0 ≤ m ^ #A := pow_nonneg hm0.le _
    have hp1 : m ^ #A ≤ 1 := pow_le_one₀ hm0.le hm1
    have hvar := variance_nonneg W {e} v
    calc m ^ #A * m * variance W (insert e A) v = m ^ #A * (m * variance W (insert e A) v) :=
          mul_assoc _ _ _
      _ ≤ m ^ #A * (variance W A v + variance W {e} v) := mul_le_mul_of_nonneg_left htwo hp0
      _ ≤ variance W {e} v + ∑ e' ∈ A, variance W {e'} v := by nlinarith

end LGT.HeatBath
