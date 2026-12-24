/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowComparison
import LGTLean.Net.LocalSchriefferWolff.Potential
import LGTLean.Net.SchriefferWolff.AdjointSeries

/-!
# Lieb–Robinson bounds on a net of local algebras

Let `G = Σ_Z Φ_Z` be the operator of a local self-adjoint potential on a net of local algebras in a
C*-algebra, over a finite set of sites, `τ_t(B) = e^{itG} B e^{-itG}`, and `ω ≥ 0` a function on the
sites that the potential changes at a bounded rate:
```
Σ_{Z ∋ x} ‖Φ_Z‖ Σ_{y ∈ Z} ω(y) ≤ J ω(x)    for every site x .
```
If `B` is localized in a region on which `ω ≥ 1`, then for every region `Z` and every `X ∈ 𝔄(Z)`
```
‖[X, τ_t(B)]‖ ≤ 2 ‖X‖ ‖B‖ e^{2 J |t|} Σ_{x ∈ Z} ω(x) .
```
No distance enters. For the terms of a potential that is supported on connected regions of a graph
and decays exponentially in the number of their sites, `ω(x) = e^{-μ d(x, y)}` gives the usual light
cone (`LGTLean.Net.LightCone`).

For an arbitrary potential `Ψ`, whose number of terms may be proportional to the number of sites,
```
Σ_Z ‖[Ψ_Z, τ_t(B)]‖ ≤ 2 ‖B‖ ‖Ψ‖_0 Σ_x min(1, e^{2 J |t|} ω(x)) ,
```
and the last sum is the number of sites in the light cone. By Duhamel's formula it bounds the
difference of the evolutions of `B` under two generators that differ by `Ψ`.

The bound of the commutator is proved as follows. With the terms `G_Z` that meet `Z`, `X` commutes
with `G - G_Z`, so that `‖[X, τ_t(B)]‖ = ‖[X, B_t]‖` for `B_t = e^{-it(G - G_Z)} τ_t(B) e^{it(G -
G_Z)}`, and `B_t' = i e^{-it(G - G_Z)} [G_Z, τ_t(B)] e^{it(G - G_Z)}`. This bounds the commutator
with `X` by the time integral of the commutators with the terms that meet `Z`, and is iterated.

Compare `ManyBody.heisenbergCommutatorNorm_le_graphDistance_of_disjoint` of QICLean, for matrices
and in terms of a graph distance.

This file mentions no gauge theory and belongs in QICLean.

Source: Lieb and Robinson, Commun. Math. Phys. 28, 251 (1972); the form with weights follows
Nachtergaele and Sims. It is `lem: lr` of arXiv:1509.05386, line 1192, without a
condition on the dimension.

## Main results

* `ManyBody.norm_lie_flow_le_of_deriv` — the bound by the terms that meet the region, one step.
* `ManyBody.norm_lie_flow_le` — the Lieb–Robinson bound with a weight.
* `ManyBody.sum_norm_lie_flow_le` — the sum over the terms of another potential.
-/

open Finset NormedSpace LGT.PeriodicAverage

namespace ManyBody

open Potential

/-- `Σ_{k < n} s^k / k!`. -/
private noncomputable def expPartial (n : ℕ) (s : ℝ) : ℝ := ∑ k ∈ range n, s ^ k / k.factorial

private theorem hasDerivAt_expPartial (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun t ↦ expPartial (n + 1) (c * t)) (c * expPartial n (c * t)) t := by
  have h : ∀ k : ℕ, HasDerivAt (fun t : ℝ ↦ (c * t) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (c * ((c * t) ^ k / (k.factorial : ℝ))) t := fun k ↦ by
    refine ((((hasDerivAt_id t).const_mul c).pow (k + 1)).div_const _).congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    simp only [id_eq, mul_one]
    field_simp
  have h1 := (HasDerivAt.fun_sum fun k (_ : k ∈ range n) ↦ h k).const_add (1 : ℝ)
  simp only [expPartial, sum_range_succ' _ n, mul_sum]
  simpa [add_comm] using h1

private theorem hasDerivAt_pow_div (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun t ↦ (c * t) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (c * ((c * t) ^ n / (n.factorial : ℝ))) t := by
  refine ((((hasDerivAt_id t).const_mul c).pow (n + 1)).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  simp only [id_eq, mul_one]
  field_simp

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {𝔄 : LocalNet ℂ V A} {Φ : Finset V → A}

omit [Fintype V] [DecidableEq V] in
/-- The elements of the algebra of the empty region commute with every local element. -/
theorem LocalNet.commute_of_mem_empty {X B : A} (hX : X ∈ 𝔄.region ∅) {S : Finset V}
    (hB : B ∈ 𝔄.region S) : Commute X B :=
  𝔄.commute_of_disjoint (disjoint_empty_left S) hX hB

omit [DecidableEq V] in
theorem isSelfAdjoint_total (hΦs : star Φ = Φ) : IsSelfAdjoint (total Φ) := by
  rw [IsSelfAdjoint, total, star_sum]
  exact sum_congr rfl fun Z _ ↦ congrFun hΦs Z

section Step

variable (hΦ : IsLocal 𝔄 Φ) (hΦs : star Φ = Φ)
include hΦ hΦs

/-- **One step**: a bound of the commutators of `τ_s(B)` with the terms that meet `Z` bounds the
growth of the commutator with an element of `𝔄(Z)`. If
`2 ‖X‖ Σ_{Y ∩ Z ≠ ∅} ‖[Φ_Y, τ_s(B)]‖ ≤ b'(s)` for `s ≥ 0` and `‖[X, B]‖ ≤ b(0)`, then
`‖[X, τ_t(B)]‖ ≤ b(t)` for `t ≥ 0`. -/
theorem norm_lie_flow_le_of_deriv {Z : Finset V} {X : A} (hX : X ∈ 𝔄.region Z) (B : A)
    {b b' : ℝ → ℝ} (hb : ∀ t, HasDerivAt b (b' t) t) (h0 : ‖⁅X, B⁆‖ ≤ b 0)
    (h : ∀ s, 0 ≤ s →
      2 * ‖X‖ * ∑ Y with ¬Disjoint Y Z, ‖⁅Φ Y, flow (total Φ) s B⁆‖ ≤ b' s)
    {t : ℝ} (ht : 0 ≤ t) : ‖⁅X, flow (total Φ) t B⁆‖ ≤ b t := by
  set G := total Φ with hG
  set GZ : A := ∑ Y with ¬Disjoint Y Z, Φ Y with hGZ
  set R : A := ∑ Y with Disjoint Y Z, Φ Y with hR
  have hsplit : G = GZ + R := by
    rw [hG, total, hGZ, hR, add_comm]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hs : ∀ Y, star (Φ Y) = Φ Y := congrFun hΦs
  have hRs : IsSelfAdjoint R := by
    rw [IsSelfAdjoint, hR, star_sum]
    exact sum_congr rfl fun Y _ ↦ hs Y
  have hXR : Commute X R := Commute.sum_right _ _ _ fun Y hY ↦
    (𝔄.commute_of_disjoint (mem_filter.mp hY).2 (hΦ Y) hX).symm
  -- the evolution in the frame of the terms that do not meet `Z`
  set F : ℝ → A := fun s ↦ ⁅X, flow R (-s) (flow G s B)⁆ with hF
  have h1 : ∀ s, F s = flow R (-s) ⁅X, flow G s B⁆ := fun s ↦ by
    simp only [hF, Ring.lie_def]
    rw [flow_sub, flow_mul_left _ _ _ hXR, flow_mul_right _ _ _ hXR]
  have hnF : ∀ s, ‖F s‖ = ‖⁅X, flow G s B⁆‖ := fun s ↦ by
    rw [h1, norm_flow_eq hRs]
  have hder : ∀ s, HasDerivAt F ⁅X, flow R (-s) ⁅Complex.I • GZ, flow G s B⁆⁆ s := fun s ↦ by
    have h2 := hasDerivAt_flow_comp R (hasDerivAt_neg s) (hasDerivAt_flow G B s)
    have h3 : ⁅Complex.I • GZ, flow G s B⁆ =
        ⁅Complex.I • G, flow G s B⁆ - ⁅Complex.I • R, flow G s B⁆ := by
      rw [hsplit]
      simp only [Ring.lie_def, smul_add]
      noncomm_ring
    rw [neg_one_smul, lie_smul_flow, neg_add_eq_sub, ← flow_sub, ← h3] at h2
    exact (h2.const_mul X).fun_sub (h2.mul_const X)
  have hcF : Continuous F := continuous_iff_continuousAt.mpr fun s ↦ (hder s).continuousAt
  rw [← hnF]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := F) (a := 0) (b := t)
    hcF.continuousOn (fun s _ ↦ (hder s).hasDerivWithinAt)
    (by simpa [hF] using h0) hb (fun s hs ↦ ?_) ⟨ht, le_rfl⟩
  refine le_trans ?_ (h s hs.1)
  refine (norm_lie_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [norm_flow_eq hRs, smul_lie', norm_smul, Complex.norm_I, one_mul, hGZ, Ring.lie_def, sum_mul,
    mul_sum, ← sum_sub_distrib]
  exact norm_sum_le _ _

private theorem norm_lie_flow_le_nonneg {ω : V → ℝ} (hω : ∀ x, 0 ≤ ω x) {J : ℝ} (hJ : 0 ≤ J)
    (hωJ : ∀ x, ∑ Y with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x) {S₀ : Finset V}
    (hS : ∀ x ∈ S₀, 1 ≤ ω x) {B : A} (hB : B ∈ 𝔄.region S₀) {Z : Finset V} {X : A}
    (hX : X ∈ 𝔄.region Z) {t : ℝ} (ht : 0 ≤ t) :
    ‖⁅X, flow (total Φ) t B⁆‖ ≤
      2 * ‖X‖ * ‖B‖ * (Real.exp (2 * J * t) * ∑ x ∈ Z, ω x) := by
  set J₁ : ℝ := ∑ Y, ‖Φ Y‖ * #Y with hJ₁
  have hJ₁0 : 0 ≤ J₁ := by positivity
  -- the row bounds for the two weights
  have hrow : ∀ {f : V → ℝ} {K : ℝ}, (∀ x, 0 ≤ f x) →
      (∀ x, ∑ Y with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, f y ≤ K * f x) → ∀ Z : Finset V,
      ∑ Y with ¬Disjoint Y Z, ‖Φ Y‖ * ∑ y ∈ Y, f y ≤ K * ∑ x ∈ Z, f x := by
    intro f K hf h Z
    refine (sum_not_disjoint_le_sum (fun Y ↦ mul_nonneg (norm_nonneg _)
      (sum_nonneg fun y _ ↦ hf y)) Z).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun x _ ↦ h x
  have h1row : ∀ Z : Finset V, ∑ Y with ¬Disjoint Y Z, ‖Φ Y‖ * #Y ≤ J₁ * #Z := fun Z ↦ by
    have h := hrow (f := fun _ ↦ 1) (K := J₁) (fun _ ↦ zero_le_one) (fun x ↦ by
      rw [mul_one]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity) Z
    simpa using h
  have key : ∀ n : ℕ, ∀ (Z : Finset V) (X : A), X ∈ 𝔄.region Z → ∀ t : ℝ, 0 ≤ t →
      ‖⁅X, flow (total Φ) t B⁆‖ ≤ 2 * ‖X‖ * ‖B‖ * ((∑ x ∈ Z, ω x) * expPartial n (2 * J * t) +
        #Z * ((2 * J₁ * t) ^ n / n.factorial)) := by
    intro n
    induction n with
    | zero =>
      intro Z X hX t _
      rcases Z.eq_empty_or_nonempty with rfl | hZ
      · have h1 : Commute X (total Φ) := Commute.sum_right _ _ _ fun Y _ ↦
          LocalNet.commute_of_mem_empty hX (hΦ Y)
        have h2 : Commute X (flow (total Φ) t B) := by
          rw [Commute, SemiconjBy, ← flow_mul_left _ _ _ h1, ← flow_mul_right _ _ _ h1,
            (LocalNet.commute_of_mem_empty hX hB).eq]
        rw [Ring.lie_def, h2.eq, sub_self, norm_zero]
        simp
      · have h1 : (1 : ℝ) ≤ #Z := by exact_mod_cast hZ.card_pos
        refine (norm_lie_le _ _).trans ?_
        rw [norm_flow_eq (isSelfAdjoint_total hΦs)]
        simp only [expPartial, range_zero, sum_empty, mul_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        have h2 : 0 ≤ ‖X‖ * ‖B‖ := by positivity
        nlinarith
    | succ n ih =>
      intro Z X hX t ht
      have hw : 0 ≤ ∑ x ∈ Z, ω x := sum_nonneg fun x _ ↦ hω x
      refine norm_lie_flow_le_of_deriv hΦ hΦs hX B
        (b := fun t ↦ 2 * ‖X‖ * ‖B‖ * ((∑ x ∈ Z, ω x) * expPartial (n + 1) (2 * J * t) +
          #Z * ((2 * J₁ * t) ^ (n + 1) / ((n + 1).factorial : ℝ))))
        (fun t ↦ (((hasDerivAt_expPartial n (2 * J) t).const_mul _).add
          ((hasDerivAt_pow_div n (2 * J₁) t).const_mul _)).const_mul _) ?_ (fun s hs ↦ ?_) ht
      · have h1 : expPartial (n + 1) (2 * J * 0) = 1 := by
          simp [expPartial, sum_range_succ']
        have h2 : (2 * J₁ * 0 : ℝ) ^ (n + 1) = 0 := by simp
        rw [h1, h2, zero_div, mul_zero, add_zero, mul_one]
        by_cases hd : Disjoint Z S₀
        · rw [Ring.lie_def, (𝔄.commute_of_disjoint hd hX hB).eq, sub_self, norm_zero]
          positivity
        · obtain ⟨x, hxZ, hxS⟩ := not_disjoint_iff.mp hd
          have h3 : 1 ≤ ∑ x ∈ Z, ω x :=
            (hS x hxS).trans (single_le_sum (fun y _ ↦ hω y) hxZ)
          have h4 : 0 ≤ ‖X‖ * ‖B‖ := by positivity
          exact (norm_lie_le _ _).trans (by nlinarith)
      · set e := expPartial n (2 * J * s) with he
        set p := (2 * J₁ * s) ^ n / (n.factorial : ℝ) with hp
        have he0 : 0 ≤ e := sum_nonneg fun k _ ↦ by positivity
        have hp0 : 0 ≤ p := by positivity
        have h1 : ∑ Y with ¬Disjoint Y Z, ‖⁅Φ Y, flow (total Φ) s B⁆‖ ≤
            2 * ‖B‖ * (e * (J * ∑ x ∈ Z, ω x) + p * (J₁ * #Z)) := by
          calc _ ≤ ∑ Y with ¬Disjoint Y Z, 2 * ‖Φ Y‖ * ‖B‖ * ((∑ x ∈ Y, ω x) * e + #Y * p) :=
                sum_le_sum fun Y _ ↦ ih Y _ (hΦ Y) s hs
            _ = 2 * ‖B‖ * (e * ∑ Y with ¬Disjoint Y Z, ‖Φ Y‖ * ∑ x ∈ Y, ω x +
                  p * ∑ Y with ¬Disjoint Y Z, ‖Φ Y‖ * #Y) := by
                simp only [mul_sum (s := filter _ _), ← sum_add_distrib]
                exact sum_congr rfl fun Y _ ↦ by ring
            _ ≤ _ := by
                gcongr
                · exact hrow hω hωJ Z
                · exact h1row Z
        calc _ ≤ 2 * ‖X‖ * (2 * ‖B‖ * (e * (J * ∑ x ∈ Z, ω x) + p * (J₁ * #Z))) := by gcongr
          _ = _ := by ring
  -- the limit of infinitely many steps
  have hlim1 : Filter.Tendsto (fun n ↦ expPartial n (2 * J * t)) Filter.atTop
      (nhds (Real.exp (2 * J * t))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (2 * J * t)).hasSum.tendsto_sum_nat
  have hlim := ((hlim1.const_mul (∑ x ∈ Z, ω x)).add
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * J₁ * t)).const_mul (#Z : ℝ))).const_mul
      (2 * ‖X‖ * ‖B‖)
  refine (ge_of_tendsto' hlim fun n ↦ key n Z X hX t ht).trans_eq ?_
  ring

/-- **The Lieb–Robinson bound with a weight.** Let `ω ≥ 0` be a function on the sites with
`Σ_{Y ∋ x} ‖Φ_Y‖ Σ_{y ∈ Y} ω(y) ≤ J ω(x)` for every `x`, and `B ∈ 𝔄(S₀)` with `ω ≥ 1` on `S₀`. Then
`‖[X, τ_t(B)]‖ ≤ 2 ‖X‖ ‖B‖ e^{2 J |t|} Σ_{x ∈ Z} ω(x)` for every region `Z` and `X ∈ 𝔄(Z)`. -/
theorem norm_lie_flow_le {ω : V → ℝ} (hω : ∀ x, 0 ≤ ω x) {J : ℝ} (hJ : 0 ≤ J)
    (hωJ : ∀ x, ∑ Y with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x) {S₀ : Finset V}
    (hS : ∀ x ∈ S₀, 1 ≤ ω x) {B : A} (hB : B ∈ 𝔄.region S₀) {Z : Finset V} {X : A}
    (hX : X ∈ 𝔄.region Z) (t : ℝ) :
    ‖⁅X, flow (total Φ) t B⁆‖ ≤
      2 * ‖X‖ * ‖B‖ * (Real.exp (2 * J * |t|) * ∑ x ∈ Z, ω x) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_lie_flow_le_nonneg hΦ hΦs hω hJ hωJ hS hB hX ht
  · have h1 : flow (total Φ) t B = flow (total (-Φ)) (-t) B := by
      have h2 : total (-Φ) = -total Φ := by simp [total]
      rw [h2, flow_neg_generator, neg_neg]
    rw [h1, abs_of_nonpos ht]
    exact norm_lie_flow_le_nonneg (Φ := -Φ) (fun Y ↦ neg_mem (hΦ Y)) (by rw [star_neg, hΦs]) hω hJ
      (fun x ↦ by simpa using hωJ x) hS hB hX (neg_nonneg.mpr ht)

/-- **The commutators with all terms of another potential**: under the hypotheses of
`norm_lie_flow_le`, `Σ_Z ‖[Ψ_Z, τ_t(B)]‖ ≤ 2 ‖B‖ ‖Ψ‖_0 Σ_x min(1, e^{2 J |t|} ω(x))` for every
local potential `Ψ`. -/
theorem sum_norm_lie_flow_le {ω : V → ℝ} (hω : ∀ x, 0 ≤ ω x) {J : ℝ} (hJ : 0 ≤ J)
    (hωJ : ∀ x, ∑ Y with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x) {S₀ : Finset V}
    (hS : ∀ x ∈ S₀, 1 ≤ ω x) {B : A} (hB : B ∈ 𝔄.region S₀) {Ψ : Finset V → A}
    (hΨ : IsLocal 𝔄 Ψ) (t : ℝ) :
    ∑ Z, ‖⁅Ψ Z, flow (total Φ) t B⁆‖ ≤
      2 * ‖B‖ * localNorm 0 Ψ * ∑ x, min 1 (Real.exp (2 * J * |t|) * ω x) := by
  set m : V → ℝ := fun x ↦ min 1 (Real.exp (2 * J * |t|) * ω x) with hm
  have hm0 : ∀ x, 0 ≤ m x := fun x ↦
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hω x))
  have h1 : ∀ Z, ‖⁅Ψ Z, flow (total Φ) t B⁆‖ ≤ 2 * ‖B‖ * (‖Ψ Z‖ * ∑ x ∈ Z, m x) := fun Z ↦ by
    have hn : 0 ≤ 2 * ‖Ψ Z‖ * ‖B‖ := by positivity
    have h2 := norm_lie_flow_le hΦ hΦs hω hJ hωJ hS hB (hΨ Z) t
    rw [mul_sum] at h2
    by_cases hx : ∃ x ∈ Z, 1 ≤ Real.exp (2 * J * |t|) * ω x
    · obtain ⟨x, hxZ, hx1⟩ := hx
      have h3 : 1 ≤ ∑ x ∈ Z, m x := by
        have h4 : m x = 1 := min_eq_left hx1
        exact h4.symm.trans_le (single_le_sum (fun y _ ↦ hm0 y) hxZ)
      have h5 := norm_lie_le (Ψ Z) (flow (total Φ) t B)
      rw [norm_flow_eq (isSelfAdjoint_total hΦs)] at h5
      nlinarith
    · push Not at hx
      have h3 : ∑ x ∈ Z, m x = ∑ x ∈ Z, Real.exp (2 * J * |t|) * ω x :=
        sum_congr rfl fun x hxZ ↦ min_eq_right (hx x hxZ).le
      rw [h3]
      exact h2.trans_eq (by ring)
  calc _ ≤ ∑ Z, 2 * ‖B‖ * (‖Ψ Z‖ * ∑ x ∈ Z, m x) := sum_le_sum fun Z _ ↦ h1 Z
    _ = 2 * ‖B‖ * ∑ x, m x * ∑ Z with x ∈ Z, ‖Ψ Z‖ := by
        rw [← mul_sum]
        congr 1
        simp only [mul_sum, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun Z _ ↦ ?_
        rw [← sum_filter_add_sum_filter_not univ (· ∈ Z), filter_mem_eq_inter, univ_inter,
          sum_eq_zero (s := filter (· ∉ Z) univ) (fun x hx ↦ by simp [(mem_filter.mp hx).2]),
          add_zero]
        exact sum_congr rfl fun x hx ↦ by rw [ite_eq_left hx, mul_comm]
    _ ≤ 2 * ‖B‖ * ∑ x, m x * localNorm 0 Ψ := by
        gcongr with x _
        · exact hm0 x
        · exact sum_norm_le_localNorm_zero Ψ x
    _ = _ := by rw [← sum_mul]; ring

end Step

end ManyBody
