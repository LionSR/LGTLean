/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConnectedColouring
import LGTLean.Net.LiebRobinson
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The light cone of a local observable on a graph

A weight `ω ≥ 0` on the sites varies slowly on a family `P` of regions if
`ω(y) ≤ e^{μ (|Z| - 1)} ω(x)` for all `x, y` in a region `Z` of the family
(`ManyBody.IsSlowWeight`). An example is `ω(x) = Σ_{y ∈ S₀} e^{-μ d(x, y)}`, for the connected
regions of a graph (`ManyBody.isSlowWeight_distWeight`). For `Φ` supported on such regions with
`‖Φ‖_κ ≤ M`, `κ > μ`, the rate in the bounds of `LGTLean.Net.LiebRobinson` is
`J = e^{-μ} M / (e (κ - μ))`. Hence for `B ∈ 𝔄(S₀)`, `X ∈ 𝔄(Z)`
```
‖[X, τ_t(B)]‖ ≤ 2 ‖X‖ ‖B‖ Σ_{x ∈ Z} Σ_{y ∈ S₀} e^{-μ (d(x, y) - v |t|)},
v = 2 e^{-μ} M / (e μ (κ - μ)) ,
```
and for every potential `Ψ`
```
Σ_{Z ⊆ Λ} ‖[Ψ_Z, τ_t(B)]‖ ≤ 2 ‖B‖ ‖Ψ‖_0 L(t),     L(t) = Σ_{x ∈ Λ} min(1, e^{μ v |t|} ω(x)) .
```
If the balls of radius `r` around the sites of `S₀` have at most `c (1 + r)^d` sites, then
```
L(t) ≤ |S₀| c d! (1 - e^{-μ})^{-(d + 1)} (2 + v |t|)^d ,
```
the volume of the light cone, independent of the finite set `Λ` in which the evolution takes place.
The set of sites may be infinite.

This file mentions no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, `lem: lr`, line 1192, and `eq: integrals`, line 1212.

## Main definitions

* `ManyBody.IsSlowWeight` — weights that vary slowly on a family of regions.
* `ManyBody.distWeight` — the weight `Σ_{y ∈ S₀} e^{-μ d(x, y)}`.
* `ManyBody.coneSum` — the sum `Σ_{x ∈ Λ} min(1, e^a ω(x))`.
* `ManyBody.HasBallGrowth` — the growth of the balls in a graph.
* `ManyBody.lrRate`, `ManyBody.lrVelocity` — the rate `μ v` and the velocity `v`.
* `ManyBody.coneVolume` — the explicit bound of the volume of the light cone.

## Main results

* `ManyBody.IsSlowWeight.norm_lie_flow_le`, `ManyBody.IsSlowWeight.sum_norm_lie_flow_le`.
* `ManyBody.coneSum_distWeight_le`, `ManyBody.coneSum_lrRate_le` — the volume of the light cone.
-/

open Finset LGT.PeriodicAverage

namespace ManyBody

open Potential

variable {V : Type*}

/-! ### Weights that vary slowly -/

/-- **A weight that varies slowly on the regions of the family `P`** by at most the factor `e^μ`
per site, and is at least `1` on `S₀`. -/
structure IsSlowWeight (P : Finset V → Prop) (μ : ℝ) (S₀ : Finset V) (ω : V → ℝ) : Prop where
  /-- The weight is nonnegative. -/
  nonneg : ∀ x, 0 ≤ ω x
  /-- The weight is at least one on the region of the observable. -/
  one_le : ∀ x ∈ S₀, 1 ≤ ω x
  /-- The weight varies slowly. -/
  le_mul : ∀ Z, P Z → ∀ x ∈ Z, ∀ y ∈ Z, ω y ≤ Real.exp (μ * (#Z - 1)) * ω x

/-- The Lieb–Robinson rate `2 e^{-μ} M / (e (κ - μ))` of a potential of norm `M` at the decay rate
`κ`, for the weight exponent `μ`. -/
noncomputable def lrRate (M κ μ : ℝ) : ℝ :=
  2 * (Real.exp (-μ) * M / (Real.exp 1 * (κ - μ)))

/-- **The Lieb–Robinson velocity** `v = 2 e^{-μ} M / (e μ (κ - μ))`. -/
noncomputable def lrVelocity (M κ μ : ℝ) : ℝ := lrRate M κ μ / μ

/-- **The number of sites of `Λ` in the light cone**, `Σ_{x ∈ Λ} min(1, e^a ω(x))`. -/
noncomputable def coneSum (Λ : Finset V) (ω : V → ℝ) (a : ℝ) : ℝ :=
  ∑ x ∈ Λ, min 1 (Real.exp a * ω x)

theorem lrRate_nonneg {M κ μ : ℝ} (hM : 0 ≤ M) (h : μ < κ) : 0 ≤ lrRate M κ μ := by
  have : 0 < κ - μ := sub_pos.mpr h
  unfold lrRate
  positivity

theorem lrRate_mono {M M' κ μ : ℝ} (hM : M ≤ M') (h : μ < κ) :
    lrRate M κ μ ≤ lrRate M' κ μ := by
  have : 0 < κ - μ := sub_pos.mpr h
  unfold lrRate
  gcongr

section Cone

variable {P : Finset V → Prop} {μ : ℝ} {Λ S₀ : Finset V} {ω : V → ℝ}

theorem coneSum_nonneg (hω : ∀ x, 0 ≤ ω x) (a : ℝ) : 0 ≤ coneSum Λ ω a :=
  sum_nonneg fun x _ ↦ le_min zero_le_one (mul_nonneg (Real.exp_pos a).le (hω x))

theorem coneSum_mono (hω : ∀ x, 0 ≤ ω x) {a b : ℝ} (h : a ≤ b) : coneSum Λ ω a ≤ coneSum Λ ω b :=
  sum_le_sum fun x _ ↦ min_le_min_left 1
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (hω x))

/-- The light cone contains the region of the observable. -/
theorem IsSlowWeight.card_le_coneSum (hω : IsSlowWeight P μ S₀ ω) (hS : S₀ ⊆ Λ) {a : ℝ}
    (ha : 0 ≤ a) : (#S₀ : ℝ) ≤ coneSum Λ ω a := by
  have h : ∀ x ∈ S₀, (1 : ℝ) ≤ min 1 (Real.exp a * ω x) := fun x hx ↦
    le_min le_rfl (one_le_mul_of_one_le_of_one_le (Real.one_le_exp ha) (hω.one_le x hx))
  calc (#S₀ : ℝ) = ∑ x ∈ S₀, 1 := by simp
    _ ≤ ∑ x ∈ S₀, min 1 (Real.exp a * ω x) := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS fun x _ _ ↦
        le_min zero_le_one (mul_nonneg (Real.exp_pos a).le (hω.nonneg x))

variable [DecidableEq V] {A : Type*} {Φ : Finset V → A} {κ M : ℝ}

/-- The rate at which a potential supported on `P` changes a slowly varying weight. -/
theorem IsSlowWeight.sum_mul_sum_le [NormedRing A] (hω : IsSlowWeight P μ S₀ ω) (h : μ < κ)
    (hP : SupportedOn P Φ) (hM : NormLE κ Φ M) (x : V) :
    ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤
      Real.exp (-μ) * M / (Real.exp 1 * (κ - μ)) * ω x := by
  have hδ : 0 < κ - μ := sub_pos.mpr h
  have hω0 := hω.nonneg x
  calc _ ≤ ∑ Y ∈ Λ.powerset with x ∈ Y, Real.exp (-μ) / (Real.exp 1 * (κ - μ)) * ω x *
        (Real.exp (κ * #Y) * ‖Φ Y‖) := by
        refine sum_le_sum fun Y hY ↦ ?_
        by_cases hPY : P Y
        · have h1 : ∑ y ∈ Y, ω y ≤ #Y * (Real.exp (μ * (#Y - 1)) * ω x) := by
            rw [← nsmul_eq_mul]
            exact sum_le_card_nsmul _ _ _ fun y hy ↦
              hω.le_mul Y hPY x (mem_filter.mp hY).2 y hy
          have h2 := mul_exp_le (t := (#Y : ℝ)) hδ
          have h3 : Real.exp (μ * (#Y - 1)) = Real.exp (-μ) * Real.exp (μ * #Y) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have h4 : Real.exp (κ * #Y) = Real.exp ((κ - μ) * #Y) * Real.exp (μ * #Y) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc _ ≤ ‖Φ Y‖ * ((Real.exp 1 * (κ - μ))⁻¹ * Real.exp ((κ - μ) * #Y) *
                (Real.exp (μ * (#Y - 1)) * ω x)) := by
                gcongr
                exact h1.trans (by gcongr)
            _ = _ := by
                rw [h3, h4]
                field_simp
        · rw [hP Y hPY, norm_zero, zero_mul, mul_zero, mul_zero]
    _ ≤ Real.exp (-μ) / (Real.exp 1 * (κ - μ)) * ω x * M := by
        rw [← mul_sum]
        gcongr
        simpa using hM x Λ
    _ = _ := by ring

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} (hω : IsSlowWeight P μ S₀ ω) (h : μ < κ)
  (hΦ : IsLocal 𝔄 Φ) (hΦs : star Φ = Φ) (hP : SupportedOn P Φ) (hM : NormLE κ Φ M)
  {B : A} (hB : B ∈ 𝔄.region S₀)
include hω h hΦ hΦs hP hM hB

/-- **The Lieb–Robinson bound for a potential with exponential decay**:
`‖[X, τ_t(B)]‖ ≤ 2 ‖X‖ ‖B‖ e^{μ v |t|} Σ_{x ∈ Z} ω(x)` for `B ∈ 𝔄(S₀)` and `X ∈ 𝔄(Z)`. Compare
arXiv:1509.05386, `lem: lr`, line 1192. -/
theorem IsSlowWeight.norm_lie_flow_le {Z : Finset V} {X : A} (hX : X ∈ 𝔄.region Z) (t : ℝ) :
    ‖⁅X, flow (totalOn Λ Φ) t B⁆‖ ≤
      2 * ‖X‖ * ‖B‖ * (Real.exp (lrRate M κ μ * |t|) * ∑ x ∈ Z, ω x) := by
  exact ManyBody.norm_lie_flow_le hΦ hΦs hω.nonneg (hω.sum_mul_sum_le h hP hM) hω.one_le hB hX t

/-- **The commutators of an evolved local observable with all terms of a potential** are bounded
by the volume of the light cone: `Σ_{Z ⊆ Λ} ‖[Ψ_Z, τ_t(B)]‖ ≤ 2 ‖B‖ ‖Ψ‖_0 L(t)`. Compare
arXiv:1509.05386, `eq: integrals`, line 1212. -/
theorem IsSlowWeight.sum_norm_lie_flow_le {Ψ : Finset V → A} (hΨ : IsLocal 𝔄 Ψ) {C : ℝ}
    (hΨC : NormLE 0 Ψ C) (t : ℝ) :
    ∑ Z ∈ Λ.powerset, ‖⁅Ψ Z, flow (totalOn Λ Φ) t B⁆‖ ≤
      2 * ‖B‖ * C * coneSum Λ ω (lrRate M κ μ * |t|) := by
  exact ManyBody.sum_norm_lie_flow_le hΦ hΦs hω.nonneg (hω.sum_mul_sum_le h hP hM) hω.one_le hB hΨ
    hΨC t

end Cone

/-! ### The distance in a graph -/

section Graph

variable (Γ : SimpleGraph V) (μ : ℝ)

open Classical in
/-- `e^{-μ d(y, x)}`, and `0` if there is no path from `y` to `x`. -/
noncomputable def distDecay (y x : V) : ℝ :=
  if Γ.Reachable y x then Real.exp (-(μ * Γ.dist y x)) else 0

/-- **The weight `Σ_{y ∈ S₀} e^{-μ d(x, y)}`.** -/
noncomputable def distWeight (S₀ : Finset V) (x : V) : ℝ := ∑ y ∈ S₀, distDecay Γ μ y x

variable {Γ μ}

theorem distDecay_nonneg (y x : V) : 0 ≤ distDecay Γ μ y x := by
  unfold distDecay
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

/-- **The weight of the distance varies slowly on connected regions.** -/
theorem isSlowWeight_distWeight (hμ : 0 ≤ μ) (S₀ : Finset V) :
    IsSlowWeight (IsConnectedIn Γ) μ S₀ (distWeight Γ μ S₀) where
  nonneg x := sum_nonneg fun y _ ↦ distDecay_nonneg y x
  one_le x hx := by
    have h : distDecay Γ μ x x = 1 := by simp [distDecay]
    exact h.symm.trans_le (single_le_sum (fun y _ ↦ distDecay_nonneg y x) hx)
  le_mul Z hZ x hx y hy := by
    rw [distWeight, distWeight, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    have h1 := hZ.edist_le le_rfl hx hy
    have h2 : Γ.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
    have h3 : (Γ.dist x y : ℝ) ≤ #Z - 1 := by
      have h4 : 0 < #Z := card_pos.mpr ⟨x, hx⟩
      rw [← h2.coe_dist_eq_edist] at h1
      have h5 : Γ.dist x y ≤ #Z - 1 := by exact_mod_cast h1
      have h6 : ((#Z - 1 : ℕ) : ℝ) = #Z - 1 := by push_cast [Nat.cast_sub h4]; ring
      rw [← h6]
      exact_mod_cast h5
    unfold distDecay
    by_cases hz : Γ.Reachable z y
    · have hzx : Γ.Reachable z x := hz.trans h2.symm
      rw [ite_eq_left hz, ite_eq_left hzx, ← Real.exp_add]
      gcongr
      obtain ⟨p, hp⟩ := hz.exists_walk_length_eq_dist
      obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
      have h7 : Γ.dist z x ≤ Γ.dist z y + Γ.dist x y := by
        have h8 := SimpleGraph.dist_le (p.append q.reverse)
        rwa [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp, hq] at h8
      have h9 : (Γ.dist z x : ℝ) ≤ Γ.dist z y + Γ.dist x y := by exact_mod_cast h7
      nlinarith
    · rw [ite_eq_right hz]
      exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity)

/-- **The volume of the light cone** of one site at radius `ρ`, for balls of at most `c (1 + r)^d`
sites: `c d! (1 - e^{-μ})^{-(d + 1)} (2 + ρ)^d`. -/
noncomputable def coneVolume (c μ : ℝ) (d : ℕ) (ρ : ℝ) : ℝ :=
  c * d.factorial * (2 + ρ) ^ d / (1 - Real.exp (-μ)) ^ (d + 1)

/-- `Σ_j e^{-μ j} (1 + j)^d ≤ d! (1 - e^{-μ})^{-(d + 1)}`, for finite partial sums. -/
private theorem sum_exp_mul_pow_le {μ : ℝ} (hμ : 0 < μ) (d : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, Real.exp (-(μ * j)) * (1 + j) ^ d ≤
      d.factorial / (1 - Real.exp (-μ)) ^ (d + 1) := by
  set q := Real.exp (-μ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hμ)
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have h1 : ∀ j : ℕ, Real.exp (-(μ * j)) * (1 + j : ℝ) ^ d ≤
      d.factorial * (((j + d).choose d : ℝ) * q ^ j) := fun j ↦ by
    have h2 : Real.exp (-(μ * j)) = q ^ j := by
      rw [hq, ← Real.exp_natCast_mul]
      congr 1
      ring
    have h3 : (1 + j) ^ d ≤ d.factorial * (j + d).choose d := by
      rw [← Nat.ascFactorial_eq_factorial_mul_choose, add_comm 1 j]
      exact Nat.pow_succ_le_ascFactorial j.succ d
    have h4 : ((1 : ℝ) + j) ^ d ≤ d.factorial * (j + d).choose d := by exact_mod_cast h3
    rw [h2]
    calc _ ≤ q ^ j * (d.factorial * (j + d).choose d) := by gcongr
      _ = _ := by ring
  have hsum := (summable_choose_mul_geometric_of_norm_lt_one d hqn).mul_left (d.factorial : ℝ)
  calc _ ≤ ∑ j ∈ s, (d.factorial : ℝ) * (((j + d).choose d : ℝ) * q ^ j) :=
        sum_le_sum fun j _ ↦ h1 j
    _ ≤ ∑' j : ℕ, (d.factorial : ℝ) * (((j + d).choose d : ℝ) * q ^ j) :=
        hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = _ := by
        rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one d hqn]
        ring

/-- **The growth of the balls around the sites of `S₀`**: every finite set of sites at distance at
most `r` from a site of `S₀` has at most `c (1 + r)^d` elements. -/
def HasBallGrowth (Γ : SimpleGraph V) (S₀ : Finset V) (c : ℝ) (d : ℕ) : Prop :=
  ∀ y ∈ S₀, ∀ (r : ℕ) (F : Finset V), (∀ x ∈ F, Γ.edist y x ≤ r) → (#F : ℝ) ≤ c * (1 + r) ^ d

/-- On a finite set of sites, the growth of the balls in terms of the finite balls. -/
theorem hasBallGrowth_of_graphBall [Fintype V] {S₀ : Finset V} {c : ℝ} {d : ℕ}
    (h : ∀ y ∈ S₀, ∀ r : ℕ, (#(graphBall Γ y r) : ℝ) ≤ c * (1 + r) ^ d) :
    HasBallGrowth Γ S₀ c d := fun y hy r F hF ↦
  le_trans (by exact_mod_cast card_le_card fun x hx ↦ mem_graphBall.mpr (hF x hx)) (h y hy r)

/-- **The volume of the light cone in terms of the growth of the balls**: if every ball of radius
`r` around a site of `S₀` has at most `c (1 + r)^d` sites, then, for every `Λ`,
`Σ_{x ∈ Λ} min(1, e^{μ ρ} Σ_{y ∈ S₀} e^{-μ d(x, y)}) ≤ |S₀| c d! (1 - e^{-μ})^{-(d + 1)} (2 + ρ)^d`
for `ρ ≥ 0`. -/
theorem coneSum_distWeight_le (hμ : 0 < μ) {S₀ : Finset V} {c : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ c d) {ρ : ℝ} (hρ : 0 ≤ ρ) (Λ : Finset V) :
    coneSum Λ (distWeight Γ μ S₀) (μ * ρ) ≤ #S₀ * coneVolume c μ d ρ := by
  classical
  have h0 : ∀ y x, 0 ≤ Real.exp (μ * ρ) * distDecay Γ μ y x := fun y x ↦
    mul_nonneg (Real.exp_pos _).le (distDecay_nonneg y x)
  -- one site of `S₀` at a time
  have h1 : coneSum Λ (distWeight Γ μ S₀) (μ * ρ) ≤
      ∑ y ∈ S₀, ∑ x ∈ Λ, min 1 (Real.exp (μ * ρ) * distDecay Γ μ y x) := by
    rw [sum_comm, coneSum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [distWeight, mul_sum]
    by_cases hx : ∃ y ∈ S₀, 1 ≤ Real.exp (μ * ρ) * distDecay Γ μ y x
    · obtain ⟨y, hy, hy1⟩ := hx
      refine (min_le_left _ _).trans ?_
      have h2 : min 1 (Real.exp (μ * ρ) * distDecay Γ μ y x) = 1 := min_eq_left hy1
      exact h2.symm.trans_le
        (single_le_sum (f := fun y ↦ min 1 (Real.exp (μ * ρ) * distDecay Γ μ y x))
          (fun z _ ↦ le_min zero_le_one (h0 z x)) hy)
    · push Not at hx
      refine (min_le_right _ _).trans (sum_le_sum fun y hy ↦ ?_)
      rw [min_eq_right (hx y hy).le]
  refine h1.trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun y hy ↦ ?_
  have hc : 0 ≤ c := by
    have := (Nat.cast_nonneg _).trans (hball y hy 0 ∅ (by simp))
    simpa using this
  set r₀ := ⌈ρ⌉₊ with hr₀
  have hr1 : ρ ≤ r₀ := Nat.le_ceil ρ
  have hr2 : (r₀ : ℝ) < ρ + 1 := Nat.ceil_lt_add_one hρ
  set R : Finset V := {x ∈ Λ | Γ.Reachable y x} with hR
  have h3 : ∀ x ∈ R, min 1 (Real.exp (μ * ρ) * distDecay Γ μ y x) ≤
      Real.exp (-(μ * ((Γ.dist y x - r₀ : ℕ) : ℝ))) := fun x hx ↦ by
    rcases le_total (Γ.dist y x) r₀ with h | h
    · rw [Nat.sub_eq_zero_of_le h]
      simp
    · refine (min_le_right _ _).trans ?_
      rw [distDecay, ite_eq_left (mem_filter.mp hx).2, ← Real.exp_add]
      gcongr
      rw [Nat.cast_sub h]
      nlinarith
  have h4 : ∑ x ∈ Λ, min 1 (Real.exp (μ * ρ) * distDecay Γ μ y x) =
      ∑ x ∈ R, min 1 (Real.exp (μ * ρ) * distDecay Γ μ y x) := by
    refine (sum_subset (filter_subset _ _) fun x hxΛ hx ↦ ?_).symm
    have h5 : ¬Γ.Reachable y x := fun h ↦ hx (mem_filter.mpr ⟨hxΛ, h⟩)
    rw [distDecay, ite_eq_right h5, mul_zero, min_eq_right zero_le_one]
  have h5 : ∀ j : ℕ, (#{x ∈ R | Γ.dist y x - r₀ = j} : ℝ) ≤
      c * (2 + ρ) ^ d * (1 + j) ^ d := fun j ↦ by
    refine (hball y hy (r₀ + j) _ fun x hx ↦ ?_).trans ?_
    · obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      rw [← (mem_filter.mp hx1).2.coe_dist_eq_edist]
      have h7 : Γ.dist y x ≤ r₀ + j := by lia
      exact_mod_cast h7
    rw [mul_assoc, ← mul_pow]
    gcongr
    push_cast
    have h8 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  rw [h4]
  calc _ ≤ ∑ x ∈ R, Real.exp (-(μ * ((Γ.dist y x - r₀ : ℕ) : ℝ))) := sum_le_sum h3
    _ = ∑ j ∈ R.image fun x ↦ Γ.dist y x - r₀,
          (#{x ∈ R | Γ.dist y x - r₀ = j} : ℝ) * Real.exp (-(μ * (j : ℝ))) := by
        rw [← sum_fiberwise_of_maps_to
          (g := fun x ↦ Γ.dist y x - r₀) (t := R.image fun x ↦ Γ.dist y x - r₀)
          (fun x hx ↦ mem_image_of_mem _ hx)]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
    _ ≤ ∑ j ∈ R.image fun x ↦ Γ.dist y x - r₀,
          c * (2 + ρ) ^ d * (Real.exp (-(μ * (j : ℝ))) * (1 + j) ^ d) := by
        refine sum_le_sum fun j _ ↦ ?_
        calc _ ≤ c * (2 + ρ) ^ d * (1 + j) ^ d * Real.exp (-(μ * (j : ℝ))) := by
              gcongr
              exact h5 j
          _ = _ := by ring
    _ ≤ c * (2 + ρ) ^ d * (d.factorial / (1 - Real.exp (-μ)) ^ (d + 1)) := by
        rw [← mul_sum]
        have h9 : 0 ≤ c * (2 + ρ) ^ d := by positivity
        exact mul_le_mul_of_nonneg_left (sum_exp_mul_pow_le hμ d _) h9
    _ = _ := by
        rw [coneVolume]
        ring

theorem lrVelocity_nonneg {M κ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ) (h : μ < κ) :
    0 ≤ lrVelocity M κ μ := div_nonneg (lrRate_nonneg hM h) hμ.le

/-- **The volume of the light cone at time `t`**: `L(t) ≤ |S₀| c C_{d, μ} (2 + v |t|)^d` with the
Lieb–Robinson velocity `v`. -/
theorem coneSum_lrRate_le {M κ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ) (h : μ < κ) {S₀ : Finset V} {c : ℝ}
    {d : ℕ} (hball : HasBallGrowth Γ S₀ c d) (Λ : Finset V) (t : ℝ) :
    coneSum Λ (distWeight Γ μ S₀) (lrRate M κ μ * |t|) ≤
      #S₀ * coneVolume c μ d (lrVelocity M κ μ * |t|) := by
  have h1 : lrRate M κ μ * |t| = μ * (lrVelocity M κ μ * |t|) := by
    rw [lrVelocity]
    field_simp
  rw [h1]
  exact coneSum_distWeight_le hμ hball (mul_nonneg (lrVelocity_nonneg hM hμ h) (abs_nonneg t))
    Λ

end Graph

end ManyBody
