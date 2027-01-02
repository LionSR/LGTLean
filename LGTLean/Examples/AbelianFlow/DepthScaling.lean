/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Preparation

/-!
# Exponentially small overlap with short-range correlated states

Let `W` be a subspace of the space of states on the links of the `L × L` torus, with a finite set
`G` of values on each link, and suppose `HasPreparationBound W A c α`: a unit vector `x` with
correlations at most `η` beyond distance `d` satisfies
`|⟨x, y⟩| ^ 2 ≤ |G| ^ 2 ((9 / 10) ^ k + 5 η + A L ^ 2 exp (-c r ^ α))` for unit vectors `y ∈ W`,
whenever `k (d + 2 r + 1) ≤ L`. This holds for low-energy bands of the abelian gauge model
(`LGT.AbelianFields.HasRayGap.preparation`).

Choosing `r` of the order `L ^ (1 / (1 + α))` gives, for `A, c, α > 0`,

    |⟨x, y⟩| ^ 2 ≤ |G| ^ 2 (A' exp (-c' min (L / (d + 1)) (L ^ (α / (1 + α)))) + 5 η).

Hence for every `ε > 0` there is a `θ > 0` such that, for large `L`, a state prepared from a product
state by a unitary circuit of depth `t` with gates of positive cost and diameter at most `s` has
squared overlap less than `ε` with every unit vector of `W`, unless `t s > θ L`.

## Main definitions

* `LGT.AbelianFields.preparationExponent`: the exponent `α / (1 + α)`.
* `LGT.AbelianFields.preparationScale`: the minimum in the exponent.
* `LGT.AbelianFields.preparationRate`, `LGT.AbelianFields.preparationPrefactor`: the constants `c'`
  and `A'`.
* `LGT.AbelianFields.preparationLoss`: the bound for `η = 0`.

## Main results

* `LGT.AbelianFields.HasPreparationBound.optimized`: the bound above.
* `LGT.AbelianFields.exists_depth_threshold`: the lower bound on the depth.
-/

open Filter Finset ManyBody ManyBody.SpectralFlow
open scoped InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {L d k r : ℕ} {A c α : ℝ}

/-- The exponent `α / (1 + α)`. -/
def preparationExponent (α : ℝ) := α / (1 + α)

theorem preparationExponent_pos (hα : 0 < α) : 0 < preparationExponent α := by
  unfold preparationExponent
  positivity

/-- The number `min (L / (d + 1)) (L ^ (α / (1 + α)))`. -/
def preparationScale (α : ℝ) (L d : ℕ) : ℝ :=
  min ((L : ℝ) / (d + 1 : ℝ)) ((L : ℝ) ^ preparationExponent α)

/-- The rate `min (-log (9 / 10)) (c / 2) / 8` in the optimized bound. -/
def preparationRate (c : ℝ) := min (-Real.log (9 / 10)) (c / 2) / 8

theorem preparationRate_pos (hc : 0 < c) : 0 < preparationRate c :=
  div_pos (lt_min (neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))) (half_pos hc))
    (by norm_num)

/-- The prefactor in the optimized bound, independent of `L` and `d`. -/
def preparationPrefactor (A c α : ℝ) : ℝ :=
  (1 + A * Real.stretchedPolynomialBound (c / 2) (preparationExponent α) 2) *
    Real.exp (8 * preparationRate c)

theorem preparationPrefactor_pos (hA : 0 < A) (c α : ℝ) : 0 < preparationPrefactor A c α := by
  unfold preparationPrefactor
  have := Real.stretchedPolynomialBound_nonneg (c / 2) (preparationExponent α) 2
  positivity

private theorem balance_strips [NeZero L] (hα : 0 < α) (d : ℕ) :
    ∃ r k : ℕ, k * (d + 2 * r + 1) ≤ L ∧
      preparationScale α L d ≤ 8 * ((k : ℝ) + 1) ∧
      (k : ℝ) ≤ (L : ℝ) ^ preparationExponent α ∧
      (L : ℝ) ^ preparationExponent α ≤ (r : ℝ) ^ α := by
  let β := preparationExponent α
  let γ := 1 / (1 + α)
  let z := preparationScale α L d
  let k := ⌊z / 8⌋₊
  let r := ⌈(L : ℝ) ^ γ⌉₊
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hL' : 0 < (L : ℝ) := by positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hz : 0 ≤ z := by unfold z preparationScale; positivity
  have h1 : 8 * (k : ℝ) ≤ z := by linarith [Nat.floor_le (show 0 ≤ z / 8 by positivity)]
  have h2 : z ≤ (L : ℝ) ^ β := min_le_right _ _
  have h3 : (r : ℝ) ≤ 2 * (L : ℝ) ^ γ := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (L : ℝ) ^ γ)
    linarith [Real.one_le_rpow hL hγ.le]
  refine ⟨r, k, ?_, ?_, ?_, ?_⟩
  · have h4 := (le_div_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mp
      (show 8 * (k : ℝ) ≤ (L : ℝ) / (d + 1 : ℝ) from h1.trans (min_le_left _ _))
    have h5 : 8 * (k : ℝ) * r ≤ (L : ℝ) ^ β * (2 * (L : ℝ) ^ γ) :=
      mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
    have h6 : (L : ℝ) ^ β * (L : ℝ) ^ γ = L := by
      rw [← Real.rpow_add hL', show β + γ = 1 by
        unfold β preparationExponent γ; rw [← add_div, add_comm, div_self (by positivity)],
        Real.rpow_one]
    have : (k : ℝ) * (d + 2 * (r : ℝ) + 1) ≤ L := by linarith
    exact_mod_cast this
  · have h := Nat.lt_floor_add_one (z / 8)
    change z ≤ 8 * ((k : ℝ) + 1)
    linarith
  · change (k : ℝ) ≤ (L : ℝ) ^ β
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have he : preparationExponent α = γ * α := by unfold preparationExponent γ; ring
    rw [he, Real.rpow_mul hL'.le]
    exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hα.le

private theorem strip_errors_le (hA : 0 < A) (hc : 0 < c) (hα : 0 < α)
    (h1 : preparationScale α L d ≤ 8 * ((k : ℝ) + 1))
    (h2 : (k : ℝ) ≤ (L : ℝ) ^ preparationExponent α)
    (h3 : (L : ℝ) ^ preparationExponent α ≤ (r : ℝ) ^ α) :
    (9 / 10 : ℝ) ^ k + A * L ^ 2 * Real.exp (-(c * (r : ℝ) ^ α)) ≤
      preparationPrefactor A c α * Real.exp (-(preparationRate c * preparationScale α L d)) := by
  let a := preparationRate c
  let u := c / 2 * (L : ℝ) ^ preparationExponent α
  let v := a * preparationScale α L d
  have ha : 0 < a := preparationRate_pos hc
  have h4 : v ≤ 8 * a * k + 8 * a := by
    unfold v
    linarith [mul_le_mul_of_nonneg_left h1 ha.le]
  have h5 : 8 * a ≤ -Real.log (9 / 10) ∧ 8 * a ≤ c / 2 := by
    unfold a preparationRate
    constructor <;> linarith [min_le_left (-Real.log (9 / 10)) (c / 2),
      min_le_right (-Real.log (9 / 10)) (c / 2)]
  have h6 : (9 / 10 : ℝ) ^ k ≤ Real.exp (8 * a - v) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 9 / 10), ← Real.exp_natCast_mul, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h5.1 (Nat.cast_nonneg (α := ℝ) k)]
  have h7 : -(c * (r : ℝ) ^ α) ≤ -u + (8 * a - v) := by
    have h := mul_le_mul h5.2 h2 (Nat.cast_nonneg _) (half_pos hc).le
    unfold u
    linarith [mul_le_mul_of_nonneg_left h3 hc.le]
  have h8 : (L : ℝ) ^ 2 * Real.exp (-u) ≤
      Real.stretchedPolynomialBound (c / 2) (preparationExponent α) 2 := by
    refine le_trans ?_ (Real.one_add_pow_mul_exp_neg_rpow_le (half_pos hc)
      (preparationExponent_pos hα) 2 (Nat.cast_nonneg L))
    exact mul_le_mul_of_nonneg_right (by gcongr; linarith) (Real.exp_pos _).le
  refine (add_le_add h6 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h7)
    (by positivity : 0 ≤ A * L ^ 2))).trans ?_
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hA.le)
    (Real.exp_pos (8 * a - v)).le
  rw [show Real.exp (8 * a - v) = Real.exp (8 * a) * Real.exp (-v) by
    rw [sub_eq_add_neg, Real.exp_add]] at h ⊢
  unfold preparationPrefactor
  unfold v a at *
  linarith

variable {G : Type*} [Fintype G] [DecidableEq G] [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {x y : EuclideanSpace ℂ (TorusLink L L → G)}

/-- **The optimized overlap bound.** Let `HasPreparationBound W A c α` with `A, c, α > 0`. If the
unit vector `x` has correlations at most `η ≥ 0` beyond distance `d`, then for every unit vector
`y ∈ W` the number `|⟨x, y⟩| ^ 2` is at most
`|G| ^ 2 (A' exp (-c' · preparationScale α L d) + 5 η)`, with `A' = preparationPrefactor A c α` and
`c' = preparationRate c`. -/
theorem HasPreparationBound.optimized (h : HasPreparationBound W A c α)
    (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    {η : ℝ} (hη : 0 ≤ η) (hcl : ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d η) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 *
      (preparationPrefactor A c α * Real.exp (-(preparationRate c * preparationScale α L d)) +
        5 * η) := by
  obtain ⟨r, k, hk, h1, h2, h3⟩ := balance_strips (L := L) hα d
  refine (h x hx d η hη hcl r k hk y hy hy').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [strip_errors_le hA hc hα h1 h2 h3]

/-- The bound `q ^ 2 A' exp (-c' · preparationScale α L d)` of the squared overlap for states
without correlations beyond distance `d`, where `q = |G|`. -/
def preparationLoss (q : ℕ) (A c α : ℝ) (L d : ℕ) : ℝ :=
  (q : ℝ) ^ 2 * (preparationPrefactor A c α *
    Real.exp (-(preparationRate c * preparationScale α L d)))

/-- If the unit vector `x` has no correlations beyond distance `d`, then
`|⟨x, y⟩| ^ 2 ≤ preparationLoss |G| A c α L d` for every unit vector `y ∈ W`. -/
theorem HasPreparationBound.shortRange (h : HasPreparationBound W A c α)
    (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hcl : ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d 0) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ preparationLoss (Fintype.card G) A c α L d := by
  simpa only [preparationLoss, mul_zero, add_zero] using
    h.optimized hA hc hα hx hy hy' le_rfl hcl

/-- For every `ε > 0` there is a `θ > 0` such that, for all sufficiently large `L` and all
`d ≤ θ L`, the bound `preparationLoss q A c α L d` is less than `ε`. -/
theorem exists_preparation_threshold (q : ℕ) (hA : 0 < A) (hc : 0 < c) (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ L : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ θ * L →
      preparationLoss q A c α L d < ε := by
  let a := preparationRate c
  let b := (q : ℝ) ^ 2 * preparationPrefactor A c α
  have ha : 0 < a := preparationRate_pos hc
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (preparationPrefactor_pos hA c α).le
  have hlim : Tendsto (fun x : ℝ ↦ b * Real.exp (-(a * x))) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul b
  obtain ⟨B, hB, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_lt_const hε)).exists
  let θ := 1 / (2 * B)
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ, hθ, ?_⟩
  have hg := (tendsto_rpow_atTop (preparationExponent_pos hα)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hθ
  filter_upwards [hg.eventually (eventually_ge_atTop B),
    hl.eventually (eventually_ge_atTop 1)] with L hL hL' d hd
  have h1 : B ≤ preparationScale α L d := by
    refine le_min ((le_div_iff₀ (by positivity)).2 ?_) hL
    have h2 : B * (2 * (θ * L)) = (L : ℝ) := by unfold θ; field_simp
    exact (mul_le_mul_of_nonneg_left (by linarith : (d : ℝ) + 1 ≤ 2 * (θ * L)) hB.le).trans_eq h2
  rw [preparationLoss, ← mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h1 ha.le))) hb) he

/-- **A lower bound on the depth, linear in `L`.** Let `A, c, α, ε > 0`. There is a `θ > 0` such
that for all sufficiently large `L` and every subspace `W` with `HasPreparationBound W A c α` the
following holds. If the unit vector `x` is prepared from a product vector by a unitary circuit of
depth at most `t`, whose gates have positive cost and diameter at most `s`, and `|⟨x, y⟩| ^ 2 ≥ ε`
for some unit vector `y ∈ W`, then `t s > θ L`. -/
theorem exists_depth_threshold (G : Type) [Fintype G] [DecidableEq G]
    (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))), HasPreparationBound W A c α →
      ∀ (Γ : QuantumCircuit.Geometry (TorusLink L L)) [Finite Γ.Cell], (∀ b, 0 < Γ.cost b) →
      ∀ (s t : ℕ), CellDiameterLE (linkGeometry L) Γ s →
      ∀ x y : EuclideanSpace ℂ (TorusLink L L → G),
        QuantumCircuit.IsPreparedInDepth (X := fun _ ↦ G) Γ t x.ofLp → ‖x‖ = 1 →
        y ∈ W → ‖y‖ = 1 → ε ≤ ‖⟪x, y⟫_ℂ‖ ^ 2 → θ * L < (t : ℝ) * s := by
  obtain ⟨θ, hθ, h⟩ := exists_preparation_threshold (Fintype.card G) hA hc hα hε
  refine ⟨θ / 2, half_pos hθ, ?_⟩
  filter_upwards [h] with L hL _ W hw Γ _ hpos s t hd x y hp hx hy hy' he
  have h1 := hw.shortRange hA hc hα hx hy hy' (clustersAt_of_prepared hd hpos hp hx)
  by_contra! hle
  exact (hL (2 * (t * s)) (by push_cast; linarith)).not_ge (he.trans h1)

end LGT.AbelianFields

end
