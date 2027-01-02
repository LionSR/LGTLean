/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseTransport
import LGTLean.Net.TwistRatio

/-!
# Derivatives of twisted Potts traces as limits of cluster sums

The setting is the quantum Potts model with spins in a finite commutative group `K` on `(ℤ/M)²`,
with the spatial coupling `a` and the single-site coupling `b`, at inverse temperature `M`. Let
`(γ, k)` be a twist in space and time. `LGT.SpaceTime.phaseTrace M γ k u a b t` is the trace with
this twist for `u = true`, and the trace without twist minus it for `u = false`, at the couplings
`(a e^t, b)`.

With `m` time steps in a unit of time, this trace is approximated by the scalar
`LGT.SpaceTime.meshFactor M m |K| b` times the sum of the cluster weights over the sets of open
bonds that admit the twist, or do not admit it (`LGT.SpaceTime.phaseSum` with the event
`LGT.SpaceTime.phaseEvent`). The weights are positive multiples of exponentials in `t`. So these
sums are convex in `t`, lie above their tangents at `t = 0`, and the slopes of the tangents converge
to the derivative of the limit. No exchange of a limit with a derivative is assumed.

## Main results

* `LGT.SpaceTime.tendsto_of_supporting_lines`: convergence of the slopes of supporting lines.
* `LGT.SpaceTime.tendsto_meshPhase`: convergence of the cluster sums to `phaseTrace`.
* `LGT.SpaceTime.tendsto_deriv_meshPhase`: convergence of their derivatives at `t = 0`.
-/

open Filter Topology Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

open RandomCluster PottsTrace

/-- Let `f m t → F t` for all real `t`, and let `f m 0 + d m · t ≤ f m t`. If `F` is differentiable
at `0`, then the slopes `d m` tend to `F' 0`. -/
theorem tendsto_of_supporting_lines {f : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {F : ℝ → ℝ}
    (h : ∀ t, Tendsto (fun m ↦ f m t) atTop (𝓝 (F t)))
    (hs : ∀ m t, f m 0 + d m * t ≤ f m t) (hF : DifferentiableAt ℝ F 0) :
    Tendsto d atTop (𝓝 (deriv F 0)) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hF.hasDerivAt
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨t, ht, ht'⟩ := ((hl.eventually (lt_mem_nhds hx)).and
      (eventually_mem_nhdsWithin (s := Set.Iio 0))).exists
    change t < 0 at ht'
    rw [slope_def_field, sub_zero, lt_div_iff_of_neg ht'] at ht
    filter_upwards [((h t).sub (h 0)).eventually (gt_mem_nhds ht)] with m hm
    by_contra! hmx
    linarith only [hm, hs m t, mul_le_mul_of_nonpos_right hmx ht'.le]
  · obtain ⟨t, ht, ht'⟩ := ((hr.eventually (gt_mem_nhds hy)).and
      (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    change 0 < t at ht'
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht'] at ht
    filter_upwards [((h t).sub (h 0)).eventually (gt_mem_nhds ht)] with m hm
    exact (mul_lt_mul_iff_left₀ ht').mp (by linarith only [hm, hs m t])

variable {M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]
  {q a b : ℝ}

local notation "E" => Bond 2 M (M * r)
local notation "Y" => Vertex 2 M M

/-- For positive couplings the restricted cluster sum lies above its tangent at `t = 0`. -/
theorem phaseSum_tangent (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (P : Finset E → Prop)
    (t : ℝ) :
    phaseSum K q a b P 0 + deriv (phaseSum K q a b P) 0 * t ≤ phaseSum K q a b P t := by
  classical
  let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
  have hμ : ∀ O, 0 < μ O :=
    clusterWeight_pos (odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))) _
  have hZ := sum_pos (s := univ) (fun O _ ↦ hμ O) univ_nonempty
  have hd := (hasDerivAt_phaseSum K hq ha hb P).deriv
  unfold μ at hZ
  simp only [restrictedMean, mean, ← sum_div] at hd
  rw [div_mul_cancel₀ _ hZ.ne'] at hd
  rw [sum_comm (s := (univ : Finset Y))] at hd
  rw [hd, phaseSum, phaseSum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun O _ ↦ ?_
  by_cases hp : P O
  · simp only [hp, ite_true, Real.exp_zero, mul_one, ← sum_mul]
    rw [clusterWeight_exp_spatial]
    let S := ∑ x : Y, openCount (spatialColumn r x) O
    change μ O + S * μ O * t ≤ Real.exp (t * S) * μ O
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t * S)) (hμ O).le]
  simp [hp]

/-- The sets `O` of open bonds that admit the twist `(γ, k)`, for `u = true`, or do not admit it,
for `u = false`. The twist is admitted if there is a spin configuration that is constant along the
open bonds, up to the factors `γ` and `k` at the seams. -/
def phaseEvent (γ : Fin 2 → K) (k : K) (u : Bool) (O : Finset E) : Prop :=
  if u then (slitSpins γ (fun _ ↦ k) O).Nonempty else ¬ (slitSpins γ (fun _ ↦ k) O).Nonempty

/-- The scalar `((b / (r q)) ^ M²) ^ (M r)` between the sum of the cluster weights and the trace of
the product formula with `r` time steps in a unit of time: a factor `b / (r q)` for every bond in
time. -/
def meshFactor (M r : ℕ) [NeZero M] (q b : ℝ) : ℝ :=
  ((b / r / q) ^ Fintype.card (Fin 2 → ZMod M)) ^ (M * r)

theorem meshFactor_pos (M r : ℕ) [NeZero M] [NeZero r] (hq : 0 < q) (hb : 0 < b) :
    0 < meshFactor M r q b := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  unfold meshFactor
  positivity

variable [DecidableEq K]

/-- The continuous-time trace at the couplings `(a e^t, b)` with the twist `(γ, k)`, for `u = true`,
or the trace without twist minus this, for `u = false`. -/
def phaseTrace (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (u : Bool) (a b t : ℝ) : ℝ :=
  let D := twistedTrace M γ k (a * Real.exp t) b
  if u then D else twistedTrace M (1 : Fin 2 → K) 1 (a * Real.exp t) b - D

/-- The trace `phaseTrace` is differentiable in `t` at `0`. -/
theorem differentiableAt_phaseTrace (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (u : Bool)
    (a b : ℝ) : DifferentiableAt ℝ (phaseTrace M γ k u a b) 0 := by
  have hd (γ : Fin 2 → K) (k : K) :
      DifferentiableAt ℝ (fun t ↦ twistedTrace M γ k (a * Real.exp t) b) 0 := by
    have h : AnalyticAt ℝ (fun z ↦ twistedTrace M γ k z b) (a * Real.exp 0) := by
      unfold twistedTrace pottsMatrix
      simp_rw [add_comm (_ • bondMatrix (M := M) γ)]
      exact analytic_trace_exp_affine _ _ _ _ _
    change DifferentiableAt ℝ ((fun z ↦ twistedTrace M γ k z b) ∘ (fun t ↦ a * Real.exp t)) 0
    exact h.differentiableAt.comp 0 (Real.differentiableAt_exp.const_mul a)
  cases u
  · exact (hd 1 1).sub (hd γ k)
  · exact hd γ k

/-- The sum of all cluster weights, times `meshFactor`, tends to the trace without twist as the
number of time steps in a unit of time tends to infinity. -/
theorem tendsto_meshTotal (M : ℕ) [NeZero M] (K : Type*) [CommGroup K] [Fintype K]
    [DecidableEq K] (a : ℝ) (hb : 0 < b) :
    Tendsto (fun m : ℕ ↦ meshFactor M (m + 1) (Fintype.card K) b *
      ∑ O : Finset (Bond 2 M (M * (m + 1))),
        clusterWeight K ends (odds (Fintype.card K) a b (m + 1 : ℕ)) ∅ O)
      atTop (𝓝 (twistedTrace M (1 : Fin 2 → K) 1 a b)) := by
  have hu : shiftOperator (fun _ ↦ 1) (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 := by
    ext x y
    simp [shiftOperator, Matrix.one_apply, show (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 from rfl]
  rw [twistedTrace, hu, one_mul]
  refine (tendsto_trace_one (M := M) (1 : Fin 2 → K) a b M).congr fun m ↦ ?_
  rw [pathSum_twist 1 hb (by positivity)]
  simp only [meshFactor, Nat.cast_add, Nat.cast_one, isCompatible_one, ite_true, one_mul]

/-- For `b > 0`, the sum of the cluster weights over `phaseEvent γ k u`, times `meshFactor`, tends
to `phaseTrace M γ k u a b t` as the number of time steps in a unit of time tends to infinity. -/
theorem tendsto_meshPhase (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (u : Bool)
    (a : ℝ) (hb : 0 < b) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ meshFactor M (m + 1) (Fintype.card K) b *
      phaseSum K (Fintype.card K) a b (phaseEvent (M := M) (r := m + 1) γ k u) t)
      atTop (𝓝 (phaseTrace M γ k u a b t)) := by
  classical
  have hD : Tendsto (fun m : ℕ ↦ meshFactor M (m + 1) (Fintype.card K) b *
      phaseSum K (Fintype.card K) a b (phaseEvent (M := M) (r := m + 1) γ k true) t)
      atTop (𝓝 (twistedTrace M γ k (a * Real.exp t) b)) := by
    refine (tendsto_slitSum (M := M) γ (a * Real.exp t) b (fun _ ↦ k) M).congr fun m ↦ ?_
    rw [slitSum_eq γ _ _ hb (by positivity)]
    simp only [meshFactor, Nat.cast_add, Nat.cast_one, phaseSum, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases h : (slitSpins γ (fun _ ↦ k) O).Nonempty
    · simp only [card_slitSpins_eq h, phaseEvent, ite_true, h]
      rfl
    · simp [phaseEvent, not_nonempty_iff_eq_empty.mp h]
  cases u
  · refine ((tendsto_meshTotal M K (a * Real.exp t) hb).sub hD).congr fun m ↦ ?_
    rw [← mul_sub]
    congr 1
    rw [phaseSum, phaseSum, ← sum_sub_distrib]
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases h : (slitSpins γ (fun _ ↦ k) O).Nonempty <;> simp [phaseEvent, h]
  · exact hD

/-- **Convergence of the derivatives.** For `a, b > 0`, the derivative at `t = 0` of the sum of the
cluster weights over `phaseEvent γ k u`, times `meshFactor`, tends to the derivative at `t = 0` of
`phaseTrace M γ k u a b`. -/
theorem tendsto_deriv_meshPhase (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (u : Bool)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun m : ℕ ↦ meshFactor M (m + 1) (Fintype.card K) b *
      deriv (phaseSum K (Fintype.card K) a b (phaseEvent (M := M) (r := m + 1) γ k u)) 0)
      atTop (𝓝 (deriv (phaseTrace M γ k u a b) 0)) := by
  refine tendsto_of_supporting_lines (tendsto_meshPhase M γ k u a hb) (fun m t ↦ ?_)
    (differentiableAt_phaseTrace _ _ _ _ _ _)
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (phaseSum_tangent (by positivity) ha hb _ _)
    (meshFactor_pos _ _ (by positivity) hb).le

end LGT.SpaceTime

end
