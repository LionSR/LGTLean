/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseLimit

/-!
# The derivative of a twisted Potts trace in the magnetic coupling

Let `K` be a finite commutative group and `q = |K|`. The quantum Potts model on the torus `(ℤ/M)²`
with the spatial coupling `a` and the single-site coupling `b`, at inverse temperature `M` and with
`m` time steps in a unit of time, is a sum over sets `O` of open bonds of the torus
`(ℤ/M)² × ℤ/(M m)`. A spatial bond has the odds `a / m`, a bond in time the odds `q m / b`
(`LGT.SpaceTime.odds`), and the trace is the limit `m → ∞` of the cluster sum times the scalar
`LGT.SpaceTime.meshFactor M m q b = ((b / (m q)) ^ M²) ^ (M m)`.

Replace `b` by `b e^t`. The scalar gains `e^t` for every bond in time, and the weight of `O` loses
`e^t` for every open one. So the product gains `e^{t n(O)}`, `n(O)` the number of closed bonds in
time. Every partial sum, over the `O` with a property `P`, is thus a positive combination of
exponentials in `t`, its derivative at `t = 0` is the sum of `n(O)` with the same weights
(`LGT.SpaceTime.timeMoment`), and the supporting lines at `t = 0` carry the derivative to the limit
`m → ∞`.

## Main results

* `LGT.SpaceTime.mean_closedTimeColumn_sq_le`: the number of closed bonds among at most `m` bonds in
  time has second moment at most `b (1 + b)`, uniformly in `m`.
* `LGT.SpaceTime.meshWeight_exp_time`: the factor `e^{t n(O)}`.
* `LGT.SpaceTime.tendsto_timeMoment`: for the sets `O` that admit a given twist, and for those that
  do not, `timeMoment` tends to the derivative of the corresponding continuous-time trace
  (`LGT.SpaceTime.phaseTrace`) with respect to `log b`.
-/

open Filter Topology Finset LGT.Clusters LGT.HomogeneousClusters LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open RandomCluster PottsTrace

variable {K : Type*} [CommGroup K] [Fintype K] {M m : ℕ} [NeZero M] [NeZero m]
    {a b q : ℝ}

local notation "E" => Bond 2 M (M * m)

/-- The bonds in the direction of time on the torus `(ℤ/M)² × ℤ/(M m)`. -/
def temporalBonds (M m : ℕ) [NeZero M] [NeZero m] : Finset (Bond 2 M (M * m)) :=
  univ.filter fun e ↦ e.2 = none

/-- One bond in time starts at every vertex, so there are `M² · (M m)` of them. -/
theorem card_temporalBonds :
    #(temporalBonds M m) = Fintype.card (Fin 2 → ZMod M) * (M * m) := by
  have he : temporalBonds M m =
      (univ : Finset (Vertex 2 M (M * m))).image (fun x ↦ (x, none)) := by
    ext ⟨x, i⟩
    simp [temporalBonds]
    tauto
  rw [he, card_image_of_injective _ (fun x y h ↦ congrArg Prod.fst h), card_univ]
  simp [Vertex, ZMod.card]

/-- Let every bond either identify its two ends or impose no constraint, and let `D` be any subgroup
of boundary conditions. If `F` consists of at most `m` bonds in time, the number of closed bonds in
`F` has second moment at most `b (1 + b)`, for the odds `q m / b` in time. -/
theorem mean_closedTimeColumn_sq_le {G : Type*} [CommGroup G] [Finite G]
    (ha : 0 < a) (hb : 0 < b)
    (D : Subgroup (Vertex 2 M (M * m) → G)) {W : E → Subgroup (Vertex 2 M (M * m) → G)}
    (hW : ∀ e, W e = constOn G (ends e) ∨ W e = ⊤)
    {F : Finset E} (hF : F ⊆ temporalBonds M m) (hm : #F ≤ m) :
    mean (weight W (odds (Nat.card G) a b m) D) (fun O ↦ openCount F Oᶜ ^ 2) ≤ b * (1 + b) := by
  have hq : 0 < Nat.card G := Nat.card_pos
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hidx (e : E) : (W e).index ≤ Nat.card G := by
    rcases hW e with h | h
    · rw [h]
      exact index_constOn_le (u := e.1) (v := e.1 + step e.2) fun _ hx ↦ mem_ends.mp hx
    · rwa [h, Subgroup.index_top]
  refine (mean_closedCount_sq_le (odds_pos (by positivity) ha hb (by positivity)) hidx F).trans ?_
  have hsum : ∑ e ∈ F, (Nat.card G : ℝ) / odds (Nat.card G) a b m e = #F * (b / m) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he ↦ ?_
    rw [odds, ite_eq_left (mem_filter.mp (hF he)).2]
    field_simp
  rw [hsum]
  have h : (#F : ℝ) * (b / m) ≤ b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  exact mul_le_mul h (add_le_add_right h _) (by positivity) hb.le

/-- Replacing `b` by `b e^t` multiplies the scalar `meshFactor M m q b` by `e^t` for every bond in
time. -/
theorem meshFactor_exp (M m : ℕ) [NeZero M] [NeZero m] (q b t : ℝ) :
    meshFactor M m q (b * Real.exp t) =
      Real.exp (t * #(temporalBonds M m)) * meshFactor M m q b := by
  rw [card_temporalBonds, mul_comm t, Real.exp_natCast_mul, pow_mul]
  simp only [meshFactor, mul_div_assoc, mul_pow]
  ring

/-- Replacing `b` by `b e^t` multiplies the weight of `O`, including the scalar `meshFactor`, by
`e^{t n(O)}`, where `n(O)` is the number of closed bonds in time. -/
theorem meshWeight_exp_time (K : Type*) [CommGroup K] [Finite K] (q a b t : ℝ) (O : Finset E) :
    meshFactor M m q (b * Real.exp t) * clusterWeight K ends (odds q a (b * Real.exp t) m) ∅ O =
    Real.exp (t * openCount (temporalBonds M m) Oᶜ) *
      (meshFactor M m q b * clusterWeight K ends (odds q a b m) ∅ O) := by
  let J := temporalBonds M m
  have he : clusterWeight K ends (odds q a (b * Real.exp t) m) ∅ O =
      Real.exp (-t * openCount J O) * clusterWeight K ends (odds q a b m) ∅ O := by
    have hc : openCount J O = ∑ e ∈ O, if e.2 = none then (1 : ℝ) else 0 := by
      rw [openCount, sum_boole, show O ∩ J = O.filter (fun e ↦ e.2 = none) by
        ext e; simp [J, temporalBonds]]
    rw [hc, mul_sum, Real.exp_sum, clusterWeight, clusterWeight, weight, weight,
      ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ ↦ ?_
    unfold odds
    split_ifs <;> simp only [mul_zero, mul_one, Real.exp_zero, Real.exp_neg, one_mul]
    ring
  have hc : (J.card : ℝ) = openCount J O + openCount J Oᶜ := by
    rw [openCount_eq_sum, openCount_eq_sum, ← sum_add_distrib]
    simp only [mem_compl]
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun e _ ↦ by by_cases h : e ∈ O <;> simp [h],
      sum_const, nsmul_eq_mul, mul_one]
  rw [meshFactor_exp, he, mul_mul_mul_comm, ← Real.exp_add, hc,
    show t * (openCount J O + openCount J Oᶜ) + -t * openCount J O =
      t * openCount J Oᶜ by ring]

open scoped Classical in
/-- The sum over the sets `O` with the property `P` of the number of closed bonds in time times the
weight of `O`, including the scalar `meshFactor`. It is the derivative at `t = 0` of the
corresponding sum of weights with `b e^t` in place of `b`. -/
def timeMoment (K : Type*) [CommGroup K] [Finite K] (q a b : ℝ) (P : Finset E → Prop) : ℝ :=
  ∑ O : Finset E, if P O then openCount (temporalBonds M m) Oᶜ *
    (meshFactor M m q b * clusterWeight K ends (odds q a b m) ∅ O) else 0

/-- For `a, b, q > 0`, the sum of the weights over the `O` with the property `P`, as a function of
`t` at the coupling `b e^t`, lies above its tangent at `t = 0`, whose slope is `timeMoment`. -/
theorem timeMoment_support (K : Type*) [CommGroup K] [Fintype K] (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (P : Finset E → Prop) (t : ℝ) :
    meshFactor M m q b * phaseSum K q a b P 0 + timeMoment K q a b P * t ≤
      meshFactor M m q (b * Real.exp t) * phaseSum K q a (b * Real.exp t) P 0 := by
  classical
  simp only [phaseSum, timeMoment, Real.exp_zero, mul_one, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun O _ ↦ ?_
  by_cases h : P O
  · simp only [h, ite_true, meshWeight_exp_time]
    have hpos : 0 < clusterWeight K ends (odds q a b m) ∅ O :=
      clusterWeight_pos (odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))) _ _
    linarith only [mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (t * openCount (temporalBonds M m) Oᶜ))
      (mul_pos (meshFactor_pos M m hq hb) hpos).le]
  simp [h]

/-- Let `a, b > 0`. For the sets of open bonds that admit the twist `(γ, k)` (`u = true`) or do not
admit it (`u = false`), `timeMoment` with `m + 1` time steps in a unit of time tends, for `m → ∞`,
to the derivative at `t = 0` of the trace `phaseTrace M γ k u` at the couplings `(a, b e^t)`. -/
theorem tendsto_timeMoment [DecidableEq K] (M : ℕ) [NeZero M] (γ : Fin 2 → K)
    (k : K) (u : Bool) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun m : ℕ ↦ timeMoment K (Fintype.card K) a b
      (phaseEvent (M := M) (r := m + 1) γ k u)) atTop
      (𝓝 (deriv (fun t ↦ phaseTrace M γ k u a (b * Real.exp t) 0) 0)) := by
  refine tendsto_of_supporting_lines (f := fun m t ↦
    meshFactor M (m + 1) (Fintype.card K) (b * Real.exp t) *
      phaseSum K (Fintype.card K) a (b * Real.exp t) (phaseEvent (M := M)
        (r := m + 1) γ k u) 0) (fun t ↦ tendsto_meshPhase M γ k u a (by positivity) 0) ?_ ?_
  · intro m t
    rw [Real.exp_zero, mul_one]
    exact timeMoment_support K (by positivity) ha hb _ t
  have hd (γ : Fin 2 → K) (k : K) :
      DifferentiableAt ℝ (fun t ↦ twistedTrace M γ k a (b * Real.exp t)) 0 := by
    have H : AnalyticAt ℝ (twistedTrace M γ k a) (b * Real.exp 0) :=
      analytic_trace_exp_affine _ _ _ _ _
    change DifferentiableAt ℝ (twistedTrace M γ k a ∘ (fun t ↦ b * Real.exp t)) 0
    exact H.differentiableAt.comp 0 (Real.differentiableAt_exp.const_mul b)
  cases u <;>
    simp only [phaseTrace, Bool.false_eq_true, ite_false, ite_true, Real.exp_zero, mul_one]
  · exact (hd 1 1).sub (hd γ k)
  · exact hd γ k

end LGT.SpaceTime

end
