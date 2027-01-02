/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitRate

/-!
# The dimension of a time orbit per unit of time

Let `U_t` be a strongly continuous unitary group on a complex inner product space, `x` a vector and
`ε > 0`. `UnitaryFlow.orbitDimension x T ε` is the smallest dimension of a subspace that contains,
for every `t ∈ [0, T]`, a vector within `ε` of `U_t x`. Since a subspace for `[0, L]` can be
translated by `U_T`, this dimension is subadditive in `T`. Hence the limit

`lim_{T → ∞} orbitDimension x T ε / T = inf_{T > 0} orbitDimension x T ε / T`

exists for every vector; no spectral representation is used. A linear contraction that maps one
orbit to another, time by time, does not increase the dimension or the limit.

## Main definitions

* `ManyBody.UnitaryFlow.orbitRate`: the infimum above.

## Main results

* `ManyBody.UnitaryFlow.orbitDimension_add_le`: subadditivity.
* `ManyBody.UnitaryFlow.tendsto_orbitRate`: convergence to the infimum.
* `ManyBody.UnitaryFlow.orbitRate_le_of_contraction`: monotonicity under contractions.
-/

open Filter Set Topology
open scoped InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : UnitaryFlow K} {x : K} {ε δ T L : ℝ}

/-- For `ε > 0` the dimension is nondecreasing in the length of the time interval. -/
theorem orbitDimension_mono (U : UnitaryFlow K) (x : K) (hε : 0 < ε)
    (h : T ≤ L) : U.orbitDimension x T ε ≤ U.orbitDimension x L ε := by
  obtain ⟨S, hS, hdim, hs⟩ := U.exists_orbitDimension x L hε
  have ha : U.ApproximatesOrbit x T ε S :=
    fun t ht ↦ hs t ⟨ht.1, ht.2.trans h⟩
  exact ha.dimension_le.trans_eq hdim

/-- The dimension is nonincreasing in the error `ε > 0`. -/
theorem orbitDimension_antitone (U : UnitaryFlow K) (x : K) (T : ℝ)
    (hε : 0 < ε) (h : ε ≤ δ) : U.orbitDimension x T δ ≤ U.orbitDimension x T ε := by
  obtain ⟨S, hS, hdim, hs⟩ := U.exists_orbitDimension x T hε
  have ha : U.ApproximatesOrbit x T δ S := by
    intro t ht
    obtain ⟨z, hz, he⟩ := hs t ht
    exact ⟨z, hz, he.trans h⟩
  exact ha.dimension_le.trans_eq hdim

/-- For `ε > 0`, `orbitDimension x (T + L) ε ≤ orbitDimension x T ε + orbitDimension x L ε`. -/
theorem orbitDimension_add_le (U : UnitaryFlow K) (x : K) (T L : ℝ) (hε : 0 < ε) :
    U.orbitDimension x (T + L) ε ≤ U.orbitDimension x T ε + U.orbitDimension x L ε := by
  obtain ⟨S, hS, hs, h⟩ := U.exists_orbitDimension x T hε
  obtain ⟨W, hW, hw, h'⟩ := U.exists_orbitDimension x L hε
  let V := W.map (U T).toLinearMap
  have ha : U.ApproximatesOrbit x (T + L) ε (S ⊔ V) := by
    intro t ht
    by_cases h₁ : t ≤ T
    · obtain ⟨z, hz, he⟩ := h t ⟨ht.1, h₁⟩
      exact ⟨z, Submodule.mem_sup_left hz, he⟩
    obtain ⟨z, hz, he⟩ := h' (t - T) ⟨by linarith, by linarith [ht.2]⟩
    refine ⟨U T z, Submodule.mem_sup_right ⟨z, hz, rfl⟩, ?_⟩
    have hu : U t x = U T (U (t - T) x) := by rw [← U.map_add, add_sub_cancel]
    rwa [hu, ← map_sub, LinearIsometry.norm_map]
  apply ha.dimension_le.trans
  rw [← hs, ← hw]
  exact (S.finrank_add_le_finrank_add_finrank V).trans
    (Nat.add_le_add_left (Submodule.finrank_map_le _ _) _)

/-- If a linear map `A` with `‖A‖ ≤ 1` satisfies `A (U_t x) = V_t y` for all `t`, then the dimension
for the orbit of `y` under `V` is at most that for the orbit of `x` under `U`, for every `T` and
`ε > 0`. -/
theorem orbitDimension_le_of_contraction {V : UnitaryFlow H} {y : H}
    (hε : 0 < ε) (A : K →L[ℂ] H) (hA : ‖A‖ ≤ 1) (h : ∀ t, A (U t x) = V t y) :
    V.orbitDimension y T ε ≤ U.orbitDimension x T ε := by
  obtain ⟨S, hS, hdim, hs⟩ := U.exists_orbitDimension x T hε
  have ha : V.ApproximatesOrbit y T ε (S.map A.toLinearMap) := by
    intro t ht
    obtain ⟨z, hz, he⟩ := hs t ht
    refine ⟨A z, ⟨z, hz, rfl⟩, ?_⟩
    rw [← h, ← map_sub]
    exact (A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans he)
  exact ha.dimension_le.trans ((Submodule.finrank_map_le _ _).trans_eq hdim)

/-- The infimum of `orbitDimension x T ε / T` over `T > 0`. -/
def orbitRate (U : UnitaryFlow K) (x : K) (ε : ℝ) : ℝ :=
  sInf ((fun T : ℝ ↦ (U.orbitDimension x T ε : ℝ) / T) '' Ioi 0)

theorem orbitRate_nonneg (U : UnitaryFlow K) (x : K) (ε : ℝ) : 0 ≤ U.orbitRate x ε := by
  apply Real.sInf_nonneg
  rintro _ ⟨T, hT, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hT)

/-- The rate is at most `orbitDimension x T ε / T` for every `T > 0`. -/
theorem orbitRate_le (U : UnitaryFlow K) (x : K) (ε : ℝ) (hT : 0 < T) :
    U.orbitRate x ε ≤ (U.orbitDimension x T ε : ℝ) / T := by
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hT)
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt ht)

private theorem orbitDimension_repeated (U : UnitaryFlow K) (x : K)
    (hε : 0 < ε) (hT : 0 ≤ T) (hL : 0 < L) :
    (U.orbitDimension x T ε : ℝ) ≤
      T * (U.orbitDimension x L ε / L) + U.orbitDimension x L ε := by
  have hn (n : ℕ) :
      U.orbitDimension x ((n + 1 : ℝ) * L) ε ≤ (n + 1) * U.orbitDimension x L ε := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Nat.add_mul, one_mul]
      exact (U.orbitDimension_add_le _ _ _ hε).trans (Nat.add_le_add_right ih _)
  let n := ⌊T / L⌋₊
  have ht : T ≤ (n + 1 : ℝ) * L := ((div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)).le
  apply (Nat.cast_le.mpr ((U.orbitDimension_mono x hε ht).trans (hn n))).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    ← mul_div_assoc, mul_div_right_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (Nat.floor_le (div_nonneg hT hL.le)) (Nat.cast_nonneg _)) _

/-- For every vector `x` and `ε > 0`, `orbitDimension x T ε / T` converges to `orbitRate x ε` as
`T → ∞`. -/
theorem tendsto_orbitRate (U : UnitaryFlow K) (x : K) (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ (U.orbitDimension x T ε : ℝ) / T) atTop (𝓝 (U.orbitRate x ε)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact hb.trans_le (U.orbitRate_le x ε hT)
  · have hn := (Set.nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image
      (fun L : ℝ ↦ (U.orbitDimension x L ε : ℝ) / L)
    obtain ⟨_, ⟨L, hL, rfl⟩, h⟩ := exists_lt_of_csInf_lt hn hb
    have hlim : Tendsto (fun T : ℝ ↦ (U.orbitDimension x L ε : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (sub_pos.mpr h))] with T ht h'
    apply (div_le_div_of_nonneg_right (U.orbitDimension_repeated x hε ht.le hL) ht.le).trans_lt
    rw [add_div, mul_div_cancel_left₀ _ ht.ne']
    linarith

/-- If a linear map `A` with `‖A‖ ≤ 1` satisfies `A (U_t x) = V_t y` for all `t`, then the rate of
`y` under `V` is at most that of `x` under `U`. -/
theorem orbitRate_le_of_contraction {V : UnitaryFlow H} {y : H}
    (hε : 0 < ε) (A : K →L[ℂ] H) (hA : ‖A‖ ≤ 1) (h : ∀ t, A (U t x) = V t y) :
    V.orbitRate y ε ≤ U.orbitRate x ε := by
  apply le_of_tendsto_of_tendsto (V.tendsto_orbitRate y hε) (U.tendsto_orbitRate x hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (orbitDimension_le_of_contraction hε A hA h)) ht.le

/-- The rate is nonincreasing in the error `ε > 0`. -/
theorem orbitRate_antitone (U : UnitaryFlow K) (x : K)
    (hε : 0 < ε) (h : ε ≤ δ) : U.orbitRate x δ ≤ U.orbitRate x ε := by
  apply le_of_tendsto_of_tendsto (U.tendsto_orbitRate x (hε.trans_le h))
    (U.tendsto_orbitRate x hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (U.orbitDimension_antitone x T hε h)) ht.le

end ManyBody.UnitaryFlow
