/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitDimension
import LGTLean.Net.OrbitSampling
import LGTLean.Net.PacketRestriction

/-!
# The cost of representing a packet over a long time

For a fixed tolerance strictly between zero and one, the least dimension
of a subspace approximating the entire trajectory of a uniform packet
has an exact rate. The lower bound counts orthogonal translates.
For the upper bound keep just over the required fraction of the interval
and spend the remaining error on approximation by finite Fourier sums.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : UnitaryFlow K} {x : K} {a w : ℝ}

/-- The minimum dimension for one fixed approximating space over the entire
observation interval. At positive accuracy this minimum is attained. -/
def orbitDimension (U : UnitaryFlow K) (x : K) (T ε : ℝ) : ℕ :=
  sInf {n | ∃ S : Submodule ℂ K, FiniteDimensional ℂ S ∧ Module.finrank ℂ S = n ∧
    U.ApproximatesOrbit x T ε S}

theorem ApproximatesOrbit.dimension_le {S : Submodule ℂ K} [FiniteDimensional ℂ S]
    {T ε : ℝ} (h : U.ApproximatesOrbit x T ε S) :
    U.orbitDimension x T ε ≤ Module.finrank ℂ S :=
  Nat.sInf_le ⟨S, inferInstance, rfl, h⟩

theorem exists_orbitDimension (U : UnitaryFlow K) (x : K) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Submodule ℂ K, FiniteDimensional ℂ S ∧ Module.finrank ℂ S = U.orbitDimension x T ε ∧
      U.ApproximatesOrbit x T ε S := by
  classical
  have hc := (isCompact_Icc (a := 0) (b := T)).image (U.continuous x)
  obtain ⟨s, -, hs, hcov⟩ := hc.finite_cover_balls hε
  let S := Submodule.span ℂ s
  have h : U.ApproximatesOrbit x T ε S := by
    intro t ht
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcov (mem_image_of_mem _ ht))
    obtain ⟨hz, he⟩ := mem_iUnion.mp hz
    exact ⟨z, Submodule.subset_span hz, (dist_eq_norm _ _).symm.le.trans he.le⟩
  let A := {n | ∃ V : Submodule ℂ K, FiniteDimensional ℂ V ∧ Module.finrank ℂ V = n ∧
    U.ApproximatesOrbit x T ε V}
  have hn : A.Nonempty := ⟨_, S, FiniteDimensional.span_of_finite ℂ hs, rfl, h⟩
  exact Nat.sInf_mem hn

/-- At every fixed accuracy the cost per time is bounded above by the retained
width over `2π` as soon as the omitted squared norm is below the error budget. -/
theorem IsIntervalPacket.orbitDimension_upper [CompleteSpace K]
    (hx : U.IsIntervalPacket x a w) {ε r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (he : √(1 - r) < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T →
      (U.orbitDimension x T ε : ℝ) ≤ T * (r * w / (2 * π)) + C := by
  obtain ⟨y, hy, hd⟩ := hx.exists_restriction hr hr'
  obtain ⟨C, hC⟩ := exists_interval_span (mul_pos hr hx.width_pos) hy.inner (sub_pos.mpr he)
  refine ⟨C, fun T hT ↦ ?_⟩
  obtain ⟨S, hS, hdim, h⟩ := hC T hT
  have hs : U.ApproximatesOrbit x T ε S := by
    intro t ht
    obtain ⟨z, hz, hez⟩ := h t ht
    refine ⟨(√r : ℂ) • z, S.smul_mem _ hz, ?_⟩
    rw [← sub_add_sub_cancel (U t x) ((√r : ℂ) • U t y) ((√r : ℂ) • z), ← smul_sub]
    apply (norm_add_le _ _).trans
    have h₀ : ‖U t x - (√r : ℂ) • U t y‖ = √(1 - r) := by
      rw [← hd t, Real.sqrt_sq (norm_nonneg _)]
    rw [h₀, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h₁ := mul_le_of_le_one_left (norm_nonneg (U t y - z)) (Real.sqrt_le_one.mpr hr')
    linarith
  exact (Nat.cast_le.mpr hs.dimension_le).trans hdim

/-- **Exact limiting dimension per time.** The approximating subspace can depend
on the time horizon and the tolerance. At each horizon a single subspace must
work at every real time, including between the orthogonal samples. -/
theorem IsIntervalPacket.tendsto_orbitDimension [CompleteSpace K]
    (hx : U.IsIntervalPacket x a w) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun T : ℝ ↦ (U.orbitDimension x T ε : ℝ) / T) atTop
      (𝓝 ((1 - ε ^ 2) * w / (2 * π))) := by
  have hw := hx.width_pos
  have hp : 0 < 2 * π / w := by positivity
  have h₀ : 0 < 1 - ε ^ 2 := by nlinarith
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨S, hS, hdim, h⟩ := U.exists_orbitDimension x T hε
    have h₁ := hx.dimension_lower hT.le S h
    rw [hdim] at h₁
    apply hb.trans
    rw [lt_div_iff₀ hT]
    apply lt_of_lt_of_le _ h₁
    rw [show (1 - ε ^ 2) * w / (2 * π) * T = T / (2 * π / w) * (1 - ε ^ 2)
          by rw [div_div_eq_mul_div]; ring]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) h₀
  · have hb' : (1 - ε ^ 2) < b * (2 * π) / w := by
      exact (lt_div_iff₀ hw).mpr ((div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hb)
    obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hb' (show 1 - ε ^ 2 < 1 by nlinarith))
    rw [lt_min_iff] at hr'
    obtain ⟨C, hC⟩ := hx.orbitDimension_upper (h₀.trans hr) hr'.2.le
      ((Real.sqrt_lt' hε).mpr (by linarith : 1 - r < ε ^ 2))
    have hrb : r * w / (2 * π) < b := (div_lt_iff₀ (by positivity)).mpr
      ((lt_div_iff₀ hw).mp hr'.1)
    have hlim : Tendsto (fun T : ℝ ↦ C / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds
      (sub_pos.mpr hrb))] with T hT h
    apply (div_le_div_of_nonneg_right (hC T hT.le) hT.le).trans_lt
    rw [add_div, mul_div_cancel_left₀ _ hT.ne']
    linarith

end ManyBody.UnitaryFlow
