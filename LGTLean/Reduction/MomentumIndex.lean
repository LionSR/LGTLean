/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumCenter

/-!
# The momenta of a torus as integer vectors

The momenta of the torus of period `L` in the cube `[-π, π]^D` are `centeredMomentum p = (2π/L) z`,
where `z = momentumIndex p` is the integer vector with the components `p i - ⌊L/2⌋`, `0 ≤ p i < L`
(`LGTLean/Reduction/MomentumCenter.lean`). Every fixed `z ∈ ℤ^D` occurs for all large `L`. Thus a
sum over the momenta of the torus is a sum over `ℤ^D` of a function that vanishes outside a box, and
for `L → ∞` one can take the limit under the sum.

## Main definitions

* `LGT.momentumIndex`.

## Main results

* `LGT.sum_centeredMomentum_eq_tsum`, `LGT.eventually_mem_range_momentumIndex`.
-/

open Filter Real Set Topology

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The integer vector with the components `p i - ⌊L/2⌋` of a tuple `p` with `0 ≤ p i < L`. -/
def momentumIndex (p : Fin D → Fin L) : Fin D → ℤ :=
  fun i ↦ ((p i).val : ℤ) - (L / 2 : ℕ)

theorem momentumIndex_injective : Function.Injective (momentumIndex (D := D) (L := L)) := by
  intro p q hpq
  funext i
  apply Fin.ext
  have := congrFun hpq i
  unfold momentumIndex at this
  omega

/-- The centred momentum of `p` is `2π/L` times its integer vector. -/
theorem centeredMomentum_eq_smul (p : Fin D → Fin L) :
    centeredMomentum p = (2 * π / L) • fun i ↦ (momentumIndex p i : ℝ) := by
  ext i
  simp only [centeredMomentum, gridMomentum, momentumCenter, momentumIndex, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_natCast, mul_sub]

theorem norm_intCast_eq_intNorm (z : Fin D → ℤ) :
    ‖fun i ↦ (z i : ℝ)‖ = intNorm z := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (intNorm_nonneg z)).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using abs_le_intNorm z i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rw [Int.norm_eq_abs, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (fun j ↦ (z j : ℝ)) i

variable {P : ℕ → ℕ}

/-- Every `z ∈ ℤ^D` is the integer vector of a momentum of the torus of period `P i`, for all large
`i`. -/
theorem eventually_mem_range_momentumIndex (hP : Tendsto P atTop atTop) (z : Fin D → ℤ) :
    ∀ᶠ i in atTop, z ∈ Set.range (momentumIndex (L := P i)) := by
  filter_upwards [hP.eventually_ge_atTop (2 * (Finset.univ.sup fun j ↦ (z j).natAbs) + 1)]
    with i hi
  have h (j : Fin D) : (z j).natAbs ≤ Finset.univ.sup fun k ↦ (z k).natAbs :=
    Finset.le_sup (f := fun k ↦ (z k).natAbs) (Finset.mem_univ _)
  refine ⟨fun j ↦ ⟨(z j + (P i / 2 : ℕ)).toNat, by have := h j; omega⟩, ?_⟩
  ext j
  simp only [momentumIndex]
  have := h j
  omega

theorem tendsto_momentum_spacing [∀ i, NeZero (P i)] (hP : Tendsto P atTop atTop) :
    Tendsto (fun i ↦ 2 * π / P i) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp hP), Eventually.of_forall fun i ↦ ?_⟩
  change 0 < 2 * π / P i
  exact div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos _))

/-- The sum of `f` over the momenta of the torus in `[-π, π]^D` is the sum over `z ∈ ℤ^D` of
`f ((2π/L) z)`, with the value zero for the `z` that are not in the range of `momentumIndex`. -/
theorem sum_centeredMomentum_eq_tsum (f : (Fin D → ℝ) → ℝ) :
    ∑ p : Fin D → Fin L, f (centeredMomentum p) =
      ∑' z : Fin D → ℤ, (Set.range (momentumIndex (L := L))).indicator
        (fun v ↦ f ((2 * π / L) • fun j ↦ (v j : ℝ))) z := by
  classical
  have hs : Function.support ((Set.range (momentumIndex (D := D) (L := L))).indicator
      (fun v ↦ f ((2 * π / L) • fun j ↦ (v j : ℝ)))) ⊆ Set.range (momentumIndex (L := L)) :=
    Set.support_indicator_subset
  rw [← momentumIndex_injective.tsum_eq hs, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Set.indicator_of_mem (Set.mem_range_self p), centeredMomentum_eq_smul]

/-- For every `z ∈ ℤ^D`, `(2π / P i) z` is a momentum of the torus of period `P i`, for all large
`i`. -/
theorem eventually_isTorusMomentum_smul [∀ i, NeZero (P i)] (hP : Tendsto P atTop atTop)
    (z : Fin D → ℤ) :
    ∀ᶠ i in atTop, IsTorusMomentum (P i)
      (fun j ↦ (((2 * π / P i) • (fun k ↦ (z k : ℝ))) j : ℂ)) := by
  filter_upwards [eventually_mem_range_momentumIndex hP z] with i hi
  obtain ⟨p, rfl⟩ := hi
  rw [← centeredMomentum_eq_smul]
  exact isTorusMomentum_centeredMomentum p

end LGT
