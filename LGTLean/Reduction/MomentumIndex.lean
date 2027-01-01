/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumCenter

/-!
# Momentum in units of the first frequency

In units of `2π/L` the centred grid is a subset of `ℤᴰ`. It
contains any fixed integer point once the side is large enough.
This allows summation on the same lattice for all volumes.
-/

open Filter Real Set Topology

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The integer vector labelling a point of the centred momentum grid. -/
def momentumIndex (p : Fin D → Fin L) : Fin D → ℤ :=
  fun i ↦ ((p i).val : ℤ) - (L / 2 : ℕ)

theorem momentumIndex_injective : Function.Injective (momentumIndex (D := D) (L := L)) := by
  intro p q hpq
  funext i
  apply Fin.ext
  have := congrFun hpq i
  unfold momentumIndex at this
  omega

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

/-- Every fixed mode occurs on all sufficiently large grids. -/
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

/-- Sum over all integer frequencies, extending by zero outside the grid. -/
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

/-- Every fixed integer wave number gives an allowed momentum eventually. -/
theorem eventually_isTorusMomentum_smul [∀ i, NeZero (P i)] (hP : Tendsto P atTop atTop)
    (z : Fin D → ℤ) :
    ∀ᶠ i in atTop, IsTorusMomentum (P i)
      (fun j ↦ (((2 * π / P i) • (fun k ↦ (z k : ℝ))) j : ℂ)) := by
  filter_upwards [eventually_mem_range_momentumIndex hP z] with i hi
  obtain ⟨p, rfl⟩ := hi
  rw [← centeredMomentum_eq_smul]
  exact isTorusMomentum_centeredMomentum p

end LGT
