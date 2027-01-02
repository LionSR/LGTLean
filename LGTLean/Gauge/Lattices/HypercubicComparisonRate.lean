/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicInternalSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The optimal constant in a comparison of plaquette fields on a torus

Let `v` be a field on the pairs `μ < ν` of directions with internal labels in a finite set `R`, and
`χ` a character of `(ℤ/L)^D` with the momentum `k`. Let `N_χ(v)` (`internalNeighbourForm` for the
function `z ↦ χ(-z)`) be the sum of `|v_{q,i} - χ(-z) v_{q',j}|²` over all labels and all plaquettes
`(z, q)`, `(0, q')` that are equal or have a common link. `plaquetteComparisonConstants L D R` is
the set of the numbers `C` such that for all `χ` and `v`

    (∑_μ (1 - cos k_μ)) ‖v‖² + ∑_{a,b} |v_a - v_b|² ≤ C · N_χ(v).

For `L, D ≥ 3` and nonempty `R` the least such constant lies between `(D - 2)/4` and `D/4`,
uniformly in `L` and `R`, so that it is `D/4 (1 + o(1))` as `D → ∞`. The upper bound comes from
`LGT.energy_le_waveDeficit`. For the lower bound one takes a character that is nontrivial in one
direction, with the phase `z`, and the field that is `z` on the planes containing this direction and
`1` on the others.

## Main definitions

* `LGT.plaquetteComparisonConstants`.

## Main results

* `LGT.plaquetteComparisonConstants_bounds`, `LGT.tendsto_plaquetteComparisonConstants`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The trial vector takes the product of the two endpoint phases. -/
private def twistedPlanes (u : Fin D → ℂ) (q : PairIndex (Fin D)) : ℂ :=
  u q.val.1 * u q.val.2

private theorem norm_twistedPlanes {u : Fin D → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    normSqSum (twistedPlanes u) = Fintype.card (PairIndex (Fin D)) := by
  simp [normSqSum, twistedPlanes, hu]

private theorem incidence_twistedPlanes {u : Fin D → ℂ} (hu : ∀ i, ‖u i‖ = 1) (i : Fin D) :
    ((pairFactor 1 (fun j ↦ 1 + u j))ᴴ *ᵥ twistedPlanes u) i =
      u i * ∑ j ∈ univ.erase i, (1 + u j) := by
  have he (j : Fin D) : starRingEnd ℂ (u j) * u j = 1 := by
    rw [Complex.conj_mul', hu]
    norm_num
  rw [← sum_incident_pairs i (fun j ↦ 1 + u j), sum_filter, mul_sum, mulVec, dotProduct]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases h₁ : i = q.val.1
  · subst i
    simp [pairFactor, q.property.ne, twistedPlanes]
    linear_combination u q.val.1 * he q.val.2
  by_cases h₂ : i = q.val.2
  · subst i
    simp [pairFactor, h₁, twistedPlanes]
    linear_combination u q.val.2 * he q.val.1
  simp [pairFactor, h₁, h₂]

private theorem chord_norm (a c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(a : ℂ) + c * (z - 1)‖ ^ 2 = a ^ 2 - c * (a - c) * ‖1 - z‖ ^ 2 := by
  have hz' : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [show (a : ℂ) + c * (z - 1) = ↑(a - c) + (c : ℂ) * z by push_cast; ring,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub]
  have hr : Complex.normSq ((a : ℂ) - c) = (a - c) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.normSq_eq_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp [hr, Complex.normSq_mul, hz', Complex.mul_re]
  ring

private theorem sum_twistedPlanes (μ : Fin D) (z : ℂ) :
    ∑ q, twistedPlanes (fun j ↦ if μ = j then z else 1) q =
      (Fintype.card (PairIndex (Fin D)) : ℂ) + (D - 1 : ℂ) * (z - 1) := by
  have he (q : PairIndex (Fin D)) :
      twistedPlanes (fun j ↦ if μ = j then z else 1) q =
        1 + if μ = q.val.1 ∨ μ = q.val.2 then z - 1 else 0 := by
    by_cases h : μ = q.val.1
    · simp [twistedPlanes, h, q.property.ne]
    simp [twistedPlanes, h]
    split <;> ring
  simp only [he, sum_add_distrib, ← sum_filter]
  rw [sum_incident_pairs μ (fun _ ↦ z - 1)]
  simp [card_erase_of_mem, Nat.cast_sub (show 1 ≤ D from Nat.zero_lt_of_lt μ.isLt)]
  ring

private theorem spread_twistedPlanes (μ : Fin D) {z : ℂ} (hz : ‖z‖ = 1) :
    spreadSq (twistedPlanes (fun j ↦ if μ = j then z else 1)) =
      ((D : ℝ) - 1) ^ 2 * (D - 2) * ‖1 - z‖ ^ 2 := by
  have hd : 1 ≤ D := Nat.zero_lt_of_lt μ.isLt
  have hu (i : Fin D) : ‖if μ = i then z else (1 : ℂ)‖ = 1 := by split <;> simp [hz]
  rw [spreadSq_eq, sum_twistedPlanes, norm_twistedPlanes hu]
  have h := chord_norm (Fintype.card (PairIndex (Fin D))) (D - 1) hz
  push_cast at h
  rw [h]
  linear_combination ((D : ℝ) - 1) * ‖1 - z‖ ^ 2 * two_mul_card_pairIndex_real hd

private theorem norm_incidence_twistedPlanes (μ : Fin D) {z : ℂ} (hz : ‖z‖ = 1) :
    let u := fun j ↦ if μ = j then z else 1
    normSqSum ((pairFactor 1 (fun j ↦ 1 + u j))ᴴ *ᵥ twistedPlanes u) =
      D * (2 * ((D : ℝ) - 1)) ^ 2 - (D - 1) * (2 * D - 3) * ‖1 - z‖ ^ 2 := by
  intro u
  have hu (i) : ‖u i‖ = 1 := by unfold u; split <;> simp [hz]
  have hs : ∑ i, (1 + u i) = 2 * ((D : ℂ) - 1) + (1 + z) := by
    have he (i) : 1 + u i = 2 + if μ = i then z - 1 else 0 := by
      unfold u
      split <;> ring
    simp [he, sum_add_distrib]
    ring
  have hrow (i : Fin D) :
      ‖((pairFactor 1 (fun j ↦ 1 + u j))ᴴ *ᵥ twistedPlanes u) i‖ ^ 2 =
        (2 * ((D : ℝ) - 1)) ^ 2 - if μ = i then 0 else (2 * D - 3) * ‖1 - z‖ ^ 2 := by
    rw [incidence_twistedPlanes hu, norm_mul, hu, one_mul, sum_erase_eq_sub (mem_univ _), hs]
    by_cases h : μ = i
    · rw [ite_eq_left h, show u i = z from ite_eq_left h, add_sub_cancel_right, sub_zero]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [ite_eq_right h, show u i = 1 from ite_eq_right h]
      have hc := chord_norm (2 * (D - 1 : ℝ)) 1 hz
      push_cast at hc
      rw [show 2 * (D - 1 : ℂ) + (1 + z) - (1 + 1) = 2 * (D - 1 : ℂ) + 1 * (z - 1) by ring, hc]
      ring
  have he (i : Fin D) (r : ℝ) : (if μ = i then 0 else r) = r - if μ = i then r else 0 := by
    split <;> ring
  simp only [normSqSum, hrow, he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
  ring

/-- A phase in one direction gives an explicit nonconstant test mode. -/
private theorem one_phase_deficit (μ : Fin D) {z : ℂ} (hz : ‖z‖ = 1)
    {k : Fin D → ℝ} (hk : ∀ i, Complex.exp (Complex.I * k i) = if μ = i then z else 1) :
    waveDeficit k (twistedPlanes (fun j ↦ if μ = j then z else 1)) =
      ((D : ℝ) - 1) * (2 * D - 3) * ‖1 - z‖ ^ 2 := by
  have hup : plusWave k = fun j ↦ 1 + if μ = j then z else 1 := by
    funext j
    rw [plusWave, hk]
  have hu (i : Fin D) : ‖if μ = i then z else (1 : ℂ)‖ = 1 := by split <;> simp [hz]
  rw [waveDeficit, hup, norm_twistedPlanes hu, norm_incidence_twistedPlanes μ hz]
  linear_combination 4 * ((D : ℝ) - 1) *
    two_mul_card_pairIndex_real (show 1 ≤ D from Nat.zero_lt_of_lt μ.isLt)

/-- The numbers `C` with `(∑_μ (1 - cos k_μ)) ‖v‖² + ∑_{a,b} |v_a - v_b|² ≤ C · N_χ(v)` for every
character `χ` of the torus, with the momentum `k`, and every field `v` on the pairs of directions
with labels in `R`. Here `N_χ(v)` is the sum of `|v_{q,i} - χ(-z) v_{q',j}|²` over the pairs of
plaquettes `(z, q)`, `(0, q')` that are equal or have a common link, and over the labels. -/
def plaquetteComparisonConstants (L D : ℕ) [NeZero L] (R : Type*) [Fintype R] : Set ℝ :=
  {C | ∀ (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℝ),
    (∀ i, χ (Pi.single i 1) = Complex.exp (Complex.I * k i)) →
    ∀ v : PairIndex (Fin D) × R → ℂ,
    (∑ i, (1 - Real.cos (k i))) * normSqSum v + spreadSq v ≤
      C * internalNeighbourForm (fun x ↦ χ (-x)) v}

section Bounds

variable [NeZero L] {R : Type*} [Fintype R]

/-- For `L ≥ 3` the number `D/4` is an admissible constant, for every finite set of labels. -/
theorem quarter_mem_plaquetteComparisonConstants (hL : 3 ≤ L) :
    (D : ℝ) / 4 ∈ plaquetteComparisonConstants L D R := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact fun _ _ hk v ↦ sum_le_internalNeighbourForm_character hL hk v

/-- For `L, D ≥ 3` and a nonempty set of labels every admissible constant is at least
`(D - 1)(D - 2) / (2 (2D - 3))`. -/
theorem plaquetteComparisonConstants_lower [Nonempty R] (hL : 3 ≤ L) (hD : 3 ≤ D)
    {C : ℝ} (hC : C ∈ plaquetteComparisonConstants L D R) :
    ((D : ℝ) - 1) * (D - 2) / (2 * (2 * D - 3)) ≤ C := by
  have : Fact (1 < L) := ⟨by omega⟩
  let μ : Fin D := ⟨0, by omega⟩
  let f : (Fin D → ZMod L) →+ ZMod L := ⟨⟨fun x ↦ x μ, rfl⟩, fun _ _ ↦ rfl⟩
  let χ := (ZMod.stdAddChar (N := L)).compAddMonoidHom f
  let z := ZMod.stdAddChar (1 : ZMod L)
  have hz : ‖z‖ = 1 := AddChar.norm_apply _ _
  have hne : 1 ≠ z := by
    have hi : ZMod.stdAddChar (0 : ZMod L) ≠ z := ZMod.injective_stdAddChar.ne zero_ne_one
    simpa only [AddChar.map_zero_eq_one] using hi
  let k := fun i ↦ (χ (Pi.single i 1)).arg
  have hk (i) : χ (Pi.single i 1) = Complex.exp (Complex.I * k i) := by
    have h := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single i 1))
    rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h
    rw [mul_comm, h]
  have he (i) : Complex.exp (Complex.I * k i) = if μ = i then z else 1 := by
    rw [← hk]
    change ZMod.stdAddChar ((Pi.single i 1 : Fin D → ZMod L) μ) = _
    by_cases hi : μ = i
    · simp [hi, z]
    simp [hi]
  let w := twistedPlanes (fun j ↦ if μ = j then z else 1)
  obtain ⟨v, hs, hv⟩ := exists_internalNeighbourForm_lift (R := R) (χ := fun x ↦ χ (-x))
    hL (fun _ ↦ AddChar.norm_apply _ _) (by simp) w
  have hcost := hC χ k hk v
  have hphase : 0 ≤ ∑ i, (1 - Real.cos (k i)) :=
    sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have ht := (le_add_of_nonneg_left (mul_nonneg hphase (normSqSum_nonneg v))).trans hcost
  rw [hs, hv, neighbourForm_eq_waveDeficit hL (by omega) hk] at ht
  unfold w at ht
  rw [spread_twistedPlanes μ hz, one_phase_deficit μ hz he] at ht
  have hd : 3 ≤ (D : ℝ) := by exact_mod_cast hD
  have hp := mul_pos (by linarith : 0 < (D : ℝ) - 1) (pow_pos (norm_sub_pos_iff.mpr hne) 2)
  apply (div_le_iff₀ (by linarith)).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [ht]

/-- For `L, D ≥ 3` and a nonempty set of labels the least admissible constant lies between
`(D - 2)/4` and `D/4`. -/
theorem plaquetteComparisonConstants_bounds [Nonempty R] (hL : 3 ≤ L) (hD : 3 ≤ D) :
    (D - 2 : ℝ) / 4 ≤ sInf (plaquetteComparisonConstants L D R) ∧
      sInf (plaquetteComparisonConstants L D R) ≤ D / (4 : ℝ) := by
  have hup := quarter_mem_plaquetteComparisonConstants (R := R) (D := D) hL
  have hlo : ∀ C ∈ plaquetteComparisonConstants L D R, (D - 2 : ℝ) / 4 ≤ C := by
    intro C hC
    have hd : 3 ≤ (D : ℝ) := by exact_mod_cast hD
    refine le_trans ?_ (plaquetteComparisonConstants_lower hL hD hC)
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact ⟨le_csInf ⟨_, hup⟩ hlo, csInf_le ⟨_, fun _ h ↦ hlo _ h⟩ hup⟩

end Bounds

open Filter Topology

/-- The least admissible constant divided by `D` tends to `1/4` as `D → ∞`, where the side `l d ≥ 3`
and the nonempty finite set of labels `R d` may depend on the dimension in any way. -/
theorem tendsto_plaquetteComparisonConstants (l : ℕ → ℕ) [∀ d, NeZero (l d)]
    (hl : ∀ d, 3 ≤ l d) (R : ℕ → Type*) [∀ d, Fintype (R d)] [∀ d, Nonempty (R d)] :
    Tendsto (fun d ↦ sInf (plaquetteComparisonConstants (l d) d (R d)) / (d : ℝ))
      atTop (𝓝 (1 / 4)) := by
  have h0 : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hlo : Tendsto (fun d : ℕ ↦ 1 / 4 - (1 / 2 : ℝ) / d) atTop (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [(plaquetteComparisonConstants_bounds (R := R d) (hl d) hd).1]
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [div_le_iff₀ hp]
    linarith only [(plaquetteComparisonConstants_bounds (R := R d) (hl d) hd).2]

end LGT

end
