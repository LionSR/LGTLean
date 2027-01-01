/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalCore

/-!
# Disjoint states, by a charge that is measured far away

Two states `ω`, `ω'` of a C*-algebra `A` are *disjoint* (`ManyBody.AreDisjoint`) if there is no
bounded operator between their Hilbert spaces, except zero, that intertwines the representations.
Then no subrepresentation of the one is equivalent to one of the other.

Let `T_i` be contractions in `A` that commute asymptotically with the elements of a dense set, for
example operators that are localized farther and farther away. If `T_i Ω → z Ω` in the Hilbert space
of `ω`, then `T_i → z` strongly on the whole space (`ManyBody.tendsto_gnsStarAlgHom_apply`). Hence,
if the numbers `z`, `z'` for two states are different:

* `ManyBody.areDisjoint_of_tendsto`: **the states are disjoint**;
* `ManyBody.not_mem_folium_of_tendsto`: `ω'` is not given by a vector or a density matrix in the
  Hilbert space of `ω`.

For `T_i` one can take the operators that measure the total charge in a large ball by operators on
its boundary only.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Disjoint states**: no nonzero bounded operator intertwines their representations. -/
def AreDisjoint (ω ω' : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ V : ω.GNS →L[ℂ] ω'.GNS,
    (∀ X x, V (ω.gnsStarAlgHom X x) = ω'.gnsStarAlgHom X (V x)) → V = 0

variable {I : Type*} {l : Filter I} {T : I → A} {S : Set A} {ω ω' : A →ₚ[ℂ] ℂ} {z z' : ℂ}

/-- **An asymptotically central sequence with a sharp value** in the state `ω` converges strongly to
this value in the representation of `ω`. -/
theorem tendsto_gnsStarAlgHom_apply (hS : Dense S) (hT : ∀ i, ‖T i‖ ≤ 1)
    (hcomm : ∀ X ∈ S, Tendsto (fun i ↦ T i * X - X * T i) l (𝓝 0))
    (hz : Tendsto (fun i ↦ ω (star (T i - z • 1) * (T i - z • 1))) l (𝓝 0)) (x : ω.GNS) :
    Tendsto (fun i ↦ ω.gnsStarAlgHom (T i) x) l (𝓝 (z • x)) := by
  -- the vacuum
  have h0 : Tendsto (fun i ↦ gnsVector ω (T i - z • 1)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h1 : ∀ i, ‖gnsVector ω (T i - z • 1)‖ =
        √‖ω (star (T i - z • 1) * (T i - z • 1))‖ := fun i ↦ by
      rw [← inner_gnsVector, inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    simp only [h1]
    have h2 := (Real.continuous_sqrt.tendsto _).comp hz.norm
    simpa only [Function.comp_def, norm_zero, Real.sqrt_zero] using h2
  -- the vectors `X Ω`
  have h1 : ∀ X ∈ S, Tendsto (fun i ↦ ω.gnsStarAlgHom (T i) (gnsVector ω X)) l
      (𝓝 (z • gnsVector ω X)) := fun X hX ↦ by
    have h2 : ∀ i, ω.gnsStarAlgHom (T i) (gnsVector ω X) = gnsVector ω (T i * X - X * T i) +
        ω.gnsStarAlgHom X (gnsVector ω (T i - z • 1)) + z • gnsVector ω X := fun i ↦ by
      rw [gnsStarAlgHom_gnsVector, gnsStarAlgHom_gnsVector, ← map_add, ← map_smul, ← map_add]
      congr 1
      rw [mul_sub, mul_smul_comm, mul_one]
      abel
    simp only [h2]
    have h3 := ((continuous_gnsVector ω).tendsto 0).comp (hcomm X hX)
    have h4 := ((ω.gnsStarAlgHom X).continuous.tendsto 0).comp h0
    rw [map_zero] at h3 h4
    simpa using (h3.add h4).add_const (z • gnsVector ω X)
  -- all vectors
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hd : Dense (gnsVector ω '' S) :=
    (denseRange_gnsVector ω).dense_image (continuous_gnsVector ω) hS
  obtain ⟨_, ⟨X, hX, rfl⟩, hxX⟩ := Metric.mem_closure_iff.1 (hd x) (ε / (2 * (2 + ‖z‖)))
    (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (h1 X hX) (ε / 2) (by positivity)] with i hi
  set y := gnsVector ω X
  have h5 : ‖ω.gnsStarAlgHom (T i) (x - y)‖ ≤ ‖x - y‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom (T i)).trans (hT i))
  rw [dist_eq_norm] at hi hxX ⊢
  have h6 : ω.gnsStarAlgHom (T i) x - z • x = ω.gnsStarAlgHom (T i) (x - y) +
      (ω.gnsStarAlgHom (T i) y - z • y) + z • (y - x) := by
    rw [map_sub, smul_sub]
    abel
  rw [lt_div_iff₀ (by positivity)] at hxX
  have h7 : ‖z • (y - x)‖ = ‖z‖ * ‖x - y‖ := by rw [norm_smul, norm_sub_rev]
  rw [h6]
  refine (norm_add₃_le).trans_lt ?_
  rw [h7]
  nlinarith [norm_nonneg (x - y), norm_nonneg z]

/-- **States with different asymptotic values are disjoint.** -/
theorem areDisjoint_of_tendsto [l.NeBot] (hS : Dense S) (hT : ∀ i, ‖T i‖ ≤ 1)
    (hcomm : ∀ X ∈ S, Tendsto (fun i ↦ T i * X - X * T i) l (𝓝 0))
    (hz : Tendsto (fun i ↦ ω (star (T i - z • 1) * (T i - z • 1))) l (𝓝 0))
    (hz' : Tendsto (fun i ↦ ω' (star (T i - z' • 1) * (T i - z' • 1))) l (𝓝 0)) (hne : z ≠ z') :
    AreDisjoint ω ω' := fun V hV ↦ by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := (V.continuous.tendsto _).comp (tendsto_gnsStarAlgHom_apply hS hT hcomm hz x)
  have h2 := tendsto_gnsStarAlgHom_apply hS hT hcomm hz' (V x)
  have h3 : z • V x = z' • V x := by
    rw [← map_smul]
    exact tendsto_nhds_unique h1 (h2.congr fun i ↦ (hV (T i) x).symm)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h3
  exact h3.resolve_left hne

/-- **States with different asymptotic values have no density matrix in common**: `ω'` is not of the
form `X ↦ Σ_n ⟨x_n, X x_n⟩` with vectors `x_n` in the Hilbert space of `ω`. -/
theorem not_mem_folium_of_tendsto [l.NeBot] [l.IsCountablyGenerated] (hS : Dense S)
    (hT : ∀ i, ‖T i‖ ≤ 1) (hcomm : ∀ X ∈ S, Tendsto (fun i ↦ T i * X - X * T i) l (𝓝 0))
    (hz : Tendsto (fun i ↦ ω (star (T i - z • 1) * (T i - z • 1))) l (𝓝 0))
    (hz' : Tendsto (fun i ↦ ω' (star (T i - z' • 1) * (T i - z' • 1))) l (𝓝 0)) (hne : z ≠ z')
    (h1 : ω' 1 = 1) {ν : Type*} (x : ν → ω.GNS) :
    ¬ ∀ X, HasSum (fun n ↦ ⟪x n, ω.gnsStarAlgHom X (x n)⟫_ℂ) (ω' X) := fun hx ↦ by
  have hx1 := hx 1
  simp only [map_one, h1, one_apply_eq_self] at hx1
  have hsum : Summable fun n ↦ ‖x n‖ * ‖x n‖ := by
    have h2 := hx1.summable.norm
    refine h2.congr fun n ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
    simp
  -- the value in the state `ω'`
  have h2 : Tendsto (fun i ↦ ω' (T i)) l (𝓝 z') := by
    have h3 := tendsto_gnsStarAlgHom_apply hS hT hcomm hz' (gnsVector ω' 1)
    have h4 := (tendsto_const_nhds (x := gnsVector ω' 1)).inner (𝕜 := ℂ) h3
    simp only [gnsStarAlgHom_gnsVector, inner_smul_right, inner_gnsVector, star_one, one_mul,
      mul_one, h1] at h4
    exact h4
  -- the value in the density matrix
  have h3 : Tendsto (fun i ↦ ∑' n, ⟪x n, ω.gnsStarAlgHom (T i) (x n)⟫_ℂ) l
      (𝓝 (∑' n, ⟪x n, z • x n⟫_ℂ)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_) (.of_forall fun i n ↦ ?_)
    · exact tendsto_const_nhds.inner (tendsto_gnsStarAlgHom_apply hS hT hcomm hz (x n))
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom (T i)).trans (hT i))
  simp only [(hx _).tsum_eq, inner_smul_right, tsum_mul_left, hx1.tsum_eq, mul_one] at h3
  exact hne (tendsto_nhds_unique h3 h2)

end ManyBody

end
