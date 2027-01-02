/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CodeSquares
import LGTLean.Models.PureGauge.ConfigurationCausality

/-!
# Correlations of states prepared from a product state by a unitary of finite range

Let `U` be a unitary operator on the states of the links of the `L × L` torus which maps every
operator on a square to an operator on the square enlarged by `R` on each side (`LGT.Z2.Spreads`);
circuits of depth `D` with gates of side `s` have this property with `R = Ds`. In the `ℓ¹`
distance of the starting points of links on the torus we prove:

* for an operator `A` on a set `S` of links, `U* A U` acts on the links at distance at most `2R`
  from `S` (`HasCausalRadius`);
* for a product state `Ω`, operators on two sets of links at distance greater than `4R` are
  uncorrelated in the state `U Ω` (`ClustersAt`).

The first statement concerns the inverse conjugation: an operator on one link commutes with the
operators on all distant links after conjugation with `U`, hence also before it. Gates in one
layer may overlap if they commute.

## Main results

* `LGT.Z2.Spreads.causal`, `LGT.Z2.Spreads.clustersAt`.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

open ManyBody Finset

private theorem cycleDist_walk_le (v : ZMod L) (i : ℕ) : cycleDist (v + (i : ZMod L)) v ≤ i := by
  induction i with
  | zero => simp [cycleDist_self]
  | succ i ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (cycleDist_triangle _ (v + (i : ZMod L)) _).trans
      ((Nat.add_le_add (cycleDist_add_one_le _) ih).trans_eq (Nat.add_comm _ _))

private theorem cycleDist_centered (v : ZMod L) {i r : ℕ} (hi : i < 1 + 2 * r) :
    cycleDist v (v - (r : ZMod L) + (i : ZMod L)) ≤ r := by
  rcases le_total i r with h | h
  · have he : v = (v - (r : ZMod L) + (i : ZMod L)) + ((r - i : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h]
      abel
    exact le_trans (le_of_eq (congrArg (cycleDist · (v - (r : ZMod L) + (i : ZMod L))) he))
      ((cycleDist_walk_le _ _).trans (Nat.sub_le ..))
  · have he : v - (r : ZMod L) + (i : ZMod L) = v + ((i - r : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h]
      abel
    rw [he, cycleDist_comm]
    exact (cycleDist_walk_le _ _).trans (by omega)

variable {R : ℕ}

/-- The matrix of an operator `U` with `Spreads U R` is unitary. -/
theorem Spreads.unitary {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) :
    coordinateMatrix (linkEquiv L) U.toLinearMap ∈ Matrix.unitaryGroup 𝒞 ℂ := by
  refine coordinateMatrix_unitary _ fun φ φ' ↦ ?_
  simpa only [stateInner_eq_dot, linkEquiv_apply, LinearEquiv.coe_toLinearMap] using hU.1 φ φ'

/-- For an operator `O` on the links starting at one vertex, the matrix of `U O U*` is supported
on the links at distance at most `2R`. -/
theorem Spreads.forward {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) (e : ℰ)
    {O : Module.End ℂ 𝓗} (hO : O ∈ squareAlgebra e.1 1) :
    let A := coordinateMatrix (linkEquiv L) U.toLinearMap
    A * coordinateMatrix (linkEquiv L) O * star A ∈
      supportedOperators (fun _ : ℰ ↦ ℤˣ) ((linkGeometry L).ball e (2 * R)) := by
  let F := coordinateMatrix (linkEquiv L)
  let A := F U.toLinearMap
  have he : F U.symm.toLinearMap = star A := by
    have h1 : A * F U.symm.toLinearMap = 1 := by
      rw [show A = F U.toLinearMap from rfl, ← map_mul,
        show U.toLinearMap * U.symm.toLinearMap = (1 : Module.End ℂ 𝓗) by
          exact LinearMap.ext fun φ ↦ U.apply_symm_apply φ, map_one]
    calc F U.symm.toLinearMap = star A * A * F U.symm.toLinearMap := by
            rw [Unitary.star_mul_self_of_mem hU.unitary, one_mul]
      _ = star A := by rw [mul_assoc, h1, mul_one]
  have h1 := hU.2 e.1 1 O hO
  rw [squareAlgebra_eq] at h1
  have h2 := coordinateMatrix_supported (R := (linkGeometry L).ball e (2 * R))
    (fun f hf ↦ ?_) h1
  · change F (U.toLinearMap * O * U.symm.toLinearMap) ∈ _ at h2
    rw [map_mul, map_mul, he] at h2
    exact h2
  · obtain ⟨i, j, hi, hj, hf⟩ := hf
    rw [Geometry.mem_ball]
    change cycleDist e.1.1 f.1.1 + cycleDist e.1.2 f.1.2 ≤ 2 * R
    rw [hf, two_mul]
    exact Nat.add_le_add (cycleDist_centered _ hi) (cycleDist_centered _ hj)

/-- If `U` enlarges squares by at most `R`, then for every operator `A` on a set `S` of links
`U* A U` acts on the links at distance at most `2R` from `S`. -/
theorem Spreads.causal {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) :
    HasCausalRadius (fun _ : ℰ ↦ ℤˣ) (linkGeometry L) (2 * R)
      (coordinateMatrix (linkEquiv L) U.toLinearMap) := by
  have hi : Function.Injective (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) := by
    intro u v he
    exact Units.ext (Int.cast_injective (α := ℂ) he)
  refine hasCausalRadius_of_generators hU.unitary hi (fun e ↦ ?_) (fun e u ↦ ?_)
  · have hZ : linkZ L e ∈ squareAlgebra e.1 1 :=
      Algebra.subset_adjoin ⟨e, inSquare_self e one_pos, .inl rfl⟩
    simpa only [coordinateMatrix_linkZ] using hU.forward e hZ
  · rcases Int.units_eq_one_or u with h | h
    · rw [h, Pi.mulSingle_one, map_one, mul_one,
        Unitary.mul_star_self_of_mem hU.unitary]
      exact one_mem _
    · have hX : linkX L e ∈ squareAlgebra e.1 1 :=
        Algebra.subset_adjoin ⟨e, inSquare_self e one_pos, .inr rfl⟩
      rw [h]
      simpa only [coordinateMatrix_linkX] using hU.forward e hX

/-- A product state has norm one. -/
theorem IsProductState.norm {Ω : 𝓗} (hΩ : IsProductState Ω) :
    ‖(WithLp.toLp 2 (linkFun Ω) : EuclideanSpace ℂ 𝒞)‖ = 1 := by
  obtain ⟨ω, hω, he⟩ := hΩ
  let w (e : ℰ) : EuclideanSpace ℂ ℤˣ := WithLp.toLp 2 (ω e)
  have h1 (e) : ‖w e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, show (univ : Finset ℤˣ) = {1, -1} by decide,
      sum_pair (by decide : (1 : ℤˣ) ≠ -1), one_pow]
    exact hω e
  rw [show linkFun Ω = QuantumCircuit.productVector (X := fun _ ↦ ℤˣ) (fun e x ↦ w e x)
    from funext he, QuantumCircuit.norm_toLp_productVector]
  simp [h1]

/-- If `U` enlarges squares by at most `R` and `Ω` is a product state, then in the state `U Ω`
operators on two sets of links at distance greater than `4R` are uncorrelated. -/
theorem Spreads.clustersAt {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) {Ω : 𝓗}
    (hΩ : IsProductState Ω) :
    ClustersAt (X := fun _ ↦ ℤˣ) (linkGeometry L) (WithLp.toLp 2 (linkFun (U Ω))) (4 * R) 0 := by
  have hn := hΩ.norm
  obtain ⟨ω, _, he⟩ := hΩ
  have hc := hU.causal.clustersAt hU.unitary hn ω (funext he)
  have h1 : toEuclideanLin (coordinateMatrix (linkEquiv L) U.toLinearMap)
      (WithLp.toLp 2 (linkFun Ω)) = WithLp.toLp 2 (linkFun (U Ω)) :=
    WithLp.ofLp_injective 2 (coordinateMatrix_mulVec (linkEquiv L) U.toLinearMap Ω)
  rwa [h1, show 2 * (2 * R) = 4 * R by ring] at hc

end LGT.Z2

end
