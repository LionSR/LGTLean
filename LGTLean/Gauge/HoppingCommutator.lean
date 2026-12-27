/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy

/-!
# The commutator of a hop with its adjoint

Let `h = ψ†_x W ψ_y` be the hop along a path from `x` to `y`, and `h' = ψ†_y W⁻¹ ψ_x` the hop
back. If the entries of `W` and `W⁻¹` commute, then

`h' h - h h' = n_y - n_x` (`LGT.GaugeSystem.fermionHopping_commutator`)

with the numbers `n_v = ∑_a ψ†_{v,a} ψ_{v,a}` of the fermions at the ends: the gauge field drops
out.

So the norms of the states that are created by hops from a state without fermions at `x` are
products of integers, without an integral over the gauge group.
-/

open Matrix

noncomputable section

namespace LGT

namespace GaugeSystem

variable {𝕜 G n V E 𝒜 : Type*} [Field 𝕜] [Group G] [Fintype n] [DecidableEq n] {Λ : Lattice V E}
  {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
  [LinearOrder V] [Fintype V] (S : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v}

variable (τ) in
/-- **The number of the fermions at the vertex** `v`, `∑_a ψ†_{v,a} ψ_{v,a}`. -/
def jwNumber (v : V) : 𝒜 := ∑ a, S.jwCreation τ v a * S.jwAnnihilation τ v a

theorem fermionHopping_eq_sum_wilsonLine {x y : V} (p : Λ.Path x y) : S.fermionHopping τ p =
    ∑ a, ∑ b, S.wilsonLine p a b * (S.jwCreation τ x a * S.jwAnnihilation τ y b) := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, ← (S.commute_wilsonLine_jwCreation τ p a b x a).eq, mul_assoc]

variable (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hJ hc

/-- The commutator of two products `ψ†_x ψ_y`. -/
theorem jw_pair_commutator (x y z w : V) (a b c d : n) :
    S.jwCreation τ x a * S.jwAnnihilation τ y b * (S.jwCreation τ z c * S.jwAnnihilation τ w d) -
      S.jwCreation τ z c * S.jwAnnihilation τ w d * (S.jwCreation τ x a * S.jwAnnihilation τ y b) =
      (if y = z ∧ b = c then S.jwCreation τ x a * S.jwAnnihilation τ w d else 0) -
        if w = x ∧ d = a then S.jwCreation τ z c * S.jwAnnihilation τ y b else 0 := by
  have h1 := S.jwAnnihilation_jwCreation hJ hc y z b c
  have h2 := S.jwAnnihilation_jwCreation hJ hc w x d a
  have h3 := S.jwCreation_anticomm hJ hc x z a c
  have h4 := S.jwAnnihilation_anticomm hJ hc y w b d
  generalize S.jwCreation τ x a = X at *
  generalize S.jwAnnihilation τ y b = Y at *
  generalize S.jwCreation τ z c = Z at *
  generalize S.jwAnnihilation τ w d = W at *
  have e1 : (if y = z ∧ b = c then X * W else 0) = X * (if y = z ∧ b = c then 1 else 0) * W := by
    split_ifs <;> simp
  have e2 : (if w = x ∧ d = a then Z * Y else 0) = Z * (if w = x ∧ d = a then 1 else 0) * Y := by
    split_ifs <;> simp
  rw [e1, e2, ← h1, ← h2]
  have h5 : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_left h3
  have h6 : Y * W = -(W * Y) := eq_neg_of_add_eq_zero_left h4
  have e3 : X * (Y * Z + Z * Y) * W - Z * (W * X + X * W) * Y =
      X * Y * (Z * W) - Z * W * (X * Y) + (X * Z * (Y * W) - Z * X * (W * Y)) := by noncomm_ring
  rw [e3, h5, h6]
  noncomm_ring

/-- **The commutator of a hop with the hop back** is the difference of the numbers of the fermions
at the ends. -/
theorem fermionHopping_commutator {x y : V} (p : Λ.Path x y) (q : Λ.Path y x)
    (hpq : S.wilsonLine p * S.wilsonLine q = 1) (hqp : S.wilsonLine q * S.wilsonLine p = 1)
    (hW : ∀ a b c d, Commute (S.wilsonLine q a b) (S.wilsonLine p c d)) :
    S.fermionHopping τ q * S.fermionHopping τ p - S.fermionHopping τ p * S.fermionHopping τ q =
      S.jwNumber τ y - S.jwNumber τ x := by
  have h1 : ∀ b a c d, S.wilsonLine q b a * (S.jwCreation τ y b * S.jwAnnihilation τ x a) *
      (S.wilsonLine p c d * (S.jwCreation τ x c * S.jwAnnihilation τ y d)) -
        S.wilsonLine p c d * (S.jwCreation τ x c * S.jwAnnihilation τ y d) *
          (S.wilsonLine q b a * (S.jwCreation τ y b * S.jwAnnihilation τ x a)) =
        (if a = c then S.wilsonLine q b a * S.wilsonLine p c d *
          (S.jwCreation τ y b * S.jwAnnihilation τ y d) else 0) -
          if d = b then S.wilsonLine p c d * S.wilsonLine q b a *
            (S.jwCreation τ x c * S.jwAnnihilation τ x a) else 0 := fun b a c d ↦ by
    have k1 := S.jw_pair_commutator hJ hc y x x y b a c d
    have k2 : S.jwCreation τ y b * S.jwAnnihilation τ x a * S.wilsonLine p c d =
        S.wilsonLine p c d * (S.jwCreation τ y b * S.jwAnnihilation τ x a) :=
      ((S.commute_wilsonLine_jwCreation τ p c d y b).mul_right
        (S.commute_wilsonLine_jwAnnihilation τ p c d x a)).eq.symm
    have k3 : S.jwCreation τ x c * S.jwAnnihilation τ y d * S.wilsonLine q b a =
        S.wilsonLine q b a * (S.jwCreation τ x c * S.jwAnnihilation τ y d) :=
      ((S.commute_wilsonLine_jwCreation τ q b a x c).mul_right
        (S.commute_wilsonLine_jwAnnihilation τ q b a y d)).eq.symm
    have k4 := (hW b a c d).eq
    generalize S.wilsonLine q b a = Q at *
    generalize S.wilsonLine p c d = P at *
    generalize S.jwCreation τ y b * S.jwAnnihilation τ x a = A at *
    generalize S.jwCreation τ x c * S.jwAnnihilation τ y d = B at *
    have k5 : Q * A * (P * B) - P * B * (Q * A) = Q * P * (A * B - B * A) := by
      calc _ = Q * (A * P) * B - P * (B * Q) * A := by noncomm_ring
        _ = Q * P * A * B - P * Q * B * A := by rw [k2, k3]; noncomm_ring
        _ = _ := by rw [← k4]; noncomm_ring
    rw [k5, k1, ← k4]
    simp only [true_and, mul_sub, mul_ite, mul_zero]
  have h2 : S.fermionHopping τ q * S.fermionHopping τ p -
      S.fermionHopping τ p * S.fermionHopping τ q = ∑ b, ∑ a, ∑ c, ∑ d,
        ((if a = c then S.wilsonLine q b a * S.wilsonLine p c d *
          (S.jwCreation τ y b * S.jwAnnihilation τ y d) else 0) -
          if d = b then S.wilsonLine p c d * S.wilsonLine q b a *
            (S.jwCreation τ x c * S.jwAnnihilation τ x a) else 0) := by
    simp only [← h1, Finset.sum_sub_distrib]
    rw [fermionHopping_eq_sum_wilsonLine, fermionHopping_eq_sum_wilsonLine]
    congr 1
    · simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    · simp only [Finset.sum_mul, Finset.mul_sum]
  rw [h2]
  simp only [Finset.sum_sub_distrib]
  congr 1
  · -- the fermions at `y`
    have h3 : ∀ b d, ∑ a, S.wilsonLine q b a * S.wilsonLine p a d = if b = d then 1 else 0 :=
      fun b d ↦ by rw [← Matrix.mul_apply, hqp, Matrix.one_apply]
    rw [jwNumber]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h4 : ∀ a, (∑ c, ∑ d, if a = c then S.wilsonLine q b a * S.wilsonLine p c d *
        (S.jwCreation τ y b * S.jwAnnihilation τ y d) else 0) =
          ∑ d, S.wilsonLine q b a * S.wilsonLine p a d *
            (S.jwCreation τ y b * S.jwAnnihilation τ y d) := fun a ↦ by
      rw [Finset.sum_comm]
      simp
    simp only [h4]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · have h3 : ∀ c a, ∑ b, S.wilsonLine p c b * S.wilsonLine q b a = if c = a then 1 else 0 :=
      fun c a ↦ by rw [← Matrix.mul_apply, hpq, Matrix.one_apply]
    rw [jwNumber, Finset.sum_comm]
    have h4 : ∀ a b, (∑ c, ∑ d, if d = b then S.wilsonLine p c d * S.wilsonLine q b a *
        (S.jwCreation τ x c * S.jwAnnihilation τ x a) else 0) =
          ∑ c, S.wilsonLine p c b * S.wilsonLine q b a *
            (S.jwCreation τ x c * S.jwAnnihilation τ x a) := fun a b ↦ by simp
    simp only [h4]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

end GaugeSystem

end LGT

end
