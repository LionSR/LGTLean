/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Moments
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Real Fourier amplitudes of Ising wave functions

We use the unnormalized transform with the product characters of
LGT.Ising. With this choice the amplitude at zero is simply the sum
of the components of the wave function.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv)

variable {J : Type} [Fintype J] [DecidableEq J]

local notation "𝕁" => J → ZMod 2
local notation "𝕌" => J → Multiplicative (ZMod 2)

/-- The spin-product amplitudes in the character basis. -/
def amplitude : (𝕌 → ℝ) →ₗ[ℝ] (𝕁 → ℝ) where
  toFun f u := ∑ U, chi u (signEquiv ∘ U) * f U
  map_add' f g := by
    funext u
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' s f := by
    funext u
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem amplitude_apply (f : 𝕌 → ℝ) (u : 𝕁) :
    amplitude f u = ∑ U, chi u (signEquiv ∘ U) * f U := rfl

theorem amplitude_zero (f : 𝕌 → ℝ) : amplitude f 0 = ∑ U, f U := by
  simp [amplitude_apply]

private theorem mask_orthogonal (u v : 𝕁) :
    (∑ U : 𝕌, chi u (signEquiv ∘ U) * chi v (signEquiv ∘ U)) =
      if u = v then (Fintype.card (J → ℤˣ) : ℝ) else 0 := by
  let e : (𝕌) ≃ (J → ℤˣ) := Equiv.piCongrRight fun _ ↦ signEquiv
  simp only [← chi_add]
  exact (Equiv.sum_comp e (chi (u+v))).trans (by simp only [sum_chi,add_eq_zero_iff])

omit [DecidableEq J] in
private theorem chi_swap (u v : 𝕁) :
    chi u (signEquiv ∘ Multiplicative.ofAdd ∘ v) =
    chi v (signEquiv ∘ Multiplicative.ofAdd ∘ u) := by
  refine prod_congr rfl fun j _ ↦ ?_
  rcases Hypercube.zmod_two_eq_zero_or_one (u j) with h | h <;> rcases
    Hypercube.zmod_two_eq_zero_or_one (v j) with g | g <;>
    simp [Function.comp_apply,h,g,signEquiv]

private theorem spin_orthogonal (U V : 𝕌) :
    (∑ u : 𝕁, chi u (signEquiv ∘ U) * chi u (signEquiv ∘ V)) =
      if U = V then (Fintype.card (J → ℤˣ) : ℝ) else 0 := by
  let e : (𝕁) ≃ (𝕌) := Equiv.piCongrRight fun _ ↦ Multiplicative.ofAdd
  obtain ⟨u,rfl⟩ := e.surjective U
  obtain ⟨v,rfl⟩ := e.surjective V
  simp only [e.injective.eq_iff]
  rw [← mask_orthogonal,← Equiv.sum_comp e]
  refine sum_congr rfl fun w _ ↦ ?_
  exact congrArg₂ (· * ·) (chi_swap w u) (chi_swap w v)

theorem amplitude_dot (f g : 𝕌 → ℝ) :
    amplitude f ⬝ᵥ amplitude g = (Fintype.card (J → ℤˣ) : ℝ) * (f ⬝ᵥ g) := by
  rw [dotProduct,dotProduct]
  simp only [amplitude_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [sum_comm]
  have hc (V : 𝕌) : (∑ u, chi u (signEquiv ∘ V) * f V * (chi u (signEquiv ∘ U) * g U)) =
      (if V = U then (Fintype.card (J → ℤˣ) : ℝ) else 0) * (f V*g U) := by
    rw [← spin_orthogonal,sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _
  simp [hc]

theorem amplitude_inverse (h : 𝕁 → ℝ) :
    amplitude (fun U : 𝕌 ↦ ∑ v, chi v (signEquiv ∘ U) * h v /
      (Fintype.card (J → ℤˣ) : ℝ)) = h := by
  let c := (Fintype.card (J → ℤˣ) : ℝ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let f (U : 𝕌) := ∑ v, chi v (signEquiv ∘ U) * h v / c
  change amplitude f = h
  funext u
  rw [amplitude_apply]
  unfold f
  simp only [mul_sum]
  rw [sum_comm]
  have hd (v : 𝕁) :
      (∑ U : 𝕌, chi u (signEquiv ∘ U) * (chi v (signEquiv ∘ U) * h v / c)) =
        (if u = v then c else 0) * h v / c := by
    simp only [← mul_div_assoc,← sum_div,← mul_assoc,← sum_mul,mask_orthogonal,c]
  simp only [hd,← sum_div,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact mul_div_cancel_left₀ _ hc

theorem amplitude_surjective : Function.Surjective (amplitude (J := J)) :=
  fun h ↦ ⟨_,amplitude_inverse h⟩

theorem amplitude_injective : Function.Injective (amplitude (J := J)) := by
  intro f g heq
  have hc := amplitude_dot (f-g) (f-g)
  rw [map_sub,heq,sub_self,zero_dotProduct] at hc
  have hp : (Fintype.card (J → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left hp))

end LGT.Ising.Boundary
