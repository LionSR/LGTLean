/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Folding
import LGTLean.Net.KernelReflection

/-!
# Reflection of an arbitrary product of finite spin spaces

The reflected states preserve every one-site flip expectation and
every diagonal bond expectation on the half which was copied. At
the cut the sum of their quadratic bond costs is at most twice the
original cost, even when the latter uses a shifted difference.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

/-- Expectation of a single-site change in a real wave function. -/
def flipScore (k : S → S) (ψ : (V → S) → ℝ) (v : V) :=
  ∑ x, ψ x * ψ (Function.update x v (k (x v)))

/-- The expected squared difference across a bond with a shift t. -/
def bondCost (s : S → ℝ) (ψ : (V → S) → ℝ) (v w : V) (t : ℝ) :=
  ∑ x, ψ x ^ 2 * (s (x v) - s (x w) - t) ^ 2

theorem bondCost_swap (s : S → ℝ) (ψ : (V → S) → ℝ) (v w : V) (t : ℝ) :
    bondCost s ψ w v (-t) = bondCost s ψ v w t :=
  sum_congr rfl fun _ _ ↦ by ring

/-- Two states obtained by reflecting one half of ψ and then the other. -/
structure ReflectedStates (R : Equiv.Perm V) (H : V → Prop) (ψ P Q : (V → S) → ℝ) :
    Prop where
  left_norm : ∑ x, P x ^ 2 = ∑ x, ψ x ^ 2
  right_norm : ∑ x, Q x ^ 2 = ∑ x, ψ x ^ 2
  left_symm (x) : P (x ∘ R) = P x
  right_symm (x) : Q (x ∘ R) = Q x
  left_flip (k : S → S) (v : V) : H v → flipScore k P v = flipScore k ψ v
  right_flip (k : S → S) (v : V) : ¬ H v → flipScore k Q v = flipScore k ψ v
  left_bond (s : S → ℝ) (v w : V) (t : ℝ) :
    H v → H w → bondCost s P v w t = bondCost s ψ v w t
  right_bond (s : S → ℝ) (v w : V) (t : ℝ) :
    ¬ H v → ¬ H w → bondCost s Q v w t = bondCost s ψ v w t
  cross (s : S → ℝ) (v : V) (t : ℝ) :
    bondCost s P v (R v) 0 + bondCost s Q v (R v) 0 ≤ 2 * bondCost s ψ v (R v) t

variable {R : Equiv.Perm V} {H : V → Prop}
  (hR : ∀ v, R (R v) = v) (hH : ∀ v, H (R v) ↔ ¬ H v)

omit [Fintype V] [DecidableEq V] [Fintype S] in
private def joinHalves [DecidablePred H] :
    (({v // H v} → S) × ({v // H v} → S)) ≃ (V → S) where
  toFun z v := if h : H v then z.1 ⟨v, h⟩ else z.2 ⟨R v, (hH v).mpr h⟩
  invFun x := (fun v ↦ x v.val, fun v ↦ x (R v.val))
  left_inv := by
    rintro ⟨x, y⟩
    ext v
    · exact dite_eq_left v.property
    · have h : ¬ H (R v.val) := fun h ↦ (hH _).mp h v.property
      dsimp only
      rw [dite_eq_right h]
      congr 1
      exact Subtype.ext (hR _)
  right_inv := by
    intro x
    funext v
    dsimp only
    split
    · rfl
    · rw [hR]

include hR hH in
theorem exists_reflectedStates (ψ : (V → S) → ℝ) :
    ∃ P Q, ReflectedStates R H ψ P Q := by
  classical
  let X := {v // H v} → S
  let J : X × X ≃ (V → S) := joinHalves hR hH
  let M (x y : X) := ψ (J (x, y))
  obtain ⟨A, B, h⟩ := exists_reflectedPair M
  let P (z) := A (J.symm z).1 (J.symm z).2
  let Q (z) := B (J.symm z).1 (J.symm z).2
  have hp (x y) : P (J (x, y)) = A x y := by simp [P]
  have hq (x y) : Q (J (x, y)) = B x y := by simp [Q]
  have hm (x y) : ψ (J (x, y)) = M x y := rfl
  have hj (x y : X) (v : V) (hv : H v) : J (x, y) v = x ⟨v, hv⟩ := dite_eq_left hv
  have hj' (x y : X) (v : V) (hv : ¬ H v) :
      J (x, y) v = y ⟨R v, (hH _).mpr hv⟩ := dite_eq_right hv
  have hs (x y : X) (v : V) (hv : H v) : J (x, y) (R v) = y ⟨v, hv⟩ := by
    rw [hj' _ _ _ (fun h ↦ (hH _).mp h hv)]
    exact congrArg y (Subtype.ext (hR _))
  have hl (x) : ∑ y, A x y ^ 2 = ∑ y, M x y ^ 2 := by simpa [sq] using h.left x x
  have hr (y) : ∑ x, B x y ^ 2 = ∑ x, M x y ^ 2 := by
    rw [sum_congr rfl fun x _ ↦ congrArg (· ^ 2) (h.right_symm x y)]
    simpa [sq] using h.right y y
  have hswap (z : V → S) : J.symm (z ∘ R) = Prod.swap (J.symm z) := by
    apply Prod.ext
    · rfl
    funext v
    exact congrArg z (hR _)
  have hc (s : S → ℝ) (v : V) (hv : H v) (t : ℝ) :
      bondCost s P v (R v) 0 + bondCost s Q v (R v) 0 ≤ 2 * bondCost s ψ v (R v) t := by
    unfold bondCost
    rw [← J.sum_comp, ← J.sum_comp, ← J.sum_comp]
    simp only [Fintype.sum_prod_type, hp, hq, hm, hj _ _ _ hv, hs _ _ _ hv, sub_zero]
    exact h.bond (fun x ↦ s (x ⟨v, hv⟩)) t
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← J.sum_comp, ← J.sum_comp (fun z ↦ ψ z ^ 2)]
    simp only [Fintype.sum_prod_type, hp, hm, hl]
  · rw [← J.sum_comp, ← J.sum_comp (fun z ↦ ψ z ^ 2)]
    simp only [Fintype.sum_prod_type, hq, hm]
    rw [sum_comm, sum_comm (f := fun x y ↦ M x y ^ 2)]
    simp_rw [hr]
  · intro z
    unfold P
    rw [hswap]
    exact h.left_symm _ _
  · intro z
    unfold Q
    rw [hswap]
    exact h.right_symm _ _
  · intro k v hv
    let u : {v // H v} := ⟨v, hv⟩
    have hu (x y : X) : Function.update (J (x, y)) v (k (J (x, y) v)) =
        J (Function.update x u (k (x u)), y) := by
      funext w
      by_cases hw : w = v
      · subst w
        rw [Function.update_self, hj _ _ _ hv, hj _ _ _ hv]
        rw [show (⟨v, hv⟩ : {v // H v}) = u from rfl, Function.update_self]
      rw [Function.update_of_ne hw]
      by_cases hw' : H w
      · rw [hj _ _ _ hw', hj _ _ _ hw', Function.update_of_ne (show (⟨w, hw'⟩ : {v // H v}) ≠ u
          from fun h ↦ hw (congrArg Subtype.val h))]
      rw [hj' _ _ _ hw', hj' _ _ _ hw']
    unfold flipScore
    rw [← J.sum_comp, ← J.sum_comp]
    simp only [Fintype.sum_prod_type, hu, hp, hm]
    exact sum_congr rfl fun x _ ↦ h.left x _
  · intro k v hv
    let u : {v // H v} := ⟨R v, (hH _).mpr hv⟩
    have hu (x y : X) : Function.update (J (x, y)) v (k (J (x, y) v)) =
        J (x, Function.update y u (k (y u))) := by
      funext w
      by_cases hw : w = v
      · subst w
        rw [Function.update_self, hj' _ _ _ hv, hj' _ _ _ hv]
        rw [show (⟨R v, (hH _).mpr hv⟩ : {v // H v}) = u from rfl, Function.update_self]
      rw [Function.update_of_ne hw]
      by_cases hw' : H w
      · rw [hj _ _ _ hw', hj _ _ _ hw']
      rw [hj' _ _ _ hw', hj' _ _ _ hw', Function.update_of_ne
        (show (⟨R w, (hH _).mpr hw'⟩ : {v // H v}) ≠ u
          from fun h ↦ hw (R.injective (congrArg Subtype.val h)))]
    unfold flipScore
    rw [← J.sum_comp, ← J.sum_comp]
    simp only [Fintype.sum_prod_type, hu, hq, hm]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← h.right]
    exact sum_congr rfl fun x _ ↦ by rw [h.right_symm x y, h.right_symm x]
  · intro s v w t hv hw
    unfold bondCost
    rw [← J.sum_comp, ← J.sum_comp]
    simp only [Fintype.sum_prod_type, hp, hm, hj _ _ _ hv, hj _ _ _ hw, ← sum_mul, hl]
  · intro s v w t hv hw
    unfold bondCost
    rw [← J.sum_comp, ← J.sum_comp]
    simp only [Fintype.sum_prod_type, hq, hm, hj' _ _ _ hv, hj' _ _ _ hw]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp only [← sum_mul, hr]
  intro s v t
  by_cases hv : H v
  · exact hc s v hv t
  have h := hc s (R v) ((hH _).mpr hv) (-t)
  rw [hR, bondCost_swap] at h
  simpa only [neg_zero] using (show bondCost s P v (R v) (-0) +
    bondCost s Q v (R v) (-0) ≤ _ by rw [bondCost_swap, bondCost_swap]; exact h)

end LGT.Winding
