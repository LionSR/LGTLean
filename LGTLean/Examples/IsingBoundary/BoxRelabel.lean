/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Slab

/-!
# Translating and reflecting a ferromagnetic box

A change of variables may reverse selected bonds. On those bonds we
use the image of the second endpoint as the new initial vertex. This
permits comparisons at either temporal face of a free box.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

section Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {src dst : E → V}

/-- A spin product is insensitive to an exchange of the two ends of a bond. -/
theorem relabel_pair (p : Equiv.Perm V) (q : Equiv.Perm E)
    (he : ∀ e, (src (q e) = p (src e) ∧ dst (q e) = p (dst e)) ∨
      (src (q e) = p (dst e) ∧ dst (q e) = p (src e))) (t : E → ℝ) (x y : V) :
    mean src dst (t ∘ q) (fun σ ↦ spin {x} σ * spin {y} σ) =
    mean src dst t (fun σ ↦ spin {p x} σ * spin {p y} σ) := by
  let e := Equiv.arrowCongr p.symm (Equiv.refl ℤˣ)
  have he' (σ : V → ℤˣ) (z) : (e σ) z = σ (p z) := rfl
  have hw (σ : V → ℤˣ) : weight src dst (t ∘ q) (e σ) = weight src dst t σ := by
    rw [weight_apply, weight_apply]
    refine Fintype.prod_equiv q _ _ fun i ↦ ?_
    simp only [Function.comp_apply, bond_apply, he']
    rcases he i with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h', mul_comm (Int.cast _ : ℝ)]
  rw [mean_eq, mean_eq, ← Equiv.sum_comp e (weight src dst (t ∘ q)),
    ← Equiv.sum_comp e (fun σ ↦ spin {x} σ * spin {y} σ * weight src dst (t ∘ q) σ)]
  simp only [hw, spin, prod_singleton, he']

end Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]

theorem relabel_box (p : Equiv.Perm (Box M)) (r : ι → Prop) [DecidablePred r]
    (hp : ∀ v i, p (v + Pi.single i 1) = if r i then p v - Pi.single i 1 else p v + Pi.single i 1)
    (t : Box M × ι → ℝ) (x y : Box M) :
    mean (bsrc _) (bdst _)
      (fun e ↦ t ((if r e.2 then p e.1 - Pi.single e.2 1 else p e.1), e.2))
      (fun σ ↦ spin {x} σ * spin {y} σ) =
    mean (bsrc _) (bdst _) t (fun σ ↦ spin {p x} σ * spin {p y} σ) := by
  let q : Equiv.Perm (Box M × ι) :=
    { toFun e := ((if r e.2 then p e.1 - Pi.single e.2 1 else p e.1), e.2)
      invFun e := (p.symm (if r e.2 then e.1 + Pi.single e.2 1 else e.1), e.2)
      left_inv := fun ⟨v, i⟩ ↦ by by_cases h : r i <;> simp [h]
      right_inv := fun ⟨v, i⟩ ↦ by by_cases h : r i <;> simp [h] }
  refine relabel_pair p q ?_ t x y
  rintro ⟨v, i⟩
  by_cases h : r i
  · right
    simp [q, bsrc, bdst, hp, h]
  · left
    simp [q, bsrc, bdst, hp, h]

theorem translate_box (t : Box M × ι → ℝ) (u x y : Box M) :
    mean (bsrc _) (bdst _) (fun e ↦ t (e.1 + u, e.2)) (fun σ ↦ spin {x} σ * spin {y} σ) =
    mean (bsrc _) (bdst _) t (fun σ ↦ spin {x + u} σ * spin {y + u} σ) := by
  exact relabel_box (Equiv.addRight u) (fun _ ↦ False)
    (fun v i ↦ add_right_comm v _ _) t x y

/-- Reflection of a single coordinate about an arbitrary centre or half-centre. -/
def boxReflection (i : ι) (c : ZMod (M i)) : Equiv.Perm (Box M) where
  toFun x := Function.update x i (c - x i)
  invFun x := Function.update x i (c - x i)
  left_inv x := by simp
  right_inv x := by simp

theorem reflect_box (t : Box M × ι → ℝ) (i : ι) (c : ZMod (M i)) (x y : Box M) :
    mean (bsrc _) (bdst _)
      (fun e ↦ t ((if e.2 = i then boxReflection i c e.1 - Pi.single e.2 1
        else boxReflection i c e.1), e.2))
      (fun σ ↦ spin {x} σ * spin {y} σ) =
    mean (bsrc _) (bdst _) t (fun σ ↦
      spin {boxReflection i c x} σ * spin {boxReflection i c y} σ) := by
  refine relabel_box (boxReflection i c) (· = i) ?_ t x y
  intro v j
  funext k
  by_cases h : k = i
  · subst k
    by_cases hj : i = j
    · subst j
      simp [boxReflection, sub_add_eq_sub_sub]
    · simp [boxReflection, hj, Ne.symm hj]
  by_cases hj : j = i
  · subst j
    simp [boxReflection, h]
  · simp [boxReflection, h, hj]

end LGT.Ising.Boundary
