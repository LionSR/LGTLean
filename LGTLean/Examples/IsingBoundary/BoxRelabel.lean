/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Slab

/-!
# Translations and reflections of Ising correlations on a torus

Consider zero-field Ising models with weight `∏_e (1 + t_e σ_{src e} σ_{dst e})`, first on a general
finite graph and then on the torus `Box M = ∏_i ℤ/M_i`, whose bond `(v, i)` joins `v` to `v + e_i`;
the bond parameters `t` may depend on the bond. If a permutation of the vertices maps each bond to a
bond, possibly with exchanged ends, then the two-point functions for `t` and for the transported
parameters agree at corresponding pairs of points. A reflection of a coordinate reverses the bonds
of its direction, so the bond starting at `v` is mapped to the bond that starts one step below the
image of `v`.

## Main definitions

* `LGT.Ising.Boundary.boxReflection`: the reflection `x_i ↦ c − x_i` of one coordinate.

## Main results

* `LGT.Ising.Boundary.relabel_pair`: two-point functions under an isomorphism of graphs.
* `LGT.Ising.Boundary.translate_box`, `LGT.Ising.Boundary.reflect_box`: the cases of translations
  and reflections of a torus.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

section Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {src dst : E → V}

/-- Let the permutations `p` of the vertices and `q` of the edges map the ends of `e` to the ends of
`q e`, in one of the two orders. Then the two-point function at `x, y` with parameters `t ∘ q`
equals the one at `p x, p y` with parameters `t`. -/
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

/-- Let `p` be a permutation of the torus that maps a step in direction `i` to a step in direction
`i`, reversed for the directions with `r i`. Then the two-point function with parameters `t` at
`p x, p y` is the one at `x, y` with the parameters transported by `p`. -/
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

/-- The two-point function with parameters `t` at `x + u, y + u` is the one at `x, y` with the
parameters translated by `u`. -/
theorem translate_box (t : Box M × ι → ℝ) (u x y : Box M) :
    mean (bsrc _) (bdst _) (fun e ↦ t (e.1 + u, e.2)) (fun σ ↦ spin {x} σ * spin {y} σ) =
    mean (bsrc _) (bdst _) t (fun σ ↦ spin {x + u} σ * spin {y + u} σ) := by
  exact relabel_box (Equiv.addRight u) (fun _ ↦ False)
    (fun v i ↦ add_right_comm v _ _) t x y

/-- The reflection `x_i ↦ c − x_i` of the coordinate `i`, as a permutation of the torus. The other
coordinates are unchanged. -/
def boxReflection (i : ι) (c : ZMod (M i)) : Equiv.Perm (Box M) where
  toFun x := Function.update x i (c - x i)
  invFun x := Function.update x i (c - x i)
  left_inv x := by simp
  right_inv x := by simp

/-- The two-point function with parameters `t` at the reflected points is the one at `x, y` with the
reflected parameters. The bonds in the reflected direction start one step below the image of their
starting point. -/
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
