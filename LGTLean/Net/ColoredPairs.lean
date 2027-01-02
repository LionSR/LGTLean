/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairOrbits

/-!
# Symmetries of directed pairs with coloured endpoints

The colour is an arbitrary vertex label. Permutations preserving
colours act transitively on the directed pairs of each ordered pair
of colours. This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I]

namespace ArrowPair

/-- Order the two endpoints, remembering the direction. -/
def directed (x y : I) (h : x ≠ y) : ArrowPair I :=
  if e : x < y then (⟨(x, y), e⟩, false)
  else (⟨(y, x), lt_of_le_of_ne (not_lt.mp e) h.symm⟩, true)

@[simp] theorem src_directed (x y : I) (h : x ≠ y) : src (directed x y h) = x := by
  unfold directed
  split <;> rfl

@[simp] theorem dst_directed (x y : I) (h : x ≠ y) : dst (directed x y h) = y := by
  unfold directed
  split <;> rfl

/-- Permute endpoints, keeping the order of traversal. -/
def relabel (σ : Equiv.Perm I) : Equiv.Perm (ArrowPair I) where
  toFun p := directed (σ (src p)) (σ (dst p)) (σ.injective.ne (src_ne_dst p))
  invFun p := directed (σ.symm (src p)) (σ.symm (dst p)) (σ.symm.injective.ne (src_ne_dst p))
  left_inv p := by apply ext <;> simp
  right_inv p := by apply ext <;> simp

@[simp] theorem src_relabel (σ : Equiv.Perm I) (p : ArrowPair I) :
    src (relabel σ p) = σ (src p) := src_directed _ _ (σ.injective.ne (src_ne_dst p))

@[simp] theorem dst_relabel (σ : Equiv.Perm I) (p : ArrowPair I) :
    dst (relabel σ p) = σ (dst p) := dst_directed _ _ (σ.injective.ne (src_ne_dst p))

/-- Ordered vertex colours at the two ends. -/
def colors (f : I → C) (p : ArrowPair I) : C × C := (f (src p), f (dst p))

theorem colors_relabel {f : I → C} {σ : Equiv.Perm I} (h : ∀ x, f (σ x) = f x)
    (p : ArrowPair I) : colors f (relabel σ p) = colors f p := by simp [colors, h]

private theorem swap_color {f : I → C} {x y : I} (h : f x = f y) (i : I) :
    f (Equiv.swap x y i) = f i := by
  by_cases h1 : i = x
  · simp [h1, h]
  by_cases h2 : i = y
  · simp [h2, h]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Same colour data imply equivalence, even if an endpoint colour repeats. -/
theorem exists_relabel {f : I → C} {p q : ArrowPair I} (h : colors f p = colors f q) :
    ∃ σ : Equiv.Perm I, (∀ x, f (σ x) = f x) ∧ relabel σ p = q := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  let σ := Equiv.swap (src p) (src q)
  have hs : σ (src p) = src q := Equiv.swap_apply_left _ _
  have ht : src q ≠ σ (dst p) := by rw [← hs]; exact σ.injective.ne (src_ne_dst p)
  have hu : f (σ (dst p)) = f (dst q) := (swap_color h₁ _).trans h₂
  refine ⟨σ.trans (Equiv.swap (σ (dst p)) (dst q)),
    fun i ↦ (swap_color hu (σ i)).trans (swap_color h₁ i), ?_⟩
  exact ext (by rw [src_relabel, Equiv.trans_apply, hs,
    Equiv.swap_apply_of_ne_of_ne ht (src_ne_dst q)])
    (by rw [dst_relabel, Equiv.trans_apply, Equiv.swap_apply_left])

end ArrowPair

open ArrowPair

/-- A matrix on directed pairs invariant under relabelling vertices
within each colour. -/
def IsColoredPairMatrix {K : Type*} (A : Matrix (ArrowPair I) (ArrowPair I) K)
    (f : I → C) : Prop :=
  ∀ σ : Equiv.Perm I, (∀ i, f (σ i) = f i) → ∀ p q, A (relabel σ p) (relabel σ q) = A p q

theorem IsColoredPairMatrix.refine {K C' : Type*} {A : Matrix (ArrowPair I) (ArrowPair I) K}
    {f : I → C} (h : IsColoredPairMatrix A f) (g : I → C')
    (hg : ∀ i j, g i = g j → f i = f j) : IsColoredPairMatrix A g :=
  fun σ hs ↦ h σ (fun i ↦ hg _ _ (hs i))

end ManyBody

end
