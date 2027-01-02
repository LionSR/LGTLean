/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairOrbits

/-!
# Permutations acting on directed edges with coloured vertices

Let `I` be a linearly ordered set. The elements of `ManyBody.ArrowPair I` are the directed edges of
the complete graph on `I`; the initial and the end point of `p` are `ManyBody.ArrowPair.src p` and
`ManyBody.ArrowPair.dst p`. A permutation `σ` of `I` acts on them by `(x, y) ↦ (σ x, σ y)`
(`ManyBody.ArrowPair.relabel`). Let `f : I → C` be any colouring of the vertices. Two directed edges
whose initial points have the same colour and whose end points have the same colour are related by a
permutation that preserves all colours.

## Main definitions

* `ManyBody.ArrowPair.colors f p`: the colours of the initial and the end point of `p`.
* `ManyBody.IsColoredPairMatrix A f`: the matrix `A` on the directed edges is invariant under all
  permutations of `I` that preserve the colouring `f`.

## Main results

* `ManyBody.ArrowPair.exists_relabel`: the transitivity of the action on the edges with given
  colours.
* `ManyBody.IsColoredPairMatrix.refine`: invariance passes to finer colourings.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I]

namespace ArrowPair

/-- The directed edge from `x` to `y`, for `x ≠ y`. -/
def directed (x y : I) (h : x ≠ y) : ArrowPair I :=
  if e : x < y then (⟨(x, y), e⟩, false)
  else (⟨(y, x), lt_of_le_of_ne (not_lt.mp e) h.symm⟩, true)

@[simp] theorem src_directed (x y : I) (h : x ≠ y) : src (directed x y h) = x := by
  unfold directed
  split <;> rfl

@[simp] theorem dst_directed (x y : I) (h : x ≠ y) : dst (directed x y h) = y := by
  unfold directed
  split <;> rfl

/-- The action of a permutation `σ` of the vertices on the directed edges: the edge from `x` to `y`
goes to the edge from `σ x` to `σ y`. -/
def relabel (σ : Equiv.Perm I) : Equiv.Perm (ArrowPair I) where
  toFun p := directed (σ (src p)) (σ (dst p)) (σ.injective.ne (src_ne_dst p))
  invFun p := directed (σ.symm (src p)) (σ.symm (dst p)) (σ.symm.injective.ne (src_ne_dst p))
  left_inv p := by apply ext <;> simp
  right_inv p := by apply ext <;> simp

@[simp] theorem src_relabel (σ : Equiv.Perm I) (p : ArrowPair I) :
    src (relabel σ p) = σ (src p) := src_directed _ _ (σ.injective.ne (src_ne_dst p))

@[simp] theorem dst_relabel (σ : Equiv.Perm I) (p : ArrowPair I) :
    dst (relabel σ p) = σ (dst p) := dst_directed _ _ (σ.injective.ne (src_ne_dst p))

/-- The colours of the initial point and of the end point of a directed edge. -/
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

/-- If the initial points of `p` and `q` have the same colour and so have their end points, then a
permutation of the vertices that preserves all colours maps `p` to `q`. The colours of the two ends
may be equal. -/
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

/-- The matrix `A` on the directed edges is invariant under every permutation `σ` of the vertices
that preserves the colouring `f`: `A (σ p) (σ q) = A p q`. -/
def IsColoredPairMatrix {K : Type*} (A : Matrix (ArrowPair I) (ArrowPair I) K)
    (f : I → C) : Prop :=
  ∀ σ : Equiv.Perm I, (∀ i, f (σ i) = f i) → ∀ p q, A (relabel σ p) (relabel σ q) = A p q

/-- If `A` is invariant for the colouring `f`, it is invariant for every finer colouring `g`. -/
theorem IsColoredPairMatrix.refine {K C' : Type*} {A : Matrix (ArrowPair I) (ArrowPair I) K}
    {f : I → C} (h : IsColoredPairMatrix A f) (g : I → C')
    (hg : ∀ i j, g i = g j → f i = f j) : IsColoredPairMatrix A g :=
  fun σ hs ↦ h σ (fun i ↦ hg _ _ (hs i))

end ManyBody

end
