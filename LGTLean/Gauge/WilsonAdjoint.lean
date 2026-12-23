/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Net.BasisInner

/-!
# The adjoint of a Wilson loop is the Wilson loop of the reversed path

On a space with a basis `b`, let `⟨u, v⟩` be the inner product for which `b` is orthonormal
(`ManyBody.basisInner`). If on every link the reverse link variable is the adjoint of the link
variable, `U'_{ij} = (U_{ji})†`, the Wilson loop of the reversed path is the adjoint of the Wilson
loop. So a magnetic term `β (Tr W(p) + Tr W(p)†)` with a real coupling is the sum of the Wilson
loops of the two orientations of `p`, and its matrix in the product basis is Hermitian.

Source: the Kogut–Susskind magnetic term `Tr(U U U† U†) + h.c.`, arXiv:1503.02312v2, `KS_Ham`.

## Main definitions

* `ManyBody.IsAdjointPair` — two operators adjoint to each other for `ManyBody.basisInner b`.

## Main results

* `LGT.GaugeSystem.isAdjointPair_wilsonLoop` — `Tr W(p⁻¹) = (Tr W(p))†`.
* `LGT.Lattice.Path.length_reverse`, `LGT.Lattice.Path.links_reverse` — the reversed path has the
  same length and the same links.
-/

open ManyBody
open scoped TensorProduct

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Two operators adjoint to each other for the inner product with orthonormal basis `b`. -/
def IsAdjointPair (b : Module.Basis κ ℂ M) (A A' : Module.End ℂ M) : Prop :=
  ∀ u v, basisInner b (A u) v = basisInner b u (A' v)

variable {b : Module.Basis κ ℂ M} {A A' B B' : Module.End ℂ M}

theorem star_basisInner (u v : M) : star (basisInner b u v) = basisInner b v u := by
  classical
  rw [basisInner_eq_sum b (Finset.subset_union_left (s₂ := (b.repr v).support)),
    basisInner_eq_sum b (Finset.subset_union_right (s₁ := (b.repr u).support)), star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star, mul_comm]

theorem basisInner_basis_left (k : κ) (v : M) : basisInner b (b k) v = b.repr v k := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp)]
  simp

/-- Two operators are adjoint exactly when their matrices are conjugate transposes. -/
theorem isAdjointPair_iff :
    IsAdjointPair b A A' ↔ ∀ k l, star (b.repr (A (b k)) l) = b.repr (A' (b l)) k := by
  constructor
  · intro h k l
    rw [← basisInner_basis_left, star_basisInner, h, basisInner_basis_left]
  · intro h u v
    have h1 : (basisInner b).comp A = (basisInner b).compl₂ A' := by
      refine b.ext fun k ↦ b.ext fun l ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
      rw [basisInner_basis_left, ← h, ← star_basisInner, basisInner_basis_left]
    exact LinearMap.congr_fun (LinearMap.congr_fun h1 u) v

namespace IsAdjointPair

theorem mul (hA : IsAdjointPair b A A') (hB : IsAdjointPair b B B') :
    IsAdjointPair b (A * B) (B' * A') := fun u v ↦ by
  rw [Module.End.mul_apply, Module.End.mul_apply, hA, hB]

theorem symm (hA : IsAdjointPair b A A') : IsAdjointPair b A' A := fun u v ↦ by
  rw [← star_basisInner, ← hA, star_basisInner]

theorem one : IsAdjointPair b (1 : Module.End ℂ M) 1 := fun _ _ ↦ rfl

theorem zero : IsAdjointPair b (0 : Module.End ℂ M) 0 := fun u v ↦ by simp

theorem sum {ι : Type*} (s : Finset ι) {A A' : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, IsAdjointPair b (A i) (A' i)) :
    IsAdjointPair b (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := fun u v ↦ by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi u v

end IsAdjointPair

end ManyBody

namespace LGT

variable {V E : Type*} {Λ : Lattice V E}

namespace Lattice.Path

theorem length_reverse : ∀ {x y : V} (p : Λ.Path x y), p.reverse.length = p.length
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by simp [reverse, length_append, length, length_reverse p]
  | _, _, .backward e p => by simp [reverse, length_append, length, length_reverse p]

variable [DecidableEq E]

theorem links_reverse : ∀ {x y : V} (p : Λ.Path x y), p.reverse.links = p.links
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    ext
    simp [reverse, links_append, links, links_reverse p]
  | _, _, .backward e p => by
    ext
    simp [reverse, links_append, links, links_reverse p]

end Lattice.Path

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [DecidableEq V] [DecidableEq E] [Finite V] [Finite E]
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)]
  [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} {κL : E → Type*} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)} {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- The matrix of an operator of one link in the product basis. -/
theorem repr_linkEmb_productBasis (e : E) (K : Module.End ℂ (ML e)) (m m' : ∀ v, κM v)
    (y y' : ∀ e, κL e) [Decidable (m = m' ∧ ∀ e' ≠ e, y e' = y' e')] :
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).linkEmb e K
      (productBasis bM bL (m, y))) (m', y') =
      if m = m' ∧ ∀ e' ≠ e, y e' = y' e' then (bL e).repr (K (bL e (y e))) (y' e) else 0 := by
  classical
  rw [linkEmb_productBasis, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  have hiff : ∀ k, (m, Function.update y e k) = (m', y') ↔
      (m = m' ∧ ∀ e' ≠ e, y e' = y' e') ∧ k = y' e := by
    intro k
    rw [Prod.mk.injEq, Function.update_eq_iff]
    tauto
  simp only [Finsupp.single_apply, hiff]
  split_ifs with h
  · simp only [eq_true h, true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' _ (y' e)]
    split_ifs with h'
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h').symm
  · simp [h]

theorem isAdjointPair_linkEmb {e : E} {K K' : Module.End ℂ (ML e)}
    (h : IsAdjointPair (bL e) K K') :
    IsAdjointPair (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).linkEmb e K)
      ((GaugeSystem.tensor Λ link matter).linkEmb e K') := by
  classical
  rw [isAdjointPair_iff] at h ⊢
  rintro ⟨m, y⟩ ⟨m', y'⟩
  rw [repr_linkEmb_productBasis, repr_linkEmb_productBasis, apply_ite star, star_zero, h]
  exact if_congr (and_congr eq_comm (forall₂_congr fun _ _ ↦ eq_comm)) rfl rfl

variable (h : ∀ e a a', IsAdjointPair (bL e) ((link e).U a a') ((link e).Urev a' a))
  (h' : ∀ e a a', IsAdjointPair (bL e) ((link e).Urev a a') ((link e).U a' a))

include h h'

/-- **The Wilson line of the reversed path is the adjoint of the Wilson line**, entry by entry:
`W(p⁻¹)_{ji} = (W(p)_{ij})†`. -/
theorem isAdjointPair_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    IsAdjointPair (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLine p i j)
      ((GaugeSystem.tensor Λ link matter).wilsonLine p.reverse j i)
  | _, _, .nil _, i, j => by
    rw [Lattice.Path.reverse_nil, wilsonLine_nil]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact .one
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
      exact .zero
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, wilsonLine_reverse_forward, Matrix.mul_apply, Matrix.mul_apply]
    refine .sum _ fun a _ ↦ ?_
    exact .mul
      (isAdjointPair_linkEmb (Λ := Λ) (bM := bM) (link := link) (matter := matter) (h e i a))
      (isAdjointPair_wilsonLine p a j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, wilsonLine_reverse_backward, Matrix.mul_apply, Matrix.mul_apply]
    refine .sum _ fun a _ ↦ ?_
    exact .mul
      (isAdjointPair_linkEmb (Λ := Λ) (bM := bM) (link := link) (matter := matter) (h' e i a))
      (isAdjointPair_wilsonLine p a j)

/-- **The Wilson loop of the reversed path is the adjoint of the Wilson loop.** -/
theorem isAdjointPair_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsAdjointPair (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLoop p)
      ((GaugeSystem.tensor Λ link matter).wilsonLoop p.reverse) :=
  .sum _ fun i _ ↦ isAdjointPair_wilsonLine h h' p i i

end GaugeSystem

end LGT

end
