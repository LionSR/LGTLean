/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Net.AdjointPair

/-!
# The adjoint of a Wilson loop is the Wilson loop of the reversed path

On a space with a basis `b`, let `⟨u, v⟩` be the inner product for which `b` is orthonormal
(`ManyBody.basisInner`, `ManyBody.IsAdjointPair`). If on every link the reverse link variable is
the adjoint of the link variable, `U'_{ij} = (U_{ji})†`, the Wilson loop of the reversed path is
the adjoint of the Wilson loop. So a magnetic term `β (Tr W(p) + Tr W(p)†)` with a real coupling
is the sum of the Wilson
loops of the two orientations of `p`, and its matrix in the product basis is Hermitian.

Source: the Kogut–Susskind magnetic term `Tr(U U U† U†) + h.c.`, arXiv:1503.02312v2, `KS_Ham`.

## Main results

* `LGT.GaugeSystem.isAdjointPair_wilsonLoop` — `Tr W(p⁻¹) = (Tr W(p))†`.
* `LGT.Lattice.Path.length_reverse`, `LGT.Lattice.Path.links_reverse` — the reversed path has the
  same length and the same links.
-/

open ManyBody
open scoped TensorProduct

noncomputable section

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
