/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Net.Adjoint

/-!
# The adjoint of a Wilson loop is the Wilson loop of the reversed path

On a space with a basis `b`, let `⟨u, v⟩` be the inner product for which `b` is orthonormal
(`ManyBody.basisInner`, `ManyBody.IsAdjoint`). If on every link the reverse link variable is
the adjoint of the link variable, `U'_{ij} = (U_{ji})†`, the Wilson loop of the reversed path is
the adjoint of the Wilson loop. So a magnetic term `β (Tr W(p) + Tr W(p)†)` with a real coupling
is the sum of the Wilson
loops of the two orientations of `p`, and its matrix in the product basis is Hermitian.

Source: the Kogut–Susskind magnetic term `Tr(U U U† U†) + h.c.`, arXiv:1503.02312v2, `eq:KS_Ham`.

## Main results

* `LGT.GaugeSystem.isAdjoint_wilsonLoop` — `Tr W(p⁻¹) = (Tr W(p))†`.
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

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- An operator that commutes with the link variables of a path commutes with its Wilson line. -/
theorem commute_wilsonLine_of_links {X : 𝒜} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, ∀ a b, Commute X (S.U e a b) ∧ Commute X (S.Urev e a b)) →
    ∀ i j, Commute X (S.wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Commute.one_right X
    · exact Commute.zero_right X
  | _, _, .forward e p, h, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (h e (Finset.mem_insert_self _ _) i k).1.mul_right
        (commute_wilsonLine_of_links p (fun e' he' ↦ h e' (Finset.mem_insert_of_mem he')) k j)
  | _, _, .backward e p, h, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (h e (Finset.mem_insert_self _ _) i k).2.mul_right
        (commute_wilsonLine_of_links p (fun e' he' ↦ h e' (Finset.mem_insert_of_mem he')) k j)

end GaugeSystem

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
  rw [linkEmb_productBasis, Finsupp.sum, map_sum, _root_.sum_apply]
  simp only [map_smul, _root_.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  have hiff : ∀ k, (m', y') = (m, Function.update y e k) ↔
      (m = m' ∧ ∀ e' ≠ e, y e' = y' e') ∧ k = y' e := by
    intro k
    rw [eq_comm, Prod.mk.injEq, Function.update_eq_iff]
    tauto
  simp only [Finsupp.single_apply, hiff]
  split_ifs with h
  · simp only [eq_true h, true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' _ (y' e)]
    split_ifs with h'
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h').symm
  · simp [h]

theorem isAdjoint_linkEmb {e : E} {K K' : Module.End ℂ (ML e)}
    (h : IsAdjoint (bL e) K K') :
    IsAdjoint (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).linkEmb e K)
      ((GaugeSystem.tensor Λ link matter).linkEmb e K') := by
  classical
  rw [isAdjoint_iff] at h ⊢
  rintro ⟨m, y⟩ ⟨m', y'⟩
  rw [repr_linkEmb_productBasis, repr_linkEmb_productBasis, apply_ite star, star_zero, h]
  exact if_congr (and_congr eq_comm (forall₂_congr fun _ _ ↦ eq_comm)) rfl rfl

variable (h : ∀ e a a', IsAdjoint (bL e) ((link e).U a a') ((link e).Urev a' a))
  (h' : ∀ e a a', IsAdjoint (bL e) ((link e).Urev a a') ((link e).U a' a))

include h h'

/-- **The Wilson line of the reversed path is the adjoint of the Wilson line**, entry by entry:
`W(p⁻¹)_{ji} = (W(p)_{ij})†`. -/
theorem isAdjoint_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    IsAdjoint (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLine p i j)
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
      (isAdjoint_linkEmb (Λ := Λ) (bM := bM) (link := link) (matter := matter) (h e i a))
      (isAdjoint_wilsonLine p a j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, wilsonLine_reverse_backward, Matrix.mul_apply, Matrix.mul_apply]
    refine .sum _ fun a _ ↦ ?_
    exact .mul
      (isAdjoint_linkEmb (Λ := Λ) (bM := bM) (link := link) (matter := matter) (h' e i a))
      (isAdjoint_wilsonLine p a j)

/-- **The Wilson loop of the reversed path is the adjoint of the Wilson loop.** -/
theorem isAdjoint_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsAdjoint (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLoop p)
      ((GaugeSystem.tensor Λ link matter).wilsonLoop p.reverse) :=
  .sum _ fun i _ ↦ isAdjoint_wilsonLine h h' p i i

end GaugeSystem

end LGT

end

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq E]

/-- Path connectedness using only the indicated links. -/
def Linked (Λ : Lattice V E) (T : Finset E) (x y : V) : Prop :=
  ∃ p : Λ.Path x y, p.links ⊆ T

namespace Linked

variable {Λ : Lattice V E} {T U : Finset E} {x y z : V}

theorem refl (Λ : Lattice V E) (T : Finset E) (x : V) : Λ.Linked T x x :=
  ⟨.nil _, Finset.empty_subset _⟩

theorem symm (h : Λ.Linked T x y) : Λ.Linked T y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rwa [Path.links_reverse]⟩

theorem trans (h : Λ.Linked T x y) (g : Λ.Linked T y z) : Λ.Linked T x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨p.append q, by rw [Path.links_append]; exact Finset.union_subset hp hq⟩

theorem mono (h : Λ.Linked T x y) (ht : T ⊆ U) : Λ.Linked U x y :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans ht⟩

theorem single (Λ : Lattice V E) {e : E} (he : e ∈ T) : Λ.Linked T (Λ.src e) (Λ.dst e) :=
  ⟨.forward e (.nil _), Finset.singleton_subset_iff.mpr he⟩

end Linked

end LGT.Lattice
