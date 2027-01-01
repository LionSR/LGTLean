/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import LGTLean.Gauge.WilsonAdjoint

/-!
# Wilson lines of links with weighted matrix elements

Let two families of links act on the same spaces, such that the matrix elements of the link
variables of the second are those of the first times weights `s e (y' e) (y e)`. Then for a path
that uses no link twice the matrix elements of the Wilson line of the second family are those of the
first times the product of the weights over the links of the path
(`LGT.GaugeSystem.repr_wilsonLine_weighted`). The Wilson line changes the links of the path only
(`LGT.GaugeSystem.repr_wilsonLine_ne_zero`).

Truncations and quantum link models have link variables of this form.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT.GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] {Λ : Lattice V E}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)]
  [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} {κL : E → Type*} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)} {link link' : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- The matrix elements of a product with an operator of the link `e`, when the other factor does
not change this link. -/
theorem repr_linkEmb_mul_apply {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))} {e : E}
    {k : (∀ v, κM v) × (∀ e, κL e)}
    (hA : ∀ j, (productBasis bM bL).repr (A (productBasis bM bL k)) j ≠ 0 → j.2 e = k.2 e)
    (K : Module.End ℂ (ML e)) (j : (∀ v, κM v) × (∀ e, κL e)) :
    (productBasis bM bL).repr
        (((GaugeSystem.tensor Λ link matter).linkEmb e K * A) (productBasis bM bL k)) j =
      (bL e).repr (K (bL e (k.2 e))) (j.2 e) *
        (productBasis bM bL).repr (A (productBasis bM bL k))
          (j.1, Function.update j.2 e (k.2 e)) := by
  classical
  set b := productBasis bM bL
  set y := A (b k)
  have h1 : b.repr ((GaugeSystem.tensor Λ link matter).linkEmb e K y) j =
      ∑ i ∈ (b.repr y).support, b.repr y i *
        b.repr ((GaugeSystem.tensor Λ link matter).linkEmb e K (b i)) j := by
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_apply_eq_comp, h1]
  set i₀ : (∀ v, κM v) × (∀ e, κL e) := (j.1, Function.update j.2 e (k.2 e)) with hi₀
  have h2 : ∀ i, b.repr ((GaugeSystem.tensor Λ link matter).linkEmb e K (b i)) j =
      if i.1 = j.1 ∧ ∀ e' ≠ e, i.2 e' = j.2 e' then (bL e).repr (K (bL e (i.2 e))) (j.2 e) else 0 :=
    fun i ↦ repr_linkEmb_productBasis e K i.1 j.1 i.2 j.2
  rw [Finset.sum_eq_single i₀]
  · rw [h2, ite_eq_left ⟨rfl, fun e' he' ↦ Function.update_of_ne he' _ _⟩, mul_comm]
    simp [hi₀]
  · intro i hi hne
    rw [h2, ite_eq_right, mul_zero]
    rintro ⟨h3, h4⟩
    refine hne (Prod.ext h3 (funext fun e' ↦ ?_))
    rcases eq_or_ne e' e with rfl | he'
    · change i.2 e' = Function.update j.2 e' (k.2 e') e'
      rw [Function.update_self]
      exact hA i (Finsupp.mem_support_iff.1 hi)
    · change i.2 e' = Function.update j.2 e (k.2 e) e'
      rw [Function.update_of_ne he']; exact h4 e' he'
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, zero_mul]

variable {near : ∀ e, κL e → κL e → Prop}
  (hU : ∀ e a a' k j, (bL e).repr ((link e).U a a' (bL e k)) j ≠ 0 → near e j k)
  (hU' : ∀ e a a' k j, (bL e).repr ((link e).Urev a a' (bL e k)) j ≠ 0 → near e j k)

include hU hU'

/-- **A Wilson line changes the links of its path only**, each by a step of the link variable. -/
theorem repr_wilsonLine_ne_zero : ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup →
    ∀ (a a' : n) (k j : (∀ v, κM v) × (∀ e, κL e)),
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLine p a a'
      (productBasis bM bL k)) j ≠ 0 →
    j.1 = k.1 ∧ (∀ e, e ∉ p.linkList → j.2 e = k.2 e) ∧ ∀ e ∈ p.linkList, near e (j.2 e) (k.2 e)
  | _, _, .nil x, _, a, a', k, j => by
    classical
    intro h
    rw [wilsonLine_nil, Matrix.one_apply] at h
    split_ifs at h
    · rw [one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_apply] at h
      have h1 : k = j := by_contra fun h1 ↦ h (ite_eq_right (Ne.symm h1))
      subst h1
      exact ⟨rfl, fun _ _ ↦ rfl, fun e he ↦ by simp at he⟩
    · simp at h
  | _, _, .forward e p, hp, a, a', k, j => by
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    intro h
    have ih := repr_wilsonLine_ne_zero p hp.2
    exact step hp.1 ih (fun c ↦ hU e a c) (by rwa [wilsonLine_forward, Matrix.mul_apply] at h)
  | _, _, .backward e p, hp, a, a', k, j => by
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    intro h
    have ih := repr_wilsonLine_ne_zero p hp.2
    exact step hp.1 ih (fun c ↦ hU' e a c) (by rwa [wilsonLine_backward, Matrix.mul_apply] at h)
where
  step {x y : V} {p : Λ.Path x y} {e : E} (he : e ∉ p.linkList) {a' : n}
      {k j : (∀ v, κM v) × (∀ e, κL e)}
      (ih : ∀ (a a' : n) (k j : (∀ v, κM v) × (∀ e, κL e)),
        (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLine p a a'
          (productBasis bM bL k)) j ≠ 0 →
        j.1 = k.1 ∧ (∀ e, e ∉ p.linkList → j.2 e = k.2 e) ∧
          ∀ e ∈ p.linkList, near e (j.2 e) (k.2 e))
      {K : n → Module.End ℂ (ML e)} (hK : ∀ c k j, (bL e).repr (K c (bL e k)) j ≠ 0 → near e j k)
      (h : (productBasis bM bL).repr ((∑ c, (GaugeSystem.tensor Λ link matter).linkEmb e (K c) *
        (GaugeSystem.tensor Λ link matter).wilsonLine p c a') (productBasis bM bL k)) j ≠ 0) :
      j.1 = k.1 ∧ (∀ e', e' ∉ e :: p.linkList → j.2 e' = k.2 e') ∧
        ∀ e' ∈ e :: p.linkList, near e' (j.2 e') (k.2 e') := by
    rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [repr_linkEmb_mul_apply fun j hj ↦ (ih c a' k j hj).2.1 e he] at hc
    obtain ⟨h1, h2, h3⟩ := ih c a' k _ (right_ne_zero_of_mul hc)
    have h4 := hK c _ _ (left_ne_zero_of_mul hc)
    refine ⟨h1, fun e' he' ↦ ?_, fun e' he' ↦ ?_⟩
    · rw [List.mem_cons, not_or] at he'
      simpa [Function.update_of_ne he'.1] using h2 e' he'.2
    · rcases eq_or_ne e' e with rfl | hne
      · exact h4
      · simpa [Function.update_of_ne hne] using h3 e' ((List.mem_cons.1 he').resolve_left hne)

variable {s : ∀ e, κL e → κL e → ℂ}
  (hs : ∀ e a a' k j, (bL e).repr ((link' e).U a a' (bL e k)) j =
    s e j k * (bL e).repr ((link e).U a a' (bL e k)) j)
  (hs' : ∀ e a a' k j, (bL e).repr ((link' e).Urev a a' (bL e k)) j =
    s e j k * (bL e).repr ((link e).Urev a a' (bL e k)) j)

include hs hs'

set_option linter.unusedSectionVars false in
/-- **The Wilson line of weighted links** has the matrix elements of the Wilson line times the
product of the weights, for a path that uses no link twice. -/
theorem repr_wilsonLine_weighted : ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup →
    ∀ (a a' : n) (k j : (∀ v, κM v) × (∀ e, κL e)),
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link' matter).wilsonLine p a a'
      (productBasis bM bL k)) j = (p.linkList.map fun e ↦ s e (j.2 e) (k.2 e)).prod *
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLine p a a'
      (productBasis bM bL k)) j
  | _, _, .nil x, _, a, a', k, j => by
    rw [wilsonLine_nil, wilsonLine_nil]
    simp
  | _, _, .forward e p, hp, a, a', k, j => by
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    rw [wilsonLine_forward, wilsonLine_forward, Matrix.mul_apply, Matrix.mul_apply]
    exact step hp.1 hp.2 (repr_wilsonLine_weighted p hp.2) (K := fun c ↦ (link e).U a c)
      (K' := fun c ↦ (link' e).U a c) fun c ↦ hs e a c
  | _, _, .backward e p, hp, a, a', k, j => by
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    rw [wilsonLine_backward, wilsonLine_backward, Matrix.mul_apply, Matrix.mul_apply]
    exact step hp.1 hp.2 (repr_wilsonLine_weighted p hp.2) (K := fun c ↦ (link e).Urev a c)
      (K' := fun c ↦ (link' e).Urev a c) fun c ↦ hs' e a c
where
  step {x y : V} {p : Λ.Path x y} {e : E} (he : e ∉ p.linkList) (hp : p.linkList.Nodup) {a' : n}
      {k j : (∀ v, κM v) × (∀ e, κL e)}
      (ih : ∀ (a a' : n) (k j : (∀ v, κM v) × (∀ e, κL e)),
        (productBasis bM bL).repr ((GaugeSystem.tensor Λ link' matter).wilsonLine p a a'
          (productBasis bM bL k)) j = (p.linkList.map fun e ↦ s e (j.2 e) (k.2 e)).prod *
        (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLine p a a'
          (productBasis bM bL k)) j)
      {K K' : n → Module.End ℂ (ML e)} (hK : ∀ c k j, (bL e).repr (K' c (bL e k)) j =
        s e j k * (bL e).repr (K c (bL e k)) j) :
      (productBasis bM bL).repr ((∑ c, (GaugeSystem.tensor Λ link' matter).linkEmb e (K' c) *
          (GaugeSystem.tensor Λ link' matter).wilsonLine p c a') (productBasis bM bL k)) j =
        ((e :: p.linkList).map fun e ↦ s e (j.2 e) (k.2 e)).prod *
        (productBasis bM bL).repr ((∑ c, (GaugeSystem.tensor Λ link matter).linkEmb e (K c) *
          (GaugeSystem.tensor Λ link matter).wilsonLine p c a') (productBasis bM bL k)) j := by
    have h0 : ∀ c j, (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLine p c a'
        (productBasis bM bL k)) j ≠ 0 → j.2 e = k.2 e := fun c j hj ↦
      (repr_wilsonLine_ne_zero hU hU' p hp c a' k j hj).2.1 e he
    have h1 : ∀ c j, (productBasis bM bL).repr ((GaugeSystem.tensor Λ link' matter).wilsonLine p c
        a' (productBasis bM bL k)) j ≠ 0 → j.2 e = k.2 e := fun c j hj ↦
      h0 c j fun h ↦ hj (by rw [ih, h, mul_zero])
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [repr_linkEmb_mul_apply (h1 c), repr_linkEmb_mul_apply (h0 c), hK, ih, List.map_cons,
      List.prod_cons]
    have h2 : (p.linkList.map fun e' ↦ s e' (Function.update j.2 e (k.2 e) e') (k.2 e')) =
        p.linkList.map fun e' ↦ s e' (j.2 e') (k.2 e') :=
      List.map_congr_left fun e' he' ↦ by
        have h3 : e' ≠ e := by rintro rfl; exact he he'
        rw [Function.update_of_ne h3]
    rw [h2]
    ring

end LGT.GaugeSystem
