/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Submonoid.Centralizer

/-!
# Products of commuting operators over the layers of a ring

Pairwise commuting operators indexed by pairs `(y, j)`, with `j` modulo `N`, are multiplied layer by
layer: the product over all pairs is the ordered product over `j = 0, …, N - 1` of the products over
`y` (`ManyBody.noncommProd_layers`). Every rearrangement of a product of pairwise commuting elements
follows from the commutative case, since such a family is the image of a family in a commutative
monoid (`ManyBody.exists_commMonoid_lift`).

This file mentions no gauge theory; it belongs in QICLean.
-/

namespace ManyBody

universe u

variable {M : Type u} [Monoid M]

/-- **Pairwise commuting elements come from a commutative monoid.** -/
theorem exists_commMonoid_lift {β : Type*} (f : β → M) (h : ∀ a b, Commute (f a) (f b)) :
    ∃ (P : Type u) (_ : CommMonoid P) (φ : P →* M) (f' : β → P), ∀ b, φ (f' b) = f b := by
  let P := Submonoid.closure (Set.range f)
  have hc : IsMulCommutative P := Submonoid.isMulCommutative_closure M (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact h a b)
  exact ⟨P, { (inferInstance : Monoid P) with mul_comm := hc.is_comm.comm }, P.subtype,
    fun b ↦ ⟨f b, Submonoid.subset_closure ⟨b, rfl⟩⟩, fun _ ↦ rfl⟩

/-- A product of pairwise commuting images of elements of a commutative monoid is the image of the
product. -/
theorem noncommProd_eq_map {β P : Type*} [CommMonoid P] (φ : P →* M) (f' : β → P) {f : β → M}
    (hf : ∀ b, φ (f' b) = f b) (t : Finset β) (h : (t : Set β).Pairwise fun a b ↦
      Commute (f a) (f b)) : t.noncommProd f h = φ (∏ b ∈ t, f' b) := by
  rw [← Finset.noncommProd_eq_prod]
  refine Eq.trans ?_ (Finset.map_noncommProd t f' (fun _ _ _ _ _ ↦ Commute.all _ _) φ).symm
  exact Finset.noncommProd_congr rfl (fun b _ ↦ (hf b).symm) _

/-- **The product over the layers of a ring**, in the order `0, 1, …, N - 1`. -/
theorem noncommProd_layers {Y : Type*} [Fintype Y] {N : ℕ} [NeZero N] (f : Y × ZMod N → M)
    (h : ∀ a b, Commute (f a) (f b)) :
    Finset.univ.noncommProd f (fun a _ b _ _ ↦ h a b) =
      ((List.range N).map fun j : ℕ ↦
        Finset.univ.noncommProd (fun y ↦ f (y, (j : ZMod N))) fun _ _ _ _ _ ↦ h _ _).prod := by
  obtain ⟨P, hP, φ, f', hf⟩ := exists_commMonoid_lift f h
  have hl : (∏ j : ZMod N, ∏ y, f' (y, j)) =
      ((List.range N).map fun j : ℕ ↦ ∏ y, f' (y, (j : ZMod N))).prod := by
    rw [← List.prod_toFinset _ List.nodup_range, show (List.range N).toFinset = Finset.range N from
      Multiset.toFinset_range N]
    refine (Finset.prod_bij (fun (j : ℕ) _ ↦ (j : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ ?_) (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.val_lt, by simp⟩)
        fun _ _ ↦ rfl).symm
    have := (ZMod.natCast_eq_natCast_iff' a b N).mp hab
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha), Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
      at this
  refine (noncommProd_eq_map φ f' hf _ _).trans ?_
  rw [Fintype.prod_prod_type_right, hl, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
  exact (noncommProd_eq_map φ (fun y ↦ f' (y, (j : ZMod N))) (fun _ ↦ hf _) _ _).symm

/-- A product of pairwise commuting elements over a finite type, split by a predicate. -/
theorem noncommProd_filter_mul_filter {Y : Type*} [Fintype Y] (p : Y → Prop) [DecidablePred p]
    (f : Y → M) (h : ∀ a b, Commute (f a) (f b)) :
    (Finset.univ.filter p).noncommProd f (fun a _ b _ _ ↦ h a b) *
        (Finset.univ.filter (¬p ·)).noncommProd f (fun a _ b _ _ ↦ h a b) =
      Finset.univ.noncommProd f (fun a _ b _ _ ↦ h a b) := by
  obtain ⟨P, hP, φ, f', hf⟩ := exists_commMonoid_lift f h
  refine (congrArg₂ (· * ·) (noncommProd_eq_map φ f' hf _ _)
    (noncommProd_eq_map φ f' hf _ _)).trans (Eq.trans ?_ (noncommProd_eq_map φ f' hf _ _).symm)
  rw [← map_mul, Finset.prod_filter_mul_prod_filter_not]

/-- An ordered product of products, separated into two ordered products. -/
theorem list_range_prod_mul (a b : ℕ → M) : ∀ N : ℕ,
    (∀ i j, i < j → j < N → Commute (b i) (a j)) →
      ((List.range N).map fun j ↦ a j * b j).prod =
        ((List.range N).map a).prod * ((List.range N).map b).prod
  | 0, _ => by simp
  | N + 1, h => by
    have hc : Commute ((List.range N).map b).prod (a N) :=
      Commute.list_prod_left _ _ fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact h i N (List.mem_range.mp hi) (Nat.lt_succ_self N)
    rw [List.prod_range_succ, List.prod_range_succ a, List.prod_range_succ b,
      list_range_prod_mul a b N fun i j hij hj ↦ h i j hij (Nat.lt_succ_of_lt hj)]
    simp only [mul_assoc]
    rw [← mul_assoc _ (a N), hc.eq, mul_assoc]

end ManyBody
