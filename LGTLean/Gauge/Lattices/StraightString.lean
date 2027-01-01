/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

/-!
# A straight string has the fewest links among its local changes

Let `s_0, …, s_{r-1}` be the links of a string on a finite lattice. The string is *straight*
(`LGT.IsStraightString`) if there are disjoint sets of links, the *slices*, such that

* different links of the string are in different slices;
* the product of a conserved flow with values in a commutative group over a slice does not depend on
  the slice;
* fewer than half of the slices contain a link of the string;
* a conserved flow that is trivial outside the slices of the string is trivial.

An example is a segment along a coordinate axis of the torus that is shorter than half of the
period: the slices are the sets of the links in this direction between two neighbouring
hyperplanes.

`LGT.IsStraightString.card_lt`: **let a flow with a charge be conserved, up to the flow `q` of the
string, and let it be changed only inside a set `F` of links. If the new flux occupies a link of `F`
outside the string, then it occupies more links of `F` than the string.** The flux outside `F` is
arbitrary, since only the difference of the two flows enters. For a string along a diagonal this
is false: the shortest paths between two points that do not lie on an axis have equal lengths.
-/

namespace LGT

variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- **A conserved flow** with values in a commutative group: at every vertex the products over the
outgoing and over the incoming links are equal. -/
def IsConservedFlow {Q : Type*} [CommGroup Q] (Λ : Lattice V E) (f : E → Q) : Prop :=
  ∀ v, ∏ e with Λ.src e = v, f e = ∏ e with Λ.dst e = v, f e

/-- **A straight string** for flows with values in `Q`, with the slices `σ`. -/
structure IsStraightString (Q : Type*) [CommGroup Q] {I : Type*} [Fintype I] [DecidableEq I]
    (Λ : Lattice V E) {r : ℕ} (s : Fin r → E) (σ : E → Option I) (i : Fin r → I) : Prop where
  injective : Function.Injective i
  slice : ∀ k, σ (s k) = some (i k)
  prod_eq : ∀ f : E → Q, IsConservedFlow Λ f → ∀ j j' : I,
    ∏ e with σ e = some j, f e = ∏ e with σ e = some j', f e
  card : 2 * r < Fintype.card I
  eq_one : ∀ f : E → Q, IsConservedFlow Λ f → (∀ e, f e ≠ 1 → ∃ k, σ e = some (i k)) → f = 1

namespace IsStraightString

variable {Q : Type*} [CommGroup Q] {I : Type*} [Fintype I] [DecidableEq I] {Λ : Lattice V E}
  {r : ℕ} {s : Fin r → E} {σ : E → Option I} {i : Fin r → I}

/-- **The number of the links with flux.** Let `N` contain the links of `F` with a nontrivial
charge `c`, let the string have the charge `q ≠ 1`, and let the quotient `f` of `c` and the charge
of the string be a conserved flow that is trivial outside `F`. If `N` has a link that is not on the
string, then `N` has more links than the part of the string in `F`. -/
theorem card_lt (h : IsStraightString Q Λ s σ i) {f c : E → Q} {q : Q} (hq : q ≠ 1)
    {F N : Finset E} (hf : IsConservedFlow Λ f) (hout : ∀ e ∉ F, f e = 1)
    (hoff : ∀ e ∈ F, (∀ k, s k ≠ e) → f e = c e) (hon : ∀ k, s k ∈ F → f (s k) * q = c (s k))
    (hN : ∀ e ∈ F, c e ≠ 1 → e ∈ N) {e₀ : E} (he₀ : e₀ ∈ N) (he₀' : ∀ k, s k ≠ e₀) :
    (Finset.univ.filter fun k ↦ s k ∈ F).card < N.card := by
  classical
  have hs : Function.Injective s := fun k l hkl ↦ h.injective (Option.some_injective _ (by
    rw [← h.slice, ← h.slice, hkl]))
  have : Nonempty E := ⟨e₀⟩
  set S := Finset.univ.filter fun k ↦ s k ∈ F with hS
  -- a link with a nontrivial value
  have hex : ∀ j, ∏ e with σ e = some j, f e ≠ 1 → ∃ e, σ e = some j ∧ f e ≠ 1 := fun j hj ↦ by
    obtain ⟨e, he, h1⟩ := Finset.exists_ne_one_of_prod_ne_one hj
    exact ⟨e, (Finset.mem_filter.1 he).2, h1⟩
  by_cases hw : ∀ j, ∏ e with σ e = some j, f e = 1
  · -- no winding: every slice of the string in `F` has a link with flux
    have h1 : ∀ k ∈ S, ∃ e ∈ N, σ e = some (i k) := fun k hk ↦ by
      have hkF := (Finset.mem_filter.1 hk).2
      by_contra! h0
      have h2 : ∀ e, σ e = some (i k) → e ≠ s k → f e = 1 := fun e he hne ↦ by
        by_cases heF : e ∈ F
        · have h3 : ∀ l, s l ≠ e := fun l hl ↦ hne (by
            rw [← hl]
            congr 1
            exact h.injective (Option.some_injective _ (by rw [← h.slice, hl, he])))
          rw [hoff e heF h3]
          by_contra h4
          exact h0 e (hN e heF h4) he
        · exact hout e heF
      have h3 := hw (i k)
      rw [Finset.prod_eq_single_of_mem (s k)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.slice k⟩)
        fun e he hne ↦ h2 e (Finset.mem_filter.1 he).2 hne] at h3
      have h4 := hon k hkF
      rw [h3, one_mul] at h4
      exact h0 _ (hN _ hkF (h4 ▸ hq)) (h.slice k)
    choose! g hgN hgσ using h1
    have hg : Set.InjOn g S := fun k hk l hl hkl ↦ h.injective (Option.some_injective _ (by
      rw [← hgσ k hk, ← hgσ l hl, hkl]))
    have hsub : S.image g ⊆ N := Finset.image_subset_iff.2 hgN
    have hcard : (S.image g).card = S.card := Finset.card_image_of_injOn hg
    refine lt_of_le_of_ne (hcard ▸ Finset.card_le_card hsub) fun heq ↦ ?_
    have hNeq : S.image g = N := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, heq])
    have h2 : f = 1 := h.eq_one f hf fun e he ↦ by
      have heF : e ∈ F := by_contra fun h0 ↦ he (hout e h0)
      by_cases h3 : ∃ k, s k = e
      · obtain ⟨k, rfl⟩ := h3
        exact ⟨k, h.slice k⟩
      · push Not at h3
        have h4 := hN e heF (by rwa [← hoff e heF h3])
        rw [← hNeq] at h4
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h4
        exact ⟨k, hgσ k hk⟩
    have h3 : S.image s ⊆ N := Finset.image_subset_iff.2 fun k hk ↦ by
      have hkF := (Finset.mem_filter.1 hk).2
      refine hN _ hkF ?_
      rw [← hon k hkF, h2, Pi.one_apply, one_mul]
      exact hq
    have h4 : S.image s = N := Finset.eq_of_subset_of_card_le h3
      (by rw [Finset.card_image_of_injective _ hs, heq])
    rw [← h4] at he₀
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 he₀
    exact he₀' k hk
  · -- the flow winds: every slice has a link with a change
    push Not at hw
    obtain ⟨j₀, hj₀⟩ := hw
    have h1 : ∀ j ∈ (Finset.univ.image i)ᶜ, ∃ e ∈ N, σ e = some j := fun j hj ↦ by
      obtain ⟨e, he, hne⟩ := hex j (by rwa [h.prod_eq f hf j j₀])
      have heF : e ∈ F := by_contra fun h0 ↦ hne (hout e h0)
      have h3 : ∀ k, s k ≠ e := fun k hk ↦ Finset.mem_compl.1 hj (Finset.mem_image.2
        ⟨k, Finset.mem_univ _, Option.some_injective _ (by rw [← h.slice, hk, he])⟩)
      exact ⟨e, hN e heF (by rwa [← hoff e heF h3]), he⟩
    choose! g hgN hgσ using h1
    have hg : Set.InjOn g ((Finset.univ.image i)ᶜ : Finset I) := fun j hj l hl hjl ↦
      Option.some_injective _ (by rw [← hgσ j hj, ← hgσ l hl, hjl])
    have h2 := Finset.card_le_card_of_injOn g hgN hg
    rw [Finset.card_compl, Finset.card_image_of_injective _ h.injective, Finset.card_univ,
      Fintype.card_fin] at h2
    have h3 : S.card ≤ r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
    have h4 := h.card
    omega

end IsStraightString

end LGT
