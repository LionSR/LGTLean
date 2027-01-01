/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Elementary

/-!
# Realizing comparisons by a direct summand

A bound on every primary multiplicity gives a split injection.
The maps below act independently on the cyclic coordinates of the
two groups.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]
variable {H : Type*} [AddCommGroup H]

/-- The input group `H` is a direct summand of the storage group `G`. -/
def Summand (H G : Type*) [AddCommGroup H] [AddCommGroup G] : Prop :=
  ∃ (i : H →+ G) (r : G →+ H), Function.LeftInverse r i

private lemma match_fibres {α β : Type} [Fintype α] [Fintype β]
    {T : Type*} [DecidableEq T] (f : α → T) (g : β → T)
    (h : ∀ t, Fintype.card {i // f i = t} ≤ Fintype.card {j // g j = t}) :
    ∃ e : α ↪ β, ∀ i, g (e i) = f i := by
  let d t := Classical.choice (Function.Embedding.nonempty_of_card_le (h t))
  let v (i : α) : β := (d (f i) ⟨i, rfl⟩).val
  have hv (i : α) : g (v i) = f i := (d (f i) ⟨i, rfl⟩).property
  refine ⟨⟨v, ?_⟩, hv⟩
  intro i j he
  have ht : f i = f j := (hv i).symm.trans ((congrArg g he).trans (hv j))
  have hs' : ∀ (t : T) (h : f j = t), (d t ⟨j, h⟩).val = v j := by
    rintro _ rfl
    rfl
  have hs := hs' (f i) ht.symm
  exact congrArg Subtype.val ((d (f i)).injective (Subtype.ext (he.trans hs.symm)))

private lemma Factors.embedding (A : Factors G) (B : Factors H)
    (h : ∀ p, Nat.Prime p → ∀ k, B.mult p k ≤ A.mult p k) :
    ∃ e : B.ι ↪ A.ι, ∀ i, A.p (e i) = B.p i ∧ A.k (e i) = B.k i := by
  have hm : ∀ p k, B.mult p k ≤ A.mult p k := by
    intro p k
    by_cases hp : Nat.Prime p
    · exact h p hp k
    · have he : ∀ i, B.p i ≠ p := fun i hi => hp (hi ▸ B.prime i)
      simp [Factors.mult, he]
  obtain ⟨e, he⟩ := match_fibres (fun i => (B.p i, B.k i)) (fun j => (A.p j, A.k j))
    (by
      rintro ⟨p, k⟩
      simp only [Fintype.card_subtype, Prod.mk.injEq]
      exact hm p k)
  exact ⟨e, fun i => Prod.mk.inj (he i)⟩

private lemma coordinate_summand {α β : Type} [Finite β]
    (A : α → Type*) (B : β → Type*) [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
    (a : G ≃+ ∀ i, A i) (b : H ≃+ ∀ j, B j)
    (e : β ↪ α) (c : ∀ j, B j ≃+ A (e j)) : Summand H G := by
  classical
  let _ := Fintype.ofFinite β
  let i : H →+ G := AddMonoidHom.mk' (fun y =>
    a.symm (∑ j, Pi.single (e j) (c j (b y j)) : ∀ i, A i)) (by
      intro y z
      simp only [map_add, Pi.add_apply, Pi.single_add, Finset.sum_add_distrib])
  let r : G →+ H := AddMonoidHom.mk' (fun x =>
    b.symm (fun j => (c j).symm (a x (e j)))) (by
      intro x y
      simp only [map_add, Pi.add_apply]
      rw [← map_add]
      rfl)
  refine ⟨i, r, ?_⟩
  intro y
  apply b.injective
  change b (b.symm (fun j => (c j).symm (a (a.symm
    (∑ l, Pi.single (e l) (c l (b y l)) : ∀ i, A i)) (e j)))) = b y
  rw [b.apply_symm_apply, a.apply_symm_apply]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j, Pi.single_eq_same, AddEquiv.symm_apply_apply]
  · intro l _ hl
    exact Pi.single_eq_of_ne (fun h => hl (e.injective h.symm)) _
  · simp

theorem summand_of_mult_le (A : Factors G) (B : Factors H)
    (h : ∀ p, Nat.Prime p → ∀ k, B.mult p k ≤ A.mult p k) : Summand H G := by
  obtain ⟨e, he⟩ := A.embedding B h
  refine coordinate_summand _ _ A.form B.form e fun j =>
    (ZMod.ringEquivCongr ?_).toAddEquiv
  rw [(he j).1, (he j).2]

end LGT.Ribbons
