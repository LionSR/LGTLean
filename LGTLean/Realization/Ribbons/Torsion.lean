/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Algebra
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Counting labels by residue classes

Let `G` be an abelian group and `G[d] = {a | d a = 0}`. Define `order G n d` as the number of
residue classes in `G / dG` of the elements `n a`, `a ∈ G[d]`. If `G` is finite and `β` is an
isomorphism of `G` with its group of characters, then

    count β n d = order G n d,

where `count β n d` is the number of different functions `a ↦ β_a(n b)` on `G[d]`, for `b ∈ G[d]`:
two elements `x`, `y` have `β_a(x) = β_a(y)` for all `a ∈ G[d]` if and only if `x - y ∈ dG`. So
the count does not depend on the choice of `β`. It is an invariant of `G`, multiplicative for
finite products.

## Main definitions

* `LGT.Ribbons.residue`, `LGT.Ribbons.readResidue`, `LGT.Ribbons.order`.

## Main results

* `LGT.Ribbons.label_eq_residue`, `LGT.Ribbons.count_eq_order`: labels and residue classes.
* `LGT.Ribbons.order_congr`, `LGT.Ribbons.order_prod`, `LGT.Ribbons.order_pi`: invariance under
  isomorphism and multiplicativity.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]

/-- The quotient homomorphism from `G` to `G / dG`. -/
def residue (G : Type*) [AddCommGroup G] (d : ℕ) :=
  QuotientAddGroup.mk' (nsmulAddMonoidHom (α := G) d).range

/-- The class of `x` in `G / dG` is zero if and only if `x` is a multiple of `d`. -/
lemma residue_eq_zero {d : ℕ} {x : G} :
    residue G d x = 0 ↔ ∃ z, d • z = x :=
  QuotientAddGroup.eq_zero_iff x

lemma residue_eq_iff {d : ℕ} {x y : G} :
    residue G d x = residue G d y ↔ ∃ z, d • z = x - y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero]

/-- The class of `n a` in `G / dG`, for `a` with `d a = 0`. -/
def readResidue (G : Type*) [AddCommGroup G] (n d : ℕ) (a : Torsion G d) :=
  residue G d (n • a.val)

/-- The number of classes in `G / dG` of the elements `n a` with `d a = 0`. -/
def order (G : Type*) [AddCommGroup G] (n d : ℕ) : ℕ :=
  Nat.card (Set.range (readResidue G n d))

lemma readResidue_eq {n d : ℕ} {a b : Torsion G d} :
    readResidue G n d a = readResidue G n d b ↔
      ∃ z, d • z = n • (a.val - b.val) := by
  unfold readResidue
  rw [residue_eq_iff, smul_sub]

/-- If `g` is surjective and `f a = f b ↔ g a = g b`, the range of `f` has the cardinality of the
target of `g`. -/
lemma card_cover {α β γ : Type*} (f : α → β) (g : α → γ)
    (hs : Function.Surjective g) (he : ∀ a b, f a = f b ↔ g a = g b) :
    Nat.card (Set.range f) = Nat.card γ := by
  classical
  choose h hh using (show ∀ x : Set.range f, ∃ a, f a = x.val from fun x => x.property)
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => g (h x)) ⟨?_, ?_⟩
  · intro x y heq
    exact Subtype.ext ((hh x).symm.trans (((he _ _).mpr heq).trans (hh y)))
  · intro y
    obtain ⟨a, rfl⟩ := hs y
    exact ⟨⟨f a, a, rfl⟩, (he _ _).mp (hh _)⟩

/-- For an isomorphism `β` of `G` with its characters, `β_a(x) = 1` for all `a` with `d a = 0` if
and only if `x ∈ dG`. -/
lemma label_zero_iff [Finite G] (β : G ≃+ AddChar G ℂ) (d : ℕ) (x : G) :
    label β d x = label β d 0 ↔ residue G d x = 0 := by
  constructor
  · intro h
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    obtain ⟨a, ha⟩ := β.surjective (χ.compAddMonoidHom (residue G d))
    have hz : d • a = 0 := by
      apply β.injective
      rw [map_nsmul, ha, map_zero]
      ext y
      rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, AddChar.zero_apply]
      change χ (residue G d (d • y)) = 1
      rw [residue_eq_zero.mpr ⟨y, rfl⟩, AddChar.map_zero_eq_one]
    have hn : β a x = β a 0 := congrFun h ⟨a, hz⟩
    rw [AddChar.map_zero_eq_one, ha] at hn
    exact hn
  · rw [residue_eq_zero]
    rintro ⟨z, rfl⟩
    ext a
    change β a.val (d • z) = β a.val 0
    rw [AddChar.map_nsmul_eq_pow, ← AddChar.nsmul_apply, ← map_nsmul, a.property, map_zero]
    simp

/-- For an isomorphism `β` of `G` with its characters, `x` and `y` have the same label if and only
if they have the same class in `G / dG`. -/
lemma label_eq_residue [Finite G] (β : G ≃+ AddChar G ℂ) (d : ℕ) (x y : G) :
    label β d x = label β d y ↔ residue G d x = residue G d y := by
  rw [← label_sub_iff (z := y), sub_self, label_zero_iff, map_sub, sub_eq_zero]

/-- For a finite group `G` and an isomorphism `β` with its group of characters, `count β n d`
equals `order G n d`. -/
theorem count_eq_order [Finite G] (β : G ≃+ AddChar G ℂ) (n d : ℕ) :
    count β n d = order G n d := by
  apply card_cover _ (Set.rangeFactorization (readResidue G n d))
    Set.rangeFactorization_surjective
  intro a b
  rw [Subtype.ext_iff]
  exact label_eq_residue β _ _ _

/-- Isomorphic groups have the same `order`. -/
lemma order_congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) (n d : ℕ) :
    order G n d = order H n d := by
  let f : Torsion G d → Torsion H d :=
    fun a => ⟨e a.val, by rw [← map_nsmul, a.property, map_zero]⟩
  have hs : Function.Surjective f := by
    intro b
    refine ⟨⟨e.symm b.val, by rw [← map_nsmul, b.property, map_zero]⟩, ?_⟩
    exact Subtype.ext (e.apply_symm_apply _)
  apply card_cover _ (Set.rangeFactorization (readResidue H n d) ∘ f)
    (Set.rangeFactorization_surjective.comp hs)
  intro a b
  rw [Subtype.ext_iff]
  change _ ↔ readResidue H n d (f a) = readResidue H n d (f b)
  rw [readResidue_eq, readResidue_eq]
  dsimp only [f]
  rw [← map_sub, ← map_nsmul]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨e z, by rw [← map_nsmul, hz]⟩
  · rintro ⟨z, hz⟩
    exact ⟨e.symm z, by rw [← map_nsmul, hz, e.symm_apply_apply]⟩

/-- `order` is multiplicative for the product of two groups. -/
lemma order_prod (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n d : ℕ) :
    order (G × H) n d = order G n d * order H n d := by
  let f : Torsion (G × H) d →
      Set.range (readResidue G n d) × Set.range (readResidue H n d) :=
    fun a => (Set.rangeFactorization _ ⟨a.val.1, congrArg Prod.fst a.property⟩,
      Set.rangeFactorization _ ⟨a.val.2, congrArg Prod.snd a.property⟩)
  unfold order
  rw [← Nat.card_prod]
  apply card_cover _ f
  · rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩
    exact ⟨⟨(a.val, b.val), Prod.ext a.property b.property⟩, rfl⟩
  · intro a b
    rw [readResidue_eq, Prod.ext_iff]
    simp only [f, Set.rangeFactorization, Subtype.mk.injEq, readResidue_eq]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨⟨z.1, congrArg Prod.fst hz⟩, ⟨z.2, congrArg Prod.snd hz⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨(x, y), Prod.ext hx hy⟩

/-- `order` is multiplicative for finite products of groups. -/
lemma order_pi {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)] (n d : ℕ) :
    order (∀ i, A i) n d = ∏ i, order (A i) n d := by
  let f : Torsion (∀ i, A i) d → ∀ i, Set.range (readResidue (A i) n d) :=
    fun a i => Set.rangeFactorization _ ⟨a.val i, congrFun a.property i⟩
  unfold order
  rw [← Nat.card_pi]
  apply card_cover _ f
  · intro u
    choose a ha using fun i => (u i).property
    refine ⟨⟨fun i => (a i).val, funext fun i => (a i).property⟩, ?_⟩
    exact funext fun i => Subtype.ext (ha i)
  · intro a b
    rw [readResidue_eq, funext_iff]
    simp only [f, Set.rangeFactorization, Subtype.mk.injEq, readResidue_eq]
    constructor
    · rintro ⟨z, hz⟩ i
      exact ⟨z i, congrFun hz i⟩
    · intro h
      choose z hz using h
      exact ⟨z, funext hz⟩

end LGT.Ribbons
