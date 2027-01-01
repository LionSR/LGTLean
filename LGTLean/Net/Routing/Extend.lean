/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Config
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype

/-!
# Reversible transformations on a set of possible local records

It suffices to check that two storage schemes identify exactly the
same pairs of inputs. The permutation can act arbitrarily off the
set of reachable records.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S R Ω : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {X Y Z : Ω → S → R} {i j : S} {k m : ℕ}

theorem realize {A T : Type*} [Finite T] (f g : A → T)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : Equiv.Perm T, ∀ a, e (f a) = g a := by
  classical
  choose r hr using fun t : Set.range f ↦ t.property
  have hi : Function.Injective (g ∘ r) := by
    intro x y hh
    have he := (h _ _).2 hh
    rwa [hr, hr, Subtype.val_inj] at he
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Set.range f ↦ a.val) (g ∘ r) Subtype.val_injective hi
  exact ⟨e, fun a ↦ (he ⟨_, Set.mem_range_self a⟩).trans
    ((h _ _).1 (hr ⟨_, Set.mem_range_self a⟩))⟩

omit [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] in
variable [Finite R] in
theorem local_perm (D : Finset S) (h : ∀ x y,
    (∀ i ∈ D, X x i = X y i) ↔ (∀ i ∈ D, Y x i = Y y i))
    (hf : ∀ x i, i ∉ D → X x i = Y x i) :
    ∃ e : Equiv.Perm (S → R), (∀ x, e (X x) = Y x) ∧
      (∀ i ∉ D, ∀ x, e x i = x i) ∧
      ∀ i ∈ D, ∀ x y, (∀ v ∈ D, x v = y v) → e x i = e y i := by
  classical
  let := Fintype.ofFinite R
  let W := fun _ : S ↦ R
  let u := cutEquiv W D
  obtain ⟨p, hp⟩ := realize (fun x ↦ (u (X x)).1) (fun x ↦ (u (Y x)).1)
    (fun x y ↦ cutEquiv_fst_eq_iff.trans ((h x y).trans cutEquiv_fst_eq_iff.symm))
  let e := (u.trans (p.prodCongr (Equiv.refl _))).trans u.symm
  have he (x) : u (e x) = (p (u x).1, (u x).2) := u.apply_symm_apply _
  refine ⟨e, fun x ↦ u.injective ?_, fun i hi x ↦ ?_, fun i hi x y hxy ↦ ?_⟩
  · rw [he, hp]
    exact Prod.ext rfl (cutEquiv_snd_eq_iff.2 (hf x))
  · have hh : (u (e x)).2 = (u x).2 := by rw [he]
    exact cutEquiv_snd_eq_iff.1 hh i hi
  have hh : (u x).1 = (u y).1 := cutEquiv_fst_eq_iff.2 hxy
  have ht : (u (e x)).1 = (u (e y)).1 := by rw [he, he, hh]
  exact cutEquiv_fst_eq_iff.1 ht i hi

end ManyBody.Routing

end
