/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Counting solutions of two successive difference equations

Write `Dₛ f(x) = f(x+s) - f(x)` on a finite abelian group. We count
the binary solutions of `Dₜ Dₛ f = 0` in two cases. If the translations
share a nonzero half-period, every `t`-periodic function is an `s`-difference.
If `t` has odd order, averaging a primitive along `t` gives a periodic
primitive. In both cases the remaining counts reduce to functions on
cosets. These facts will be applied to the two diagonals of a torus.
-/

open Finset

noncomputable section

namespace ManyBody.CyclicDifference

variable {G X : Type*} [AddCommGroup G] [AddCommGroup X]

/-- Difference under translation by `s`. -/
def diff (s : G) : (G → X) →+ (G → X) where
  toFun f x := f (x + s) - f x
  map_zero' := by ext; simp
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; abel

theorem mem_ker {s : G} {f : G → X} :
    f ∈ (diff s).ker ↔ Function.Periodic f s := by
  simp only [AddMonoidHom.mem_ker, funext_iff, diff, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Pi.zero_apply, sub_eq_zero, Function.Periodic]

/-- The order of the kernel is the number of assignments to the
cosets of the cyclic subgroup. -/
theorem card_ker [Finite G] (X : Type*) [AddCommGroup X] (s : G) :
    Nat.card (diff (X := X) s).ker =
      Nat.card X ^ Nat.card (G ⧸ AddSubgroup.zmultiples s) := by
  let H := AddSubgroup.zmultiples s
  let π := QuotientAddGroup.mk' H
  have hp := QuotientAddGroup.mk'_surjective H
  have h0 : π s = 0 := (QuotientAddGroup.eq_zero_iff s).mpr (AddSubgroup.mem_zmultiples s)
  let F : ((G ⧸ H) → X) → (diff (X := X) s).ker := fun h ↦
    ⟨h ∘ π, mem_ker.mpr fun x ↦ by simp only [Function.comp_apply, map_add, h0, add_zero]⟩
  have hf : Function.Bijective F := by
    refine ⟨fun f g h ↦ funext fun x ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := hp x
      exact congrFun (congrArg Subtype.val h) v
    · let r := Function.surjInv hp
      refine ⟨fun y ↦ f.val (r y), Subtype.ext (funext fun x ↦ ?_)⟩
      have hh : π (r (π x)) = π x := Function.surjInv_eq hp _
      have hv : r (π x) - x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp hh
      obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
      have he := (mem_ker.mp f.property).zsmul a x
      rw [ha, add_sub_cancel] at he
      exact he
  rw [← Nat.card_congr (Equiv.ofBijective F hf), Nat.card_fun]

private theorem card_in_subgroup [Finite G] (H : AddSubgroup G) (f : G →+ X) :
    Nat.card (H ⊓ f.ker : AddSubgroup G) * Nat.card (H.map f) = Nat.card H := by
  let g := f.comp H.subtype
  have he : g.range = H.map f := by
    ext x
    exact ⟨by rintro ⟨a, rfl⟩; exact ⟨a, a.property, rfl⟩,
      by rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩⟩
  let e : (H ⊓ f.ker : AddSubgroup G) ≃ g.ker :=
    ⟨fun a ↦ ⟨⟨a.val, a.property.1⟩, a.property.2⟩, fun a ↦
      ⟨a.val.val, a.val.property, a.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, ← he, AddSubgroup.card_ker_mul_card_range]

/-- Count by first prescribing the intermediate value. -/
theorem card_ker_comp [Finite G] {Y : Type*} [AddCommGroup Y] (f : G →+ X) (g : X →+ Y) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card (g.ker ⊓ f.range : AddSubgroup X) := by
  have hk : (g.comp f).ker ⊓ f.ker = f.ker := by
    refine inf_eq_right.mpr fun x hx ↦ ?_
    change g (f x) = 0
    rw [AddMonoidHom.mem_ker.mp hx, map_zero]
  have hr : (g.comp f).ker.map f = g.ker ⊓ f.range := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y, rfl⟩,
      by rintro ⟨h, y, rfl⟩; exact ⟨y, h, rfl⟩⟩
  rw [← card_in_subgroup (g.comp f).ker f, hk, hr]

private theorem range_multiple (s : G) (f : G → X) (n : ℕ) :
    diff (n • s) f ∈ (diff s).range := by
  induction n with
  | zero =>
    have h : diff (0 : G) f = 0 := by ext; simp [diff]
    rw [zero_smul, h]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    let g := fun x ↦ f (x + n • s)
    have h : diff ((n + 1) • s) f = diff (n • s) f + diff s g := by
      ext x
      simp only [diff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, g, succ_nsmul,
        ← add_assoc, add_right_comm x s (n • s)]
      abel
    rw [h]
    exact AddSubgroup.add_mem _ ih ⟨_, rfl⟩

private theorem range_of_involution {u : G} (hu : u ≠ 0) (h2 : u + u = 0)
    {f : G → ZMod 2} (hf : Function.Periodic f u) : f ∈ (diff u).range := by
  classical
  let _ : LinearOrder G := linearOrderOfSTO WellOrderingRel
  let g := fun x ↦ if x < x + u then f x else 0
  refine ⟨g, funext fun x ↦ ?_⟩
  have hn : x ≠ x + u := by simpa using hu
  change g (x + u) - g x = f x
  simp only [g, add_assoc, h2, add_zero, hf x]
  rcases hn.lt_or_gt with h | h <;> simp [h, not_lt.mpr h.le, ZMod.neg_eq_self_mod_two]

/-- If a common multiple of the two translations has order two, the
number of solutions is the product of the two first-order counts. -/
theorem card_ker_comp_even [Finite G] {s t : G} {n : ℕ}
    (hne : n • s ≠ 0) (he : n • s = n • t) (h2 : n • s + n • s = 0) :
    Nat.card ((diff (X := ZMod 2) t).comp (diff s)).ker =
      Nat.card (diff (X := ZMod 2) s).ker * Nat.card (diff (X := ZMod 2) t).ker := by
  have h : (diff (X := ZMod 2) t).ker ≤ (diff s).range := by
    intro f hf
    have hu : Function.Periodic f (n • s) := he.symm ▸ (mem_ker.mp hf).nsmul n
    obtain ⟨g, rfl⟩ := range_of_involution hne h2 hu
    exact range_multiple s g n
  rw [card_ker_comp, inf_eq_left.mpr h]

private theorem diff_comm (s t : G) (g : G → X) : diff t (diff s g) = diff s (diff t g) := by
  ext x
  simp only [diff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_right_comm x t s]
  abel

private theorem image_odd {s t : G} {n : ℕ} (hn : Odd n) (ht : n • t = 0) :
    (diff (X := ZMod 2) t).ker.map (diff s) = (diff t).ker ⊓ (diff s).range := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨?_, g, rfl⟩
    change diff t (diff s g) = 0
    rw [diff_comm, AddMonoidHom.mem_ker.mp hg, map_zero]
  · rintro ⟨hf, g, rfl⟩
    let u := fun (i : ℕ) x ↦ g (x + i • t)
    refine ⟨∑ i ∈ range n, u i, mem_ker.mpr (fun x ↦ ?_), ?_⟩
    · have h (i : ℕ) : u i (x + t) = u (i + 1) x := by simp [u, succ_nsmul, add_assoc, add_comm t]
      simp only [Finset.sum_apply, h]
      have he := sum_range_succ' (fun i ↦ u i x) n
      rw [sum_range_succ, show u n x = u 0 x by simp [u, ht]] at he
      exact add_right_cancel he.symm
    · have h (i : ℕ) : diff s (u i) = diff s g := by
        ext x
        rw [← (mem_ker.mp hf).nsmul i x]
        change g (x + s + i • t) - g (x + i • t) = _
        rw [add_right_comm]
        rfl
      rw [map_sum]
      simp only [h, sum_const, card_range]
      ext x
      obtain ⟨a, ha⟩ := hn
      simp only [Pi.smul_apply, nsmul_eq_mul, ha, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add, one_mul]

/-- When the second translation has odd order, divide the product
of the two counts by the number of simultaneous invariants. -/
theorem card_ker_comp_odd [Finite G] (s t : G) {n : ℕ} (hn : Odd n) (ht : n • t = 0) :
    Nat.card ((diff (X := ZMod 2) t).comp (diff s)).ker *
        Nat.card ((diff (X := ZMod 2) t).ker ⊓ (diff s).ker : AddSubgroup (G → ZMod 2)) =
      Nat.card (diff (X := ZMod 2) s).ker * Nat.card (diff (X := ZMod 2) t).ker := by
  have h := card_in_subgroup (diff (X := ZMod 2) t).ker (diff s)
  rw [image_odd hn ht] at h
  rw [card_ker_comp, mul_assoc, mul_comm _ (Nat.card (_ ⊓ _ : AddSubgroup _)), h]

end ManyBody.CyclicDifference
