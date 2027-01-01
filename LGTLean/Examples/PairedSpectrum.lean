/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.ReindexSpectrum
import LGTLean.Net.DoubledSpectrum

/-!
# An involution interchanging two sectors

Suppose an involution of the basis labels preserves a sector `S` and
exchanges the two values of a conserved binary observable. If the
Hamiltonian commutes with the involution on `S`, the min–max sequence
on `S` is the sequence on either half, with each entry repeated twice.

This is the basis form of `ManyBody.minMaxBoundsOn_double`. It suffices
to check the symmetry on the algebraic core of `S`.
-/

open ManyBody Module

noncomputable section

namespace LGT.Compression

variable {X : Type*}

private theorem inner_disjoint {A : Set X} {x y : X →₀ ℂ}
    (hx : ∀ i ∉ A, x i = 0) (hy : ∀ i ∈ A, y i = 0) :
    basisInner Finsupp.basisSingleOne x y = 0 := by
  rw [basisInner_eq_sum _ (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ∈ A := by_contra fun h ↦ Finsupp.mem_support_iff.mp hi (hx i h)
  exact mul_eq_zero_of_right _ (hy i hi')

private theorem inner_parts {A : Set X} (r : Equiv.Perm X)
    (hr : ∀ i ∈ A, r.symm i ∉ A)
    {x y z t : X →₀ ℂ}
    (hx : ∀ i ∉ A, x i = 0) (hy : ∀ i ∉ A, y i = 0)
    (hz : ∀ i ∉ A, z i = 0) (ht : ∀ i ∉ A, t i = 0) :
    basisInner Finsupp.basisSingleOne (x + y.equivMapDomain r) (z + t.equivMapDomain r) =
      basisInner Finsupp.basisSingleOne x z + basisInner Finsupp.basisSingleOne y t := by
  have hxt := inner_disjoint (y := t.equivMapDomain r) hx (fun i hi ↦ ht _ (hr i hi))
  have hyz : basisInner Finsupp.basisSingleOne (y.equivMapDomain r) z = 0 := by
    rw [← star_basisInner,
      inner_disjoint (y := y.equivMapDomain r) hz (fun i hi ↦ hy _ (hr i hi)), star_zero]
  have hyt : basisInner Finsupp.basisSingleOne (y.equivMapDomain r) (t.equivMapDomain r) =
      basisInner Finsupp.basisSingleOne y t := by
    rw [inner_reindex, basisInner_eq_sum _ (Finset.Subset.refl _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (star (y i) * ·) (congrArg t (r.symm_apply_apply i))
  simp only [map_add, LinearMap.add_apply, hxt, hyz, hyt, add_zero, zero_add]

variable [DecidableEq X] {T : Module.End ℂ (X →₀ ℂ)} {S A : Set X}

/-- A label involution which commutes with a Hermitian operator and flips
a conserved binary observable gives pairs at every min–max index. -/
theorem minMaxBounds_flip (hT : IsHermitianKernel T)
    (r : Equiv.Perm X) (hi : Function.Involutive r)
    (hs : ∀ i, r i ∈ S ↔ i ∈ S) (ha : ∀ i, r i ∈ A ↔ i ∉ A)
    (hp : ∀ x : X →₀ ℂ, (∀ i ∉ A, x i = 0) → ∀ i ∉ A, T x i = 0)
    (hc : ∀ x : X →₀ ℂ, (∀ i ∉ S, x i = 0) →
      ∀ i, T (x.equivMapDomain r) i = T x (r i)) (k : ℕ) :
    minMaxBounds T S k = minMaxBounds T (S ∩ A) (k / 2) := by
  classical
  let R : Module.End ℂ (X →₀ ℂ) := (Finsupp.domLCongr r).toLinearMap
  let P := diagEnd fun i ↦ if i ∈ A then (1 : ℂ) else 0
  let f := P.prod (P.comp R)
  let g := (LinearMap.id : Module.End ℂ (X →₀ ℂ)).coprod R
  have hr (i : X) : r.symm i = r i := r.symm_apply_eq.mpr (hi i).symm
  have hR (x : X →₀ ℂ) (i : X) : R x i = x (r i) := congrArg x (hr i)
  have hP (x : X →₀ ℂ) (i : X) : P x i = if i ∈ A then x i else 0 := by
    simp [P, diagEnd_apply]
  have hAdj : IsAdjoint Finsupp.basisSingleOne T T := by
    rw [isAdjoint_iff]
    exact fun i j ↦ (hT j i).symm
  have hA (i : X) (hi : i ∈ A) : r.symm i ∉ A := by simp [hr, ha, hi]
  have hz {x : X →₀ ℂ} (hx : x ∈ Finsupp.supported ℂ ℂ (S ∩ A)) :
      (∀ i ∉ S, x i = 0) ∧ (∀ i ∉ A, x i = 0) := by
    rw [Finsupp.mem_supported'] at hx
    exact ⟨fun i h ↦ hx i fun hm ↦ h hm.1, fun i h ↦ hx i fun hm ↦ h hm.2⟩
  rw [minMaxBounds_eq_minMaxBoundsOn, minMaxBounds_eq_minMaxBoundsOn]
  refine minMaxBoundsOn_double hAdj f g ?_ ?_ ?_ ?_ k
  · intro x hx
    rw [Finsupp.mem_supported'] at hx
    refine ⟨Submodule.mem_prod.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finsupp.mem_supported']
      intro i h
      change P x i = 0
      rw [hP]
      exact ite_eq_right_iff.mpr fun hi ↦ hx _ fun hs ↦ h ⟨hs, hi⟩
    · rw [Finsupp.mem_supported']
      intro i h
      change P (R x) i = 0
      rw [hP, hR]
      exact ite_eq_right_iff.mpr fun h' ↦ hx _ fun ht ↦ h ⟨(hs i).mp ht, h'⟩
    · ext i
      change (P x + R (P (R x))) i = x i
      simp only [Finsupp.add_apply, hP, hR, ha, hi i]
      by_cases h : i ∈ A <;> simp [h]
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨hxs, hxa⟩ := hz hx
    obtain ⟨hys, hya⟩ := hz hy
    refine ⟨?_, Prod.ext ?_ ?_⟩
    · rw [Finsupp.mem_supported']
      intro i h
      change (x + R y) i = 0
      rw [Finsupp.add_apply, hR, hxs i h, hys _ (mt (hs i).mp h), add_zero]
    · ext i
      change P (x + R y) i = x i
      rw [hP, Finsupp.add_apply, hR]
      split_ifs with h
      · rw [hya _ (fun h' ↦ (ha i).mp h' h), add_zero]
      · exact (hxa _ h).symm
    · ext i
      change P (R (x + R y)) i = y i
      rw [hP, hR, Finsupp.add_apply, hR, hi]
      split_ifs with h
      · rw [hxa _ (fun h' ↦ (ha i).mp h' h), zero_add]
      · exact (hya _ h).symm
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact inner_parts r hA (hz hx).2 (hz hy).2 (hz hx).2 (hz hy).2
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hty : T (R y) = R (T y) := by
      ext i
      rw [hR]
      exact hc y (hz hy).1 i
    change basisInner _ (x + R y) (T (x + R y)) = _
    rw [map_add T, hty]
    exact inner_parts r hA (hz hx).2 (hz hy).2 (hp x (hz hx).2) (hp y (hz hy).2)

end LGT.Compression
