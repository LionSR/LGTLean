/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlatGradient
import Mathlib.Logic.Relation

/-!
# Spins at the boundary of a set that is connected through squares

A set `S` of points of the lattice `ℤ^ι`, and a function `F` with values in an abelian group at the
points next to `S`, that is, at the corners of the squares with a corner in `S`. Suppose that `F`
is equal at any two of these points outside of `S` that are neighbours in the lattice.

* `LGT.FlatGradient.eq_of_joined_outside`: **if any two points of `S` are joined by a chain in `S`,
  neighbours being corners of one square, then `F` is equal at two points next to `S` that are
  joined by a path of the lattice outside of `S`.**

So the boundary of a component of the complement of `S` acts as if it were connected. The usual way
to this is to show that it is connected through faces; here no surface is constructed.

*Proof.* Put `F = 1` on `S`. The differences of `F` at the bonds that touch `S`, and `1` at the
other bonds, are a flat function, since around a square with a corner in `S` they are the
differences of `F`. So they are those of a function `H`. `F / H` is constant on `S` and next
to it, and `H` is constant along paths outside of `S`.

This file mentions no gauge theory. It moves to QICLean.
-/

namespace LGT.FlatGradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [CommGroup G]

/-- The corners of a square. -/
def square (z : ι → ℤ) (k l : ι) : Set (ι → ℤ) :=
  {z, z + Pi.single k 1, z + Pi.single l 1, z + Pi.single k 1 + Pi.single l 1}

/-- Corners of one square. -/
def SquareAdj (p q : ι → ℤ) : Prop := ∃ z k l, k ≠ l ∧ p ∈ square z k l ∧ q ∈ square z k l

/-- Neighbours in the lattice. -/
def Next (p q : ι → ℤ) : Prop := ∃ k, q = p + Pi.single k 1 ∨ p = q + Pi.single k 1

/-- **The boundary of a component of the complement.** See the module docstring. -/
theorem eq_of_joined_outside {S : Set (ι → ℤ)} {F : (ι → ℤ) → G}
    (hF : ∀ p k, p ∉ S → p + Pi.single k 1 ∉ S → (∃ s ∈ S, SquareAdj s p) →
      (∃ s ∈ S, SquareAdj s (p + Pi.single k 1)) → F p = F (p + Pi.single k 1))
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Relation.ReflTransGen (fun x y ↦ y ∈ S ∧ SquareAdj x y) s s')
    {t t' : ι → ℤ} (ht : t ∉ S) (ht' : t' ∉ S) (hs : ∃ s ∈ S, SquareAdj s t)
    (hs' : ∃ s ∈ S, SquareAdj s t')
    (hp : Relation.ReflTransGen (fun x y ↦ y ∉ S ∧ Next x y) t t') : F t = F t' := by
  classical
  set F' : (ι → ℤ) → G := fun p ↦ if p ∈ S then 1 else F p with hF'
  set φ : (ι → ℤ) → ι → G := fun p k ↦
    if p ∈ S ∨ p + Pi.single k 1 ∈ S then F' p / F' (p + Pi.single k 1) else 1 with hφ
  -- at the bonds of a square with a corner in `S`
  have hsq : ∀ z i j, i ≠ j → ∀ s ∈ S, s ∈ square z i j → ∀ q k, q ∈ square z i j →
      q + Pi.single k 1 ∈ square z i j → φ q k = F' q / F' (q + Pi.single k 1) := by
    intro z i j hij s hs hsz q k hq hq'
    simp only [hφ]
    split_ifs with h
    · rfl
    · rw [not_or] at h
      have h1 := hF q k h.1 h.2 ⟨s, hs, z, i, j, hij, hsz, hq⟩ ⟨s, hs, z, i, j, hij, hsz, hq'⟩
      simp only [hF', ite_eq_right h.1, ite_eq_right h.2]
      rw [h1, div_self']
  have hcomm : ∀ (z : ι → ℤ) i j, z + Pi.single j 1 + Pi.single i 1 =
      z + Pi.single i 1 + Pi.single j 1 := fun z i j ↦ add_right_comm _ _ _
  have hflat : ∀ p i j, φ p i * φ (p + Pi.single i 1) j = φ p j * φ (p + Pi.single j 1) i := by
    intro p i j
    by_cases hij : i = j
    · rw [hij]
    by_cases h : ∃ s ∈ S, s ∈ square p i j
    · obtain ⟨s, hs, hsz⟩ := h
      rw [hsq p i j hij s hs hsz p i (by simp [square]) (by simp [square]),
        hsq p i j hij s hs hsz _ j (by simp [square]) (by simp [square]),
        hsq p i j hij s hs hsz p j (by simp [square]) (by simp [square]),
        hsq p i j hij s hs hsz _ i (by simp [square]) (by rw [hcomm]; simp [square]),
        div_mul_div_cancel, div_mul_div_cancel, hcomm]
    · push Not at h
      have h1 : p ∉ S := fun h' ↦ h p h' (by simp [square])
      have h2 : p + Pi.single i 1 ∉ S := fun h' ↦ h _ h' (by simp [square])
      have h3 : p + Pi.single j 1 ∉ S := fun h' ↦ h _ h' (by simp [square])
      have h4 : p + Pi.single i 1 + Pi.single j 1 ∉ S := fun h' ↦ h _ h' (by simp [square])
      have h5 : p + Pi.single j 1 + Pi.single i 1 ∉ S := by rwa [hcomm]
      simp only [hφ, h1, h2, h3, h4, h5, or_self, ite_false]
  obtain ⟨H, hH⟩ := exists_gradient hflat
  -- `F' / H` is constant on a square with a corner in `S`
  have hc : ∀ s ∈ S, ∀ q, SquareAdj s q → F' s / H s = F' q / H q := by
    rintro s hs q ⟨z, i, j, hij, hsz, hqz⟩
    have h1 : ∀ q k, q ∈ square z i j → q + Pi.single k 1 ∈ square z i j →
        F' (q + Pi.single k 1) / H (q + Pi.single k 1) = F' q / H q := fun q k h1 h2 ↦ by
      have h3 := (hsq z i j hij s hs hsz q k h1 h2).symm.trans (hH q k)
      rw [div_eq_div_iff_mul_eq_mul] at h3 ⊢
      rw [mul_comm (F' (q + _)), ← h3, mul_comm]
    have h2 : ∀ q ∈ square z i j, F' q / H q = F' z / H z := by
      rintro q (rfl | rfl | rfl | rfl)
      · rfl
      · exact h1 z i (by simp [square]) (by simp [square])
      · exact h1 z j (by simp [square]) (by simp [square])
      · exact (h1 _ j (by simp [square]) (by simp [square])).trans
          (h1 z i (by simp [square]) (by simp [square]))
    exact (h2 s hsz).trans (h2 q hqz).symm
  have hcS : ∀ s ∈ S, ∀ s' ∈ S, F' s / H s = F' s' / H s' := fun s hs s' hs' ↦ by
    have h1 := hS s hs s' hs'
    clear hs'
    have h2 : s' ∈ S ∧ F' s / H s = F' s' / H s' := by
      induction h1 with
      | refl => exact ⟨hs, rfl⟩
      | tail _ h ih => exact ⟨h.1, ih.2.trans (hc _ ih.1 _ h.2)⟩
    exact h2.2
  have hpath : H t = H t' := by
    have h2 : t' ∉ S ∧ H t = H t' := by
      clear ht' hs'
      induction hp with
      | refl => exact ⟨ht, rfl⟩
      | @tail x y _ h ih =>
        refine ⟨h.1, ih.2.trans ?_⟩
        have h3 : ∀ p k, p ∉ S → p + Pi.single k 1 ∉ S → H p = H (p + Pi.single k 1) :=
          fun p k h4 h5 ↦ by
            have h6 := hH p k
            simp only [hφ, h4, h5, or_self, ite_false] at h6
            exact div_eq_one.1 h6.symm
        obtain ⟨hy, k, rfl | rfl⟩ := h
        · exact h3 _ k ih.1 hy
        · exact (h3 _ k hy ih.1).symm
    exact h2.2
  obtain ⟨s, hs, h1⟩ := hs
  obtain ⟨s', hs', h2⟩ := hs'
  have h3 := (hc s hs t h1).symm.trans ((hcS s hs s' hs').trans (hc s' hs' t' h2))
  rw [hpath, div_left_inj] at h3
  simpa only [hF', ite_eq_right ht, ite_eq_right ht'] using h3

end LGT.FlatGradient
