/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maxima of reflection positive functions on subsets of an even cycle

Let `F` be a nonnegative function of the subsets of the cycle of length `2 ℓ` which is reflection
positive for the reflections `x ↦ 2 c + 1 - x` through the centres of the bonds: `F S ^ 2` is at
most the product of the values at the two symmetric sets that agree with `S` on one half. Then `F`
is largest at the empty set or at the whole cycle. Among the maximizers one with the least number of
domain walls has none, since a reflection through a wall removes it. This is the argument of the
chessboard estimate.

The statements mention no gauge theory; they move to QICLean with its next pin.

## Main results

* `ReflectionMaximum.le_max` — **the maximum is attained at the empty set or at the whole
  cycle.**
-/

namespace ReflectionMaximum

attribute [local instance] Classical.propDecidable

variable {ℓ : ℕ} [NeZero ℓ]

/-- The half of the cycle that follows the bond `(c, c + 1)`. -/
def IsRight (c x : ZMod (2 * ℓ)) : Prop := (x - c - 1).val < ℓ

/-- The reflection through the centre of the bond `(c, c + 1)`. -/
def reflect (c x : ZMod (2 * ℓ)) : ZMod (2 * ℓ) := 2 * c + 1 - x

/-- The symmetric set that agrees with `S` on the half after the bond. -/
def symmetrize (c : ZMod (2 * ℓ)) (S : Set (ZMod (2 * ℓ))) : Set (ZMod (2 * ℓ)) :=
  {x | if IsRight c x then x ∈ S else reflect c x ∈ S}

omit [NeZero ℓ] in
theorem reflect_reflect (c x : ZMod (2 * ℓ)) : reflect c (reflect c x) = x := by
  unfold reflect
  ring

theorem val_lt (u : ZMod (2 * ℓ)) : u.val < 2 * ℓ := ZMod.val_lt u

theorem val_neg_sub_one (u : ZMod (2 * ℓ)) : (-u - 1).val = 2 * ℓ - 1 - u.val := by
  have hu := val_lt u
  have h : -u - 1 = ((2 * ℓ - 1 - u.val : ℕ) : ZMod (2 * ℓ)) := by
    have h1 : ((2 * ℓ - 1 - u.val + u.val + 1 : ℕ) : ZMod (2 * ℓ)) = 0 := by
      rw [show 2 * ℓ - 1 - u.val + u.val + 1 = 2 * ℓ by omega, ZMod.natCast_self]
    push_cast [ZMod.natCast_zmod_val] at h1
    linear_combination -h1
  rw [h, ZMod.val_natCast_of_lt (by omega)]

theorem isRight_reflect (c x : ZMod (2 * ℓ)) : IsRight c (reflect c x) ↔ ¬ IsRight c x := by
  have h : reflect c x - c - 1 = -(x - c - 1) - 1 := by
    unfold reflect
    ring
  have hx := val_lt (x - c - 1)
  rw [IsRight, IsRight, h, val_neg_sub_one]
  omega

/-- A bond whose ends lie in different halves is fixed by the reflection. -/
theorem add_one_eq_reflect {c x : ZMod (2 * ℓ)} (h : ¬ (IsRight c x ↔ IsRight c (x + 1))) :
    x + 1 = reflect c x := by
  set u := x - c - 1 with hu
  have h1 : x + 1 - c - 1 = u + 1 := by rw [hu]; ring
  have hlt := val_lt u
  have hsum : 2 * u + 2 = 0 := by
    rw [IsRight, IsRight, h1, ← hu] at h
    by_cases hl : u.val + 1 < 2 * ℓ
    · have h2 : (u + 1).val = u.val + 1 := by
        have : u + 1 = ((u.val + 1 : ℕ) : ZMod (2 * ℓ)) := by simp
        rw [this, ZMod.val_natCast_of_lt hl]
      have h3 : u.val + 1 = ℓ := by omega
      have h4 : ((2 * (u.val + 1) : ℕ) : ZMod (2 * ℓ)) = 0 := by rw [h3, ZMod.natCast_self]
      push_cast [ZMod.natCast_zmod_val] at h4
      linear_combination h4
    · have h3 : u.val + 1 = 2 * ℓ := by omega
      have h4 : ((u.val + 1 : ℕ) : ZMod (2 * ℓ)) = 0 := by rw [h3, ZMod.natCast_self]
      push_cast [ZMod.natCast_zmod_val] at h4
      linear_combination 2 * h4
  unfold reflect
  linear_combination hsum - 2 * hu

/-- There is a domain wall of `S` at the bond `(x, x + 1)`. -/
def Wall (S : Set (ZMod (2 * ℓ))) (x : ZMod (2 * ℓ)) : Prop := ¬ (x ∈ S ↔ x + 1 ∈ S)

/-- The number of domain walls. -/
noncomputable def walls (S : Set (ZMod (2 * ℓ))) : ℕ := ∑ x, if Wall S x then 1 else 0

theorem wall_symmetrize_add_le (c : ZMod (2 * ℓ)) (S : Set (ZMod (2 * ℓ))) (x : ZMod (2 * ℓ)) :
    ((if Wall (symmetrize c S) x then 1 else 0) +
      if Wall (symmetrize c (reflect c ⁻¹' S)) x then 1 else 0 : ℕ) ≤
    (if Wall S x then 1 else 0) + if Wall S (2 * c - x) then 1 else 0 := by
  by_cases h : IsRight c x ↔ IsRight c (x + 1)
  · have h1 : reflect c (x + 1) = 2 * c - x := by unfold reflect; ring
    have h2 : 2 * c - x + 1 = reflect c x := by unfold reflect; ring
    by_cases hx : IsRight c x
    · have hx' := h.mp hx
      refine le_of_eq (congrArg₂ _ ?_ ?_)
      · simp only [Wall, symmetrize, Set.mem_ofPred_eq, hx, hx', ite_true]
        congr
      · simp only [Wall, symmetrize, Set.mem_ofPred_eq, hx, hx', ite_true, Set.mem_preimage, h1, h2]
        congr 1
        exact propext (not_congr Iff.comm)
    · have hx' := (not_congr h).mp hx
      rw [add_comm (if Wall S x then 1 else 0)]
      refine le_of_eq (congrArg₂ _ ?_ ?_)
      · simp only [Wall, symmetrize, Set.mem_ofPred_eq, hx, hx', ite_false, h1, h2]
        congr 1
        exact propext (not_congr Iff.comm)
      · simp only [Wall, symmetrize, Set.mem_ofPred_eq, hx, hx', ite_false, Set.mem_preimage,
          reflect_reflect]
        congr
  · have h1 := add_one_eq_reflect h
    have h2 : ∀ T, ¬ Wall (symmetrize c T) x := fun T hT ↦ by
      refine hT ?_
      rw [h1]
      have h3 := isRight_reflect c x
      by_cases hx : IsRight c x
      · have h4 : ¬ IsRight c (reflect c x) := by rw [h3]; exact not_not.mpr hx
        simp [symmetrize, hx, h4, reflect_reflect]
      · simp [symmetrize, hx, h3.mpr hx]
    simp [h2]

theorem not_wall_symmetrize (c : ZMod (2 * ℓ)) (S : Set (ZMod (2 * ℓ))) :
    ¬ Wall (symmetrize c S) c := by
  have h1 : c + 1 = reflect c c := by unfold reflect; ring
  have h2 : IsRight c (c + 1) := by
    have : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
    simpa [IsRight] using this
  have h3 : ¬ IsRight c c := by
    rw [h1, isRight_reflect] at h2
    exact h2
  simp only [Wall, symmetrize, Set.mem_ofPred_eq, h2, h3, ite_true, ite_false, not_not]
  rw [h1]

/-- The two reflections through a domain wall have fewer walls on average. -/
theorem walls_symmetrize_add_lt {c : ZMod (2 * ℓ)} {S : Set (ZMod (2 * ℓ))} (hc : Wall S c) :
    walls (symmetrize c S) + walls (symmetrize c (reflect c ⁻¹' S)) < 2 * walls S := by
  have h1 : ∑ x, (if Wall S (2 * c - x) then 1 else 0 : ℕ) = walls S :=
    (Equiv.subLeft (2 * c)).sum_comp fun x ↦ if Wall S x then 1 else 0
  have h2 : 2 * walls S = ∑ x, ((if Wall S x then 1 else 0) +
      if Wall S (2 * c - x) then 1 else 0 : ℕ) := by
    rw [Finset.sum_add_distrib, h1, walls]
    ring
  rw [h2, walls, walls, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ wall_symmetrize_add_le c S x) ⟨c, Finset.mem_univ _, ?_⟩
  simp [not_wall_symmetrize, hc]

theorem eq_empty_or_univ {S : Set (ZMod (2 * ℓ))} (h : ∀ x, ¬ Wall S x) : S = ∅ ∨ S = Set.univ := by
  have h1 : ∀ (n : ℕ), ((n : ZMod (2 * ℓ)) ∈ S ↔ (0 : ZMod (2 * ℓ)) ∈ S) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← not_not.mp (h n), ih]
  have h2 : ∀ x : ZMod (2 * ℓ), x ∈ S ↔ (0 : ZMod (2 * ℓ)) ∈ S := fun x ↦ by
    have := h1 x.val
    rwa [ZMod.natCast_zmod_val] at this
  by_cases h0 : (0 : ZMod (2 * ℓ)) ∈ S
  · exact Or.inr (Set.eq_univ_of_forall fun x ↦ (h2 x).mpr h0)
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun x hx ↦ h0 ((h2 x).mp hx))

/-- **A nonnegative reflection positive function of the subsets of an even cycle is largest at the
empty set or at the whole cycle.** -/
theorem le_max (F : Set (ZMod (2 * ℓ)) → ℝ) (h0 : ∀ S, 0 ≤ F S)
    (hF : ∀ c S, F S ^ 2 ≤ F (symmetrize c S) * F (symmetrize c (reflect c ⁻¹' S)))
    (S : Set (ZMod (2 * ℓ))) : F S ≤ max (F ∅) (F Set.univ) := by
  obtain ⟨T, hT⟩ := Finite.exists_max F
  obtain ⟨U, hU, hmin⟩ := Set.exists_min_image {U | F U = F T} walls (Set.toFinite _) ⟨T, rfl⟩
  have hU' : F U = F T := hU
  refine (hT S).trans ?_
  rw [← hU']
  by_cases hw : ∀ x, ¬ Wall U x
  · rcases eq_empty_or_univ hw with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · push Not at hw
    obtain ⟨c, hc⟩ := hw
    rcases (h0 U).eq_or_lt with h | hpos
    · rw [← h]
      exact (h0 ∅).trans (le_max_left _ _)
    exfalso
    have h1 := hF c U
    have h2 := hT (symmetrize c U)
    have h3 := hT (symmetrize c (reflect c ⁻¹' U))
    rw [← hU'] at h2 h3
    have h4 : F (symmetrize c U) = F T := by
      rw [← hU']
      nlinarith [h0 (symmetrize c U), h0 (symmetrize c (reflect c ⁻¹' U))]
    have h5 : F (symmetrize c (reflect c ⁻¹' U)) = F T := by
      rw [← hU']
      nlinarith [h0 (symmetrize c U), h0 (symmetrize c (reflect c ⁻¹' U))]
    have h6 := hmin _ h4
    have h7 := hmin _ h5
    have h8 := walls_symmetrize_add_lt hc
    omega

end ReflectionMaximum
