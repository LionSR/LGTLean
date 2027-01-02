/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Chessboard

/-!
# The chessboard estimate on a torus

Let a function `F ≥ 0` of the configurations `f : ∏_{i ∈ I} ℤ/2ℓᵢ → ι` on a torus with a length for
each direction satisfy the reflection inequality
`F(f)² ≤ F(f_+) F(f_-)` for the reflections through the centres of the bonds `(c, c + 1)` of every
direction `i ∈ I`, where `f_±` are the symmetric configurations that agree with `f` on one half and
on the other half, respectively. Then

`F(f)^N ≤ ∏_b F(constant configuration f(b))`, `N` the number of the points,
(`ReflectionMaximum.chessboard_torus`).

*Proof.* Apply the estimate on an even cycle (`ReflectionMaximum.chessboard`) in one direction after
the other. The symbol at a place of the cycle is the slice of the configuration there.
-/

namespace ReflectionMaximum

open Finset Function

variable {ι I : Type*} [DecidableEq I] {ℓ : I → ℕ} [∀ i, NeZero (ℓ i)]

/-- The reflection of a torus in the direction `i` through the centre of the bond `(c, c + 1)`. -/
def reflectAt (i : I) (c : ZMod (2 * ℓ i)) (b : (i : I) → ZMod (2 * ℓ i)) :
    (i : I) → ZMod (2 * ℓ i) :=
  update b i (reflect c (b i))

open scoped Classical in
/-- The symmetric configuration that agrees with `f` on the half after the bond `(c, c + 1)` in the
direction `i`. -/
noncomputable def foldAt (i : I) (c : ZMod (2 * ℓ i)) (f : ((i : I) → ZMod (2 * ℓ i)) → ι)
    (b : (i : I) → ZMod (2 * ℓ i)) : ι :=
  if IsRight c (b i) then f b else f (reflectAt i c b)

/-- The point with the coordinates of `y` in the directions of `J` and those of `b` in the
others. -/
def mixAt (J : Finset I) (y b : (i : I) → ZMod (2 * ℓ i)) (i : I) : ZMod (2 * ℓ i) :=
  if i ∈ J then y i else b i

omit [∀ i, NeZero (ℓ i)] in
theorem mixAt_insert {J : Finset I} {i : I} (hi : i ∉ J) (y b : (i : I) → ZMod (2 * ℓ i))
    (z : ZMod (2 * ℓ i)) : mixAt (insert i J) (update y i z) b = mixAt J y (update b i z) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [mixAt, hi]
  · simp [mixAt, hj]

theorem prod_prod_update [Fintype I] (i : I) (g : ((i : I) → ZMod (2 * ℓ i)) → ℝ) :
    ∏ y, ∏ z, g (update y i z) = (∏ y, g y) ^ (2 * ℓ i) := by
  have h : Involutive fun p : ((i : I) → ZMod (2 * ℓ i)) × ZMod (2 * ℓ i) ↦
      (update p.1 i p.2, p.1 i) :=
    fun p ↦ by simp
  rw [← Fintype.prod_prod_type' fun y z ↦ g (update y i z),
    show (∏ p : ((i : I) → ZMod (2 * ℓ i)) × ZMod (2 * ℓ i), g (update p.1 i p.2)) =
        ∏ p : ((i : I) → ZMod (2 * ℓ i)) × ZMod (2 * ℓ i), g p.1 from
      Equiv.prod_comp h.toPerm fun p : ((i : I) → ZMod (2 * ℓ i)) × ZMod (2 * ℓ i) ↦ g p.1,
    Fintype.prod_prod_type]
  simp [prod_pow, ZMod.card]

/-- The chessboard estimate in one direction. -/
theorem chessboard_direction [Finite I] [Finite ι] (F : (((i : I) → ZMod (2 * ℓ i)) → ι) → ℝ)
    (h0 : ∀ f, 0 ≤ F f)
    (hF : ∀ i c f, F f ^ 2 ≤ F (foldAt i c f) * F (foldAt i c (f ∘ reflectAt i c))) (i : I)
    (f : ((i : I) → ZMod (2 * ℓ i)) → ι) :
    F f ^ (2 * ℓ i) ≤ ∏ z, F fun b ↦ f (update b i z) := by
  set G : (ZMod (2 * ℓ i) → ((i : I) → ZMod (2 * ℓ i)) → ι) → ℝ := fun h ↦
    F fun b ↦ h (b i) (update b i 0) with hG
  have h := chessboard G (fun h ↦ h0 _) (fun c h ↦ ?_) fun z b ↦ f (update b i z)
  · simpa [hG] using h
  · refine (hF i c _).trans_eq (congrArg₂ (fun u v ↦ F u * F v) ?_ ?_) <;> funext b
    · simp only [foldAt, fold, reflectAt, update_self, update_idem]
      split_ifs <;> rfl
    · simp only [foldAt, fold, reflectAt, comp_apply, update_self, update_idem]
      split_ifs <;> rfl

/-- **The chessboard estimate on a torus.** -/
theorem chessboard_torus [Fintype I] [Finite ι] (F : (((i : I) → ZMod (2 * ℓ i)) → ι) → ℝ)
    (h0 : ∀ f, 0 ≤ F f)
    (hF : ∀ i c f, F f ^ 2 ≤ F (foldAt i c f) * F (foldAt i c (f ∘ reflectAt i c)))
    (f : ((i : I) → ZMod (2 * ℓ i)) → ι) :
    F f ^ Fintype.card ((i : I) → ZMod (2 * ℓ i)) ≤ ∏ y, F fun _ ↦ f y := by
  have key : ∀ J : Finset I,
      F f ^ Fintype.card ((i : I) → ZMod (2 * ℓ i)) ≤ ∏ y, F fun b ↦ f (mixAt J y b) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty =>
      have h : ∀ y b : (i : I) → ZMod (2 * ℓ i), mixAt ∅ y b = b := fun y b ↦ by
        simp [mixAt, funext_iff]
      simp [h, prod_const, card_univ]
    | insert i J hi ih =>
      refine ih.trans (le_of_pow_le_pow_left₀ (n := 2 * ℓ i)
        (mul_ne_zero two_ne_zero (NeZero.ne (ℓ i))) (prod_nonneg fun y _ ↦ h0 _) ?_)
      rw [← prod_pow, ← prod_prod_update i fun y ↦ F fun b ↦ f (mixAt (insert i J) y b)]
      refine prod_le_prod₀ (fun y _ ↦ pow_nonneg (h0 _) _) fun y _ ↦ ?_
      simp only [mixAt_insert hi]
      exact chessboard_direction F h0 hF i fun b ↦ f (mixAt J y b)
  have h : ∀ y b : (i : I) → ZMod (2 * ℓ i), mixAt univ y b = y := fun y b ↦ by
    simp [mixAt, funext_iff]
  have hk := key univ
  simp only [h] at hk
  exact hk

end ReflectionMaximum
