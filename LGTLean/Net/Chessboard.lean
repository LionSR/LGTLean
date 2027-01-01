/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReflectionMaximum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# The chessboard estimate on an even cycle

Let `F` be a nonnegative function of the configurations `f : ℤ/2ℓ → ι` of finitely many symbols on
a cycle of even length that is **reflection positive** for the reflections through the centres of
the bonds: `F(f)² ≤ F(f₊) F(f₋)` for the two symmetric configurations `f₊`, `f₋` that agree with `f`
on one half. Then

`F(f)^{2ℓ} ≤ ∏_x F(f(x), f(x), …, f(x))`

(`ReflectionMaximum.chessboard`): the values at the constant configurations bound all others.

For a system on a cycle of blocks `F(f)` is the expectation value of a product of events `f(x)` in
the blocks `x`, with every second block reflected. The symbols may be configurations themselves, so
that the estimate can be applied in one direction of a torus after the other.

*Proof.* If the values at the constant configurations are positive, divide `F^{2ℓ}` by the
right-hand side. The quotient is reflection positive too, and a maximizer with the least number of
places where the symbol changes is constant. In general add a small number to `F`.

The statements mention no gauge theory; they move to QICLean with `LGTLean.Net.ReflectionMaximum`.
-/

namespace ReflectionMaximum

attribute [local instance] Classical.propDecidable

variable {ℓ : ℕ} [NeZero ℓ] {ι : Type*}

/-- The symmetric configuration that agrees with `f` on the half after the bond `(c, c + 1)`. -/
noncomputable def fold (c : ZMod (2 * ℓ)) (f : ZMod (2 * ℓ) → ι) (x : ZMod (2 * ℓ)) : ι :=
  if IsRight c x then f x else f (reflect c x)

/-- The number of the bonds at which the symbol changes. -/
noncomputable def changes (f : ZMod (2 * ℓ) → ι) : ℕ := ∑ x, if f x ≠ f (x + 1) then 1 else 0

omit [NeZero ℓ] in
theorem fold_reflect (c : ZMod (2 * ℓ)) (f : ZMod (2 * ℓ) → ι) (x : ZMod (2 * ℓ)) :
    fold c (f ∘ reflect c) x = if IsRight c x then f (reflect c x) else f x := by
  unfold fold
  split_ifs
  · rfl
  · rw [Function.comp_apply, reflect_reflect]

theorem change_fold_add_le (c : ZMod (2 * ℓ)) (f : ZMod (2 * ℓ) → ι) (x : ZMod (2 * ℓ)) :
    ((if fold c f x ≠ fold c f (x + 1) then 1 else 0) +
      if fold c (f ∘ reflect c) x ≠ fold c (f ∘ reflect c) (x + 1) then 1 else 0 : ℕ) ≤
    (if f x ≠ f (x + 1) then 1 else 0) +
      if f (2 * c - x) ≠ f (2 * c - x + 1) then 1 else 0 := by
  have h1 : reflect c (x + 1) = 2 * c - x := by unfold reflect; ring
  have h2 : 2 * c - x + 1 = reflect c x := by unfold reflect; ring
  by_cases h : IsRight c x ↔ IsRight c (x + 1)
  · rw [fold_reflect, fold_reflect, fold, fold, h1, h2]
    by_cases hx : IsRight c x
    · simp only [hx, h.mp hx, ite_true, ne_comm (a := f (reflect c x)), le_refl]
    · simp only [hx, (not_congr h).mp hx, ite_false, ne_comm (a := f (reflect c x))]
      rw [add_comm]
  · have h3 := add_one_eq_reflect h
    have h4 : ∀ g : ZMod (2 * ℓ) → ι, fold c g x = fold c g (x + 1) := fun g ↦ by
      have h5 := isRight_reflect c x
      rw [h3, fold, fold, reflect_reflect]
      by_cases hx : IsRight c x <;> simp [h5, hx]
    simp [← h4]

theorem fold_apply_eq (c : ZMod (2 * ℓ)) (f : ZMod (2 * ℓ) → ι) :
    fold c f c = fold c f (c + 1) := by
  have h1 : c + 1 = reflect c c := by unfold reflect; ring
  have h5 := isRight_reflect c c
  rw [h1, fold, fold, reflect_reflect]
  by_cases hx : IsRight c c <;> simp [h5, hx]

/-- The two reflections through a bond at which the symbol changes have fewer changes on
average. -/
theorem changes_fold_add_lt {c : ZMod (2 * ℓ)} {f : ZMod (2 * ℓ) → ι} (hc : f c ≠ f (c + 1)) :
    changes (fold c f) + changes (fold c (f ∘ reflect c)) < 2 * changes f := by
  have h1 : ∑ x, (if f (2 * c - x) ≠ f (2 * c - x + 1) then 1 else 0 : ℕ) = changes f :=
    (Equiv.subLeft (2 * c)).sum_comp fun x ↦ if f x ≠ f (x + 1) then 1 else 0
  have h2 : 2 * changes f = ∑ x, ((if f x ≠ f (x + 1) then 1 else 0) +
      if f (2 * c - x) ≠ f (2 * c - x + 1) then 1 else 0 : ℕ) := by
    rw [Finset.sum_add_distrib, h1, changes]
    ring
  rw [h2, changes, changes, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ change_fold_add_le c f x) ⟨c, Finset.mem_univ _, ?_⟩
  simp [← fold_apply_eq, hc]

theorem eq_const_of_forall {f : ZMod (2 * ℓ) → ι} (h : ∀ x, f x = f (x + 1)) (x : ZMod (2 * ℓ)) :
    f x = f 0 := by
  have h1 : ∀ k : ℕ, f (k : ZMod (2 * ℓ)) = f 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← h, ih]
  have h2 := h1 x.val
  rwa [ZMod.natCast_zmod_val] at h2

/-- A product over the two folded configurations. -/
theorem prod_fold_mul (z : ι → ℝ) (c : ZMod (2 * ℓ)) (f : ZMod (2 * ℓ) → ι) :
    (∏ x, z (fold c f x)) * ∏ x, z (fold c (f ∘ reflect c) x) = (∏ x, z (f x)) ^ 2 := by
  have h1 : ∏ x, z (f (reflect c x)) = ∏ x, z (f x) :=
    (Equiv.subLeft (2 * c + 1)).prod_comp fun x ↦ z (f x)
  rw [sq]
  nth_rewrite 2 [← h1]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [fold_reflect, fold]
  split_ifs
  · rfl
  · rw [mul_comm]

variable [Finite ι]

/-- The chessboard estimate for a function that is positive at the constant configurations. -/
theorem chessboard_of_pos (F : (ZMod (2 * ℓ) → ι) → ℝ) (h0 : ∀ f, 0 ≤ F f)
    (hpos : ∀ i, 0 < F fun _ ↦ i)
    (hF : ∀ c f, F f ^ 2 ≤ F (fold c f) * F (fold c (f ∘ reflect c))) (f : ZMod (2 * ℓ) → ι) :
    F f ^ (2 * ℓ) ≤ ∏ x, F fun _ ↦ f x := by
  set z : ι → ℝ := fun i ↦ F fun _ ↦ i with hz
  set Z : (ZMod (2 * ℓ) → ι) → ℝ := fun f ↦ ∏ x, z (f x) with hZ
  have hZpos : ∀ f, 0 < Z f := fun f ↦ Finset.prod_pos fun x _ ↦ hpos _
  set H : (ZMod (2 * ℓ) → ι) → ℝ := fun f ↦ F f ^ (2 * ℓ) / Z f with hH
  have hH0 : ∀ f, 0 ≤ H f := fun f ↦ div_nonneg (pow_nonneg (h0 f) _) (hZpos f).le
  have hHF : ∀ c f, H f ^ 2 ≤ H (fold c f) * H (fold c (f ∘ reflect c)) := fun c f ↦ by
    simp only [hH]
    rw [div_pow, div_mul_div_comm, prod_fold_mul z c f, ← mul_pow, ← pow_mul, mul_comm (2 * ℓ) 2,
      pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (hF c f) _) (sq_nonneg _)
  have hconst : ∀ i, H (fun _ ↦ i) = 1 := fun i ↦ by
    simp only [hH, hZ, hz, Finset.prod_const, Finset.card_univ, ZMod.card]
    exact div_self (pow_pos (hpos i) _).ne'
  -- a maximizer with the least number of changes
  have : Nonempty (ZMod (2 * ℓ) → ι) := ⟨f⟩
  obtain ⟨T, hT⟩ := Finite.exists_max H
  obtain ⟨U, hU, hmin⟩ := Set.exists_min_image {U | H U = H T} changes (Set.toFinite _) ⟨T, rfl⟩
  have hU' : H U = H T := hU
  have hle : H T ≤ 1 := by
    by_cases hw : ∀ x, U x = U (x + 1)
    · have h1 : U = fun _ ↦ U 0 := funext (eq_const_of_forall hw)
      rw [← hU', h1, hconst]
    · push Not at hw
      obtain ⟨c, hc⟩ := hw
      have hTpos : 0 < H T := by
        have h1 := hT fun _ ↦ f 0
        rw [hconst] at h1
        linarith
      exfalso
      have h1 := hHF c U
      have h2 := hT (fold c U)
      have h3 := hT (fold c (U ∘ reflect c))
      rw [hU'] at h1
      have h4 : H (fold c U) = H T := by
        nlinarith [hH0 (fold c U), hH0 (fold c (U ∘ reflect c))]
      have h5 : H (fold c (U ∘ reflect c)) = H T := by
        nlinarith [hH0 (fold c U), hH0 (fold c (U ∘ reflect c))]
      have h6 := hmin _ h4
      have h7 := hmin _ h5
      have h8 := changes_fold_add_lt hc
      omega
  exact (div_le_one (hZpos f)).1 ((hT f).trans hle)

/-- **The chessboard estimate on an even cycle.** -/
theorem chessboard (F : (ZMod (2 * ℓ) → ι) → ℝ) (h0 : ∀ f, 0 ≤ F f)
    (hF : ∀ c f, F f ^ 2 ≤ F (fold c f) * F (fold c (f ∘ reflect c))) (f : ZMod (2 * ℓ) → ι) :
    F f ^ (2 * ℓ) ≤ ∏ x, F fun _ ↦ f x := by
  have key : ∀ ε : ℝ, 0 < ε → F f ^ (2 * ℓ) ≤ ∏ x, ((F fun _ ↦ f x) + ε) := fun ε hε ↦ by
    refine (pow_le_pow_left₀ (h0 f) (by linarith) _).trans (chessboard_of_pos (fun f ↦ F f + ε)
      (fun f ↦ by linarith [h0 f]) (fun i ↦ by linarith [h0 fun _ ↦ i]) (fun c f ↦ ?_) f)
    set a := F (fold c f)
    set b := F (fold c (f ∘ reflect c))
    have h1 : 2 * F f ≤ a + b := by
      refine le_of_sq_le_sq ?_ (add_nonneg (h0 _) (h0 _))
      nlinarith [hF c f, sq_nonneg (a - b)]
    nlinarith [hF c f]
  have hc : Continuous fun ε : ℝ ↦ ∏ x, ((F fun _ ↦ f x) + ε) := by fun_prop
  have h1 := hc.tendsto 0
  simp only [add_zero] at h1
  refine ge_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  exact Filter.eventually_of_mem self_mem_nhdsWithin key

end ReflectionMaximum
