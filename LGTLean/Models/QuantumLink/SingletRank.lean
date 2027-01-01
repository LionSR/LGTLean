/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.SingletColumns

/-!
# The rank of the short singlet scars on lattices of width four

The source is Sau, Stornati, Banerjee and Sen, arXiv:2311.06773v1, `main.tex`, on the spin-1/2
`U(1)` quantum link model on an `Lx × Ly` torus. On the configurations in which all plaquettes of
one sublattice are flippable, these active plaquettes are spins 1/2, clockwise or counterclockwise
(`Active`; a configuration is the set of the counterclockwise ones). A **short singlet scar** is a
product of singlets (line 466) on a covering of the active plaquettes by parallel dimers in strips
of width two, vertical or horizontal (lines 505-519). The source says (lines 519-522): "For a
`(4,4)` lattice, 10 out of 12 such dimer coverings are linearly independent scars while the number
appears to be `3 + 2^{Lx/2+1}` for `Lx > 4`", for `Ly = 4`. Both numbers are proved here:

* `finrank_shortSinglets`: **the span has the dimension `3 + 2 ^ (Lx / 2 + 1)` for every even
  `Lx ≥ 6`**;
* `finrank_shortSinglets_four`: it has the dimension `10` for `Lx = 4`.

The vectors are `shortSinglets`, all products for `verticalCovering` and `horizontalCovering`. The
factors `1 / √2` are omitted and the singlets go from even to odd columns; both change the vectors
only by nonzero factors. The number of different coverings is not used. That the products are
eigenvectors of `O_kin` and `O_pot` is in `ShortSinglets.lean` for the coverings by vertical strips
that begin at even columns, and is not repeated for the others.

**Proof.** Each column has two active plaquettes, so a configuration is a word of pairs of spins
(`toColumns`). In these terms the coverings are those of `SingletColumns.lean`
(`shortSinglets_eq`), where the ranks are computed. On the `4 × 4` torus one combination of the four
wrapping coverings is a combination of vertical ones (`four_relation`).
-/

open Finset Module

noncomputable section

namespace LGT.QuantumLink

open Columns

/-! ### The lattice of four columns -/

section Four

instance : Fact (2 ∣ 4) := ⟨by decide⟩

/-- The integer value of `wrapping` on four columns. -/
def wrappingInt (i j : ZMod 2) (τ : Config 4) : ℤ :=
  ∏ x : Left 4 0, (up (pick i (τ x.val)) - up (pick j (τ (x.val + 1)))) *
    (up (pick (i + 1) (τ x.val)) - up (pick (j + 1) (τ (x.val - 1))))

/-- The integer value of `vertical` on four columns, with the same way of joining in all strips. -/
def verticalInt (d : ZMod 2) (e : ZMod 2) (τ : Config 4) : ℤ :=
  ∏ x : Left 4 d, pairing e (τ x.val) (τ (x.val + 1))

/-- **The additional relation on the `4 × 4` torus.** -/
theorem four_relation : ∀ τ : Config 4,
    wrappingInt 0 0 τ - wrappingInt 0 1 τ - wrappingInt 1 0 τ + wrappingInt 1 1 τ =
      verticalInt 0 0 τ - verticalInt 0 1 τ + verticalInt 1 0 τ - verticalInt 1 1 τ := by
  decide +kernel

/-- Three configurations on which all vertical coverings vanish. -/
def fourTest : Fin 3 → Config 4 :=
  ![![(true, true), (false, true), (false, false), (true, false)],
    ![(true, true), (true, false), (false, false), (false, true)],
    ![(true, false), (true, true), (false, true), (false, false)]]

theorem four_vertical : ∀ (k : Fin 3) (d : ZMod 2) (e : Left 4 d → ZMod 2),
    ∏ x : Left 4 d, pairing (e x) (fourTest k x.val) (fourTest k (x.val + 1)) = 0 := by
  decide +kernel

theorem four_wrapping : ∀ k : Fin 3, (wrappingInt 0 0 (fourTest k), wrappingInt 0 1 (fourTest k),
    wrappingInt 1 0 (fourTest k)) = (![(1, 0, 1), (0, 1, 0), (0, 0, 1)] : Fin 3 → ℤ × ℤ × ℤ) k := by
  decide +kernel

end Four

/-! ### The coverings on the torus -/

variable {M N : ℕ} [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)] {c : ZMod 2}

/-- One step up or down. -/
def step (N : ℕ) (i : ZMod 2) : ZMod N := if i = 0 then 1 else -1

theorem cast_add_step (y : ZMod N) (i : ZMod 2) :
    (ZMod.cast (y + step N i) : ZMod 2) = ZMod.cast y + 1 := by
  rw [step]
  split_ifs
  · exact cast_add_one y
  · rw [← sub_eq_add_neg]; exact cast_sub_one y

theorem cast_sub_step (y : ZMod N) (i : ZMod 2) :
    (ZMod.cast (y - step N i) : ZMod 2) = ZMod.cast y + 1 := by
  rw [step]
  split_ifs
  · exact cast_sub_one y
  · rw [sub_neg_eq_add]; exact cast_add_one y

omit hM hN in
theorem checkerboard_of_cast {x x' : ZMod M} {y y' : ZMod N} (h : checkerboard (x, y) = c)
    (hx : (ZMod.cast x' : ZMod 2) = ZMod.cast x + 1)
    (hy : (ZMod.cast y' : ZMod 2) = ZMod.cast y + 1) : checkerboard (x', y') = c := by
  rw [← h, checkerboard, checkerboard, hx, hy]
  linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)

/-- **The coverings by parallel dimers in vertical strips of width two.** The strips begin at the
columns of the parity `d`. In the strip that begins at the column `x` every dimer goes from
`(x, y)` to `(x + 1, y + 1)` for `e x = 0`, and to `(x + 1, y - 1)` for `e x = 1`. This is the map
to the other end of the dimer. -/
def verticalCovering (d : ZMod 2) (e : ZMod M → ZMod 2) (a : Active M N c) : Active M N c :=
  if (ZMod.cast a.val.1 : ZMod 2) = d then
    ⟨(a.val.1 + 1, a.val.2 + step N (e a.val.1)),
      checkerboard_of_cast a.property (cast_add_one _) (cast_add_step _ _)⟩
  else ⟨(a.val.1 - 1, a.val.2 - step N (e (a.val.1 - 1))),
      checkerboard_of_cast a.property (cast_sub_one _) (cast_sub_step _ _)⟩

/-- **The coverings by parallel dimers in horizontal strips of width two**, with the two directions
exchanged. -/
def horizontalCovering (d : ZMod 2) (e : ZMod N → ZMod 2) (a : Active M N c) : Active M N c :=
  if (ZMod.cast a.val.2 : ZMod 2) = d then
    ⟨(a.val.1 + step M (e a.val.2), a.val.2 + 1),
      checkerboard_of_cast a.property (cast_add_step _ _) (cast_add_one _)⟩
  else ⟨(a.val.1 - step M (e (a.val.2 - 1)), a.val.2 - 1),
      checkerboard_of_cast a.property (cast_sub_step _ _) (cast_sub_one _)⟩

variable [NeZero M] [NeZero N]

/-- **The product of singlets** `|↑↓⟩ - |↓↑⟩` on the dimers of a covering, the first spin being that
in the even column. The factors `1 / √2` are omitted. -/
def singletProduct (p : Active M N c → Active M N c) (σ : Finset (Active M N c)) : ℂ :=
  ∏ a with (ZMod.cast a.val.1 : ZMod 2) = 0,
    ((if a ∈ σ then 1 else 0) - if p a ∈ σ then 1 else 0)

/-- **The short singlet scars** of one sublattice: the products of singlets for all coverings. -/
def shortSinglets (M N : ℕ) [Fact (2 ∣ M)] [Fact (2 ∣ N)] [NeZero M] [NeZero N] (c : ZMod 2) :
    Set (Finset (Active M N c) → ℂ) :=
  {ψ | ∃ d e, ψ = singletProduct (verticalCovering d e)} ∪
    {ψ | ∃ d e, ψ = singletProduct (horizontalCovering d e)}

/-! ### Width four -/

/-- The row of the first active plaquette of a column, for the parity `ρ`. -/
def baseRow (ρ : ZMod 2) : ZMod 4 := if ρ = 0 then 0 else 1

/-- The distance of the two active plaquettes in a column. -/
def offset (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 2

theorem cast_row : ∀ ρ b : ZMod 2, (ZMod.cast (baseRow ρ + offset b) : ZMod 2) = ρ := by decide

/-- The two active plaquettes of the column `x`. -/
def site (c : ZMod 2) (x : ZMod M) (b : ZMod 2) : Active M 4 c :=
  ⟨(x, baseRow (ZMod.cast x + c) + offset b), by
    rw [checkerboard, cast_row, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩

omit hM [NeZero M] in
theorem exists_site (a : Active M 4 c) : ∃ b, a = site c a.val.1 b := by
  obtain ⟨⟨x, y⟩, h⟩ := a
  have h1 : ∀ (y : ZMod 4) (r c : ZMod 2), r + ZMod.cast y = c →
      ∃ b, y = baseRow (r + c) + offset b := by decide
  obtain ⟨b, hb⟩ := h1 y (ZMod.cast x) c h
  exact ⟨b, Subtype.ext (Prod.ext rfl hb)⟩

theorem offset_injective : ∀ b b' : ZMod 2, offset b = offset b' → b = b' := by decide

omit hM [NeZero M] in
theorem site_injective {x x' : ZMod M} {b b' : ZMod 2} (h : site c x b = site c x' b') :
    x = x' ∧ b = b' := by
  have h1 := congrArg Subtype.val h
  simp only [site, Prod.mk.injEq] at h1
  obtain ⟨rfl, h2⟩ := h1
  exact ⟨rfl, offset_injective _ _ (add_left_cancel h2)⟩

/-- The configurations of the active plaquettes as configurations of columns. -/
def toColumns (c : ZMod 2) : Finset (Active M 4 c) ≃ Config M where
  toFun σ x := (decide (site c x 0 ∈ σ), decide (site c x 1 ∈ σ))
  invFun τ := univ.filter fun a ↦ ∃ b, a = site c a.val.1 b ∧ pick b (τ a.val.1) = true
  left_inv σ := by
    ext a
    obtain ⟨b, hb⟩ := exists_site a
    have h (b : ZMod 2) (x : ZMod M) :
        pick b (decide (site c x 0 ∈ σ), decide (site c x 1 ∈ σ)) = decide (site c x b ∈ σ) := by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;> simp [pick]
    simp only [mem_filter, mem_univ, true_and, h, decide_eq_true_eq]
    constructor
    · rintro ⟨b', h1, h2⟩
      rwa [h1]
    · intro h1
      exact ⟨b, hb, hb ▸ h1⟩
  right_inv τ := by
    have h (x : ZMod M) (b : ZMod 2) : (∃ b', site c x b = site c x b' ∧ pick b' (τ x) = true) ↔
        pick b (τ x) = true := by
      constructor
      · rintro ⟨b', h1, h2⟩
        rwa [(site_injective h1).2]
      · exact fun h ↦ ⟨b, rfl, h⟩
    funext x
    have h0 := h x 0
    have h1 := h x 1
    simp only [mem_filter, mem_univ, true_and]
    refine Prod.ext ?_ ?_
    · rw [Bool.eq_iff_iff]
      simpa [site, pick] using h0
    · rw [Bool.eq_iff_iff]
      simpa [site, pick] using h1

omit hM in
theorem up_toColumns (σ : Finset (Active M 4 c)) (x : ZMod M) (b : ZMod 2) :
    (if site c x b ∈ σ then 1 else 0 : ℂ) = (up (pick b (toColumns c σ x)) : ℤ) := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
    simp only [toColumns, Equiv.coe_fn_mk, pick, up] <;> split_ifs <;> simp_all

theorem prod_zmod_two {α : Type*} [CommMonoid α] (f : ZMod 2 → α) : ∏ b, f b = f 0 * f 1 :=
  Fin.prod_univ_two f

omit hM in
/-- The product of singlets, column by column. -/
theorem singletProduct_eq (p : Active M 4 c → Active M 4 c) (σ : Finset (Active M 4 c))
    (n : ZMod M → ZMod 2 → ZMod M) (l : ZMod M → ZMod 2 → ZMod 2)
    (hp : ∀ x : ZMod M, (ZMod.cast x : ZMod 2) = 0 → ∀ b, p (site c x b) = site c (n x b) (l x b)) :
    singletProduct p σ = ((∏ x : Left M 0,
      (up (pick 0 (toColumns c σ x.val)) - up (pick (l x.val 0) (toColumns c σ (n x.val 0)))) *
      (up (pick 1 (toColumns c σ x.val)) - up (pick (l x.val 1) (toColumns c σ (n x.val 1)))) :
        ℤ) : ℂ) := by
  have h1 : singletProduct p σ = ∏ x : Left M 0, ∏ b : ZMod 2,
      ((if site c x.val b ∈ σ then 1 else 0) - if p (site c x.val b) ∈ σ then 1 else 0 : ℂ) := by
    rw [← Fintype.prod_prod_type', singletProduct]
    symm
    refine prod_bij (fun u _ ↦ site c u.1.val u.2)
      (fun u _ ↦ mem_filter.2 ⟨mem_univ _, u.1.property⟩)
      (fun u _ v _ h ↦ ?_) (fun a ha ↦ ?_) fun _ _ ↦ rfl
    · obtain ⟨h2, h3⟩ := site_injective h
      exact Prod.ext (Subtype.ext h2) h3
    · obtain ⟨b, hb⟩ := exists_site a
      exact ⟨(⟨a.val.1, (mem_filter.1 ha).2⟩, b), mem_univ _, hb.symm⟩
  rw [h1]
  push_cast
  refine prod_congr rfl fun x _ ↦ ?_
  rw [prod_zmod_two, hp _ x.property, hp _ x.property]
  simp only [up_toColumns]

/-- The parity that determines the rows of the active plaquettes in a column. -/
def rowParity (c : ZMod 2) (x : ZMod M) : ZMod 2 := ZMod.cast x + c

theorem row_add_step : ∀ ρ b i : ZMod 2, baseRow ρ + offset b + step 4 i =
    baseRow (ρ + 1) + offset (b + (i + ρ)) := by decide

theorem row_sub_step : ∀ ρ b i : ZMod 2, baseRow ρ + offset b - step 4 i =
    baseRow (ρ + 1) + offset (b + (i + (ρ + 1))) := by decide

theorem prod_shift (f : ZMod M → ℤ) :
    ∏ x : Left M 0, f (x.val - 1) = ∏ y : Left M 1, f y.val :=
  Fintype.prod_equiv ⟨fun x ↦ ⟨x.val - 1, by rw [cast_sub_one, x.property]; decide⟩,
    fun y ↦ ⟨y.val + 1, by rw [cast_add_one, y.property]; decide⟩,
    fun x ↦ Subtype.ext (sub_add_cancel _ _), fun x ↦ Subtype.ext (add_sub_cancel_right _ _)⟩
    _ _ fun x ↦ rfl

theorem pairing_comm : ∀ (i : ZMod 2) (p q : Bool × Bool), pairing i p q = pairing i q p := by
  decide

theorem pairing_eq : ∀ (i : ZMod 2) (p q : Bool × Bool),
    (up (pick 0 p) - up (pick (0 + i) q)) * (up (pick 1 p) - up (pick (1 + i) q)) =
      pairing i p q := by decide

/-- The vertical coverings in terms of the columns. -/
theorem singletProduct_vertical (d : ZMod 2) (e : ZMod M → ZMod 2) (σ : Finset (Active M 4 c)) :
    singletProduct (verticalCovering d e) σ =
      vertical d (fun x ↦ e x.val + rowParity c x.val) (toColumns c σ) := by
  rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) d with rfl | rfl
  · rw [singletProduct_eq _ σ (fun x _ ↦ x + 1) (fun x b ↦ b + (e x + rowParity c x))
      fun x hx b ↦ ?_]
    · simp only [pairing_eq]
      rfl
    · rw [verticalCovering, ite_eq_left
        (show (ZMod.cast (site c x b).val.1 : ZMod 2) = 0 from hx)]
      refine Subtype.ext (Prod.ext rfl ?_)
      dsimp only [site]
      rw [row_add_step, cast_add_one, rowParity, add_right_comm]
  · rw [singletProduct_eq _ σ (fun x _ ↦ x - 1)
      (fun x b ↦ b + (e (x - 1) + rowParity c (x - 1))) fun x hx b ↦ ?_]
    · simp only [pairing_eq]
      rw [vertical]
      congr 1
      refine Eq.trans ?_ (prod_shift fun y ↦ pairing (e y + rowParity c y) (toColumns c σ y)
        (toColumns c σ (y + 1)))
      exact prod_congr rfl fun x _ ↦ by rw [sub_add_cancel, pairing_comm]
    · rw [verticalCovering, ite_eq_right (by dsimp only [site]; rw [hx]; decide)]
      refine Subtype.ext (Prod.ext rfl ?_)
      dsimp only [site]
      rw [row_sub_step, rowParity, cast_sub_one, add_right_comm]

/-- The direction of the dimer of the plaquette `b` of an even column in a horizontal covering. -/
def direction (c d : ZMod 2) (e : ZMod 4 → ZMod 2) (b : ZMod 2) : ZMod 2 :=
  if c = d then e (baseRow c + offset b) else e (baseRow c + offset b - 1) + 1

theorem exists_direction : ∀ c d s₀ s₁ : ZMod 2, ∃ e, direction c d e 0 = s₀ ∧
    direction c d e 1 = s₁ := by decide +kernel

omit hM [NeZero M] in
theorem step_add_one (i : ZMod 2) : step M (i + 1) = -step M i := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) i with rfl | rfl
  · simp [step]
  · simp [step, show (1 : ZMod 2) + 1 = 0 by decide]

omit [NeZero M] in
theorem horizontal_site (d : ZMod 2) (e : ZMod 4 → ZMod 2) (x : ZMod M)
    (hx : (ZMod.cast x : ZMod 2) = 0) (b : ZMod 2) :
    horizontalCovering d e (site c x b) = site c (x + step M (direction c d e b)) (b + d) := by
  have h1 : ∀ c b : ZMod 2, baseRow c + offset b + 1 = baseRow (1 + c) + offset (b + c) := by decide
  have h2 : ∀ c d b : ZMod 2, c ≠ d →
      baseRow c + offset b - 1 = baseRow (1 + c) + offset (b + d) := by decide
  have hrow : (site c x b).val.2 = baseRow c + offset b := by
    dsimp only [site]; rw [hx, zero_add]
  have hcast : (ZMod.cast (site c x b).val.2 : ZMod 2) = c := by rw [hrow, cast_row]
  by_cases hcd : c = d
  · subst hcd
    rw [horizontalCovering, ite_eq_left hcast]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      rw [hrow, direction, ite_eq_left rfl]
      rfl
    · dsimp only
      rw [hrow, h1]
      dsimp only [site]
      rw [cast_add_step, hx, zero_add]
  · rw [horizontalCovering, ite_eq_right (by rw [hcast]; exact hcd)]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      rw [hrow, direction, ite_eq_right hcd, step_add_one, ← sub_eq_add_neg]
      rfl
    · dsimp only
      rw [hrow, h2 c d b hcd]
      dsimp only [site]
      rw [cast_add_step, hx, zero_add]

/-- The horizontal coverings in terms of the columns: two of them are vertical coverings, the other
two wind around the torus. -/
theorem singletProduct_horizontal (d : ZMod 2) (e : ZMod 4 → ZMod 2)
    (σ : Finset (Active M 4 c)) : singletProduct (horizontalCovering d e) σ =
      if direction c d e 0 = 0 then
        if direction c d e 1 = 0 then vertical 0 (fun _ ↦ d) (toColumns c σ)
        else wrapping 0 d (toColumns c σ)
      else if direction c d e 1 = 0 then wrapping 1 (d + 1) (toColumns c σ)
        else vertical 1 (fun _ ↦ d) (toColumns c σ) := by
  rw [singletProduct_eq _ σ (fun x b ↦ x + step M (direction c d e b)) (fun _ b ↦ b + d)
    (horizontal_site d e)]
  have hs0 : step M 0 = 1 := rfl
  have hs1 : step M 1 = -1 := rfl
  have hw : ∀ (d : ZMod 2) (p q r : Bool × Bool),
      (up (pick 0 p) - up (pick (0 + d) q)) * (up (pick 1 p) - up (pick (1 + d) r)) =
        (up (pick 1 p) - up (pick (d + 1) r)) *
          (up (pick (1 + 1) p) - up (pick (d + 1 + 1) q)) := by decide
  have hw0 : ∀ (d : ZMod 2) (p q r : Bool × Bool),
      (up (pick 0 p) - up (pick (0 + d) q)) * (up (pick 1 p) - up (pick (1 + d) r)) =
        (up (pick 0 p) - up (pick d q)) * (up (pick (0 + 1) p) - up (pick (d + 1) r)) := by decide
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (direction c d e 0) with h0 | h0 <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (direction c d e 1) with h1 | h1 <;>
      simp only [h0, h1, hs0, hs1, ite_true, one_ne_zero, ite_false, ← sub_eq_add_neg]
  · simp only [pairing_eq]
    rfl
  · rw [wrapping]
    exact congrArg _ (prod_congr rfl fun x _ ↦ hw0 _ _ _ _)
  · rw [wrapping]
    exact congrArg _ (prod_congr rfl fun x _ ↦ hw _ _ _ _)
  · simp only [pairing_eq]
    rw [vertical]
    congr 1
    refine Eq.trans ?_ (prod_shift fun y ↦ pairing d (toColumns c σ y) (toColumns c σ (y + 1)))
    exact prod_congr rfl fun x _ ↦ by rw [sub_add_cancel, pairing_comm]

/-- The short singlet scars in terms of the columns. -/
theorem shortSinglets_eq (M : ℕ) [Fact (2 ∣ M)] [NeZero M] (c : ZMod 2) : shortSinglets M 4 c =
    (LinearEquiv.funCongrLeft ℂ ℂ (toColumns (M := M) c)) ''
      (Set.range (vertical 0) ∪ Set.range (vertical 1) ∪ Set.range wrappingFamily) := by
  have hL (f : Config M → ℂ) (σ : Finset (Active M 4 c)) :
      LinearEquiv.funCongrLeft ℂ ℂ (toColumns c) f σ = f (toColumns c σ) := rfl
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hvert (d : ZMod 2) (e : Left M d → ZMod 2) :
      LinearEquiv.funCongrLeft ℂ ℂ (toColumns c) (vertical d e) ∈ shortSinglets M 4 c := by
    refine .inl ⟨d, fun x ↦ if h : (ZMod.cast x : ZMod 2) = d then e ⟨x, h⟩ + rowParity c x else 0,
      funext fun σ ↦ ?_⟩
    rw [hL, singletProduct_vertical]
    congr 1
    funext x
    rw [dite_eq_left x.property, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  ext ψ
  constructor
  · rintro (⟨d, e, rfl⟩ | ⟨d, e, rfl⟩)
    · refine ⟨vertical d _, ?_, funext fun σ ↦ (singletProduct_vertical d e σ).symm⟩
      rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) d with rfl | rfl
      · exact .inl (.inl ⟨_, rfl⟩)
      · exact .inl (.inr ⟨_, rfl⟩)
    · have h := singletProduct_horizontal (M := M) (c := c) d e
      split_ifs at h
      · exact ⟨_, .inl (.inl ⟨_, rfl⟩), funext fun σ ↦ (h σ).symm⟩
      · exact ⟨_, .inr ⟨(0, d), rfl⟩, funext fun σ ↦ (h σ).symm⟩
      · exact ⟨_, .inr ⟨(1, d + 1), rfl⟩, funext fun σ ↦ (h σ).symm⟩
      · exact ⟨_, .inl (.inr ⟨_, rfl⟩), funext fun σ ↦ (h σ).symm⟩
  · rintro ⟨_, (⟨e, rfl⟩ | ⟨e, rfl⟩) | ⟨⟨i, j⟩, rfl⟩, rfl⟩
    · exact hvert 0 e
    · exact hvert 1 e
    · rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) i with rfl | rfl
      · obtain ⟨e, h0, h1⟩ := exists_direction c j 0 1
        refine .inr ⟨j, e, funext fun σ ↦ ?_⟩
        rw [singletProduct_horizontal, h0, h1]
        simp [hL, wrappingFamily]
      · obtain ⟨e, h0, h1⟩ := exists_direction c (j + 1) 1 0
        refine .inr ⟨j + 1, e, funext fun σ ↦ ?_⟩
        rw [singletProduct_horizontal, h0, h1]
        simp [hL, wrappingFamily, add_assoc, h2]

theorem finrank_span_shortSinglets (M : ℕ) [Fact (2 ∣ M)] [NeZero M] (c : ZMod 2) :
    finrank ℂ (Submodule.span ℂ (shortSinglets M 4 c)) = finrank ℂ (coveringSpan M) := by
  have h := Submodule.span_image (s := Set.range (vertical 0) ∪ Set.range (vertical 1) ∪
    Set.range wrappingFamily) (LinearEquiv.funCongrLeft ℂ ℂ (toColumns (M := M) c)).toLinearMap
  rw [shortSinglets_eq]
  refine (congrArg (fun W : Submodule ℂ _ ↦ finrank ℂ W) h).trans ?_
  rw [Submodule.span_union, Submodule.span_union]
  exact LinearEquiv.finrank_map_eq _ _

/-- **The number of linearly independent short singlet scars** of one sublattice on the `M × 4`
torus is `3 + 2 ^ (M / 2 + 1)`, for every even `M ≥ 6`. -/
theorem finrank_shortSinglets {M : ℕ} [Fact (2 ∣ M)] [NeZero M] (hM6 : 6 ≤ M) (c : ZMod 2) :
    finrank ℂ (Submodule.span ℂ (shortSinglets M 4 c)) = 3 + 2 ^ (M / 2 + 1) := by
  rw [finrank_span_shortSinglets, finrank_coveringSpan hM6]

/-! ### The `4 × 4` torus -/

theorem wrapping_four (i j : ZMod 2) (τ : Config 4) :
    wrapping i j τ = (wrappingInt i j τ : ℂ) := rfl

/-- On the `4 × 4` torus one combination of the four wrapping coverings is vertical. -/
theorem wrapping_mem_four : wrapping (M := 4) 1 1 ∈ verticalSpan 4 0 ⊔ verticalSpan 4 1 ⊔
    Submodule.span ℂ {wrapping 0 0, wrapping 0 1, wrapping 1 0} := by
  have h : wrapping (M := 4) 1 1 = ((vertical 0 fun _ ↦ 0) - (vertical 0 fun _ ↦ 1) +
      ((vertical 1 fun _ ↦ 0) - (vertical 1 fun _ ↦ 1))) +
        (wrapping 0 1 + wrapping 1 0 - wrapping 0 0) := by
    funext τ
    have h1 := congrArg (Int.cast : ℤ → ℂ) (four_relation τ)
    push_cast at h1
    simp only [Pi.add_apply, Pi.sub_apply, wrapping_four]
    have h2 (d e : ZMod 2) : vertical (M := 4) d (fun _ ↦ e) τ = (verticalInt d e τ : ℂ) := rfl
    rw [h2, h2, h2, h2]
    linear_combination h1
  have hv (d : ZMod 2) (e : Left 4 d → ZMod 2) : vertical d e ∈ verticalSpan 4 d :=
    Submodule.subset_span ⟨e, rfl⟩
  rw [h]
  refine add_mem (Submodule.mem_sup_left (add_mem
    (Submodule.mem_sup_left (sub_mem (hv _ _) (hv _ _)))
    (Submodule.mem_sup_right (sub_mem (hv _ _) (hv _ _))))) (Submodule.mem_sup_right ?_)
  refine sub_mem (add_mem ?_ ?_) ?_ <;> exact Submodule.subset_span (by simp)

/-- Three of the wrapping coverings. -/
def threeWrapping : Fin 3 → Config 4 → ℂ := ![wrapping 0 0, wrapping 0 1, wrapping 1 0]

theorem coveringSpan_four : coveringSpan 4 = verticalSpan 4 0 ⊔ verticalSpan 4 1 ⊔
    Submodule.span ℂ (Set.range threeWrapping) := by
  have hr : Set.range threeWrapping = {wrapping 0 0, wrapping 0 1, wrapping 1 0} := by
    ext x
    simp only [threeWrapping, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  rw [hr]
  refine le_antisymm (sup_le le_sup_left (Submodule.span_le.2 ?_))
    (sup_le_sup_left (Submodule.span_mono ?_) _)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    have h (x : Config 4 → ℂ) (hx : x ∈ ({wrapping 0 0, wrapping 0 1, wrapping 1 0} :
        Set (Config 4 → ℂ))) : x ∈ verticalSpan 4 0 ⊔ verticalSpan 4 1 ⊔
          Submodule.span ℂ {wrapping 0 0, wrapping 0 1, wrapping 1 0} :=
      Submodule.mem_sup_right (Submodule.subset_span hx)
    rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) j with rfl | rfl
    · exact h _ (.inl rfl)
    · exact h _ (.inr (.inl rfl))
    · exact h _ (.inr (.inr rfl))
    · exact wrapping_mem_four
  · rintro x (rfl | rfl | rfl)
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(1, 0), rfl⟩

theorem three_eq_zero (a : Fin 3 → ℂ) (h : ∀ k, (∑ l, a l • threeWrapping l) (fourTest k) = 0) :
    ∀ l, a l = 0 := by
  have h1 (k : Fin 3) := h k
  have hw := four_wrapping
  simp only [Fin.sum_univ_three, threeWrapping, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply,
    wrapping_four, smul_eq_mul] at h1
  have e0 := h1 0
  have e1 := h1 1
  have e2 := h1 2
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq] at w0 w1 w2
  rw [w0.1, w0.2.1, w0.2.2] at e0
  rw [w1.1, w1.2.1, w1.2.2] at e1
  rw [w2.1, w2.2.1, w2.2.2] at e2
  push_cast at e0 e1 e2
  have a2 : a 2 = 0 := by linear_combination e2
  have a1 : a 1 = 0 := by linear_combination e1
  have a0 : a 0 = 0 := by linear_combination e0 - e2
  intro l
  fin_cases l
  exacts [a0, a1, a2]

/-- **On the `4 × 4` torus there are ten linearly independent short singlet scars** of one
sublattice. -/
theorem finrank_shortSinglets_four (c : ZMod 2) :
    finrank ℂ (Submodule.span ℂ (shortSinglets 4 4 c)) = 10 := by
  rw [finrank_span_shortSinglets, coveringSpan_four]
  have h1 : finrank ℂ (Submodule.span ℂ (Set.range threeWrapping)) = 3 := by
    rw [finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun a ha ↦
      three_eq_zero a fun k ↦ by rw [ha]; rfl)]
    rfl
  have h2 : ∀ φ ∈ (verticalSpan 4 0 ⊔ verticalSpan 4 1 : Submodule ℂ (Config 4 → ℂ)),
      ∀ k, φ (fourTest k) = 0 := by
    intro φ hφ k
    have h3 : verticalSpan 4 0 ⊔ verticalSpan 4 1 ≤
        LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Config 4 ↦ ℂ) (fourTest k)) := by
      refine sup_le ?_ ?_ <;>
      · rw [verticalSpan, Submodule.span_le]
        rintro _ ⟨e, rfl⟩
        exact (congrArg (Int.cast : ℤ → ℂ) (four_vertical k _ e)).trans Int.cast_zero
    exact h3 hφ
  have h4 : (verticalSpan 4 0 ⊔ verticalSpan 4 1) ⊓
      Submodule.span ℂ (Set.range threeWrapping) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro φ ⟨hφ, hw⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
    have h5 := three_eq_zero a fun k ↦ h2 _ hφ k
    exact sum_eq_zero fun k _ ↦ by rw [h5 k, zero_smul]
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (verticalSpan 4 0 ⊔ verticalSpan 4 1)
    (Submodule.span ℂ (Set.range threeWrapping))
  rw [h4, finrank_bot, h1] at h5
  have h6 := finrank_sup (M := 4) le_rfl
  norm_num at h6
  omega

end LGT.QuantumLink
