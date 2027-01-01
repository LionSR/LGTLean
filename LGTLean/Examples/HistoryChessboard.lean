/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupCrossover
import LGTLean.Net.ChessboardTorus
import LGTLean.Net.ReflectedProducts

/-!
# The chessboard estimate for the histories of a lattice gauge theory in two dimensions

Let `G` be a finite group and `L = 2 ℓ`. A closed history assigns to every link of the `L × L` torus
a value in `G` at each of the times `ℤ/(L r)`. Its weight is the product over the steps in time of

`∏_e (x + 1{the value of e does not change})` and `w ^ (4 #{plaquettes with trivial holonomy})`,

as in `LGTLean/Net/LinkHistorySum.lean`. A *cell* `b ∈ (ℤ/L)³` is the plaquette `(b 0, b 1)` in the
slab of `r` steps that begins at the time `b 2 · r`. It is *ordered* if its links do not change in
the slab and it is flat (`LGT.HistoryCells.IsOrdered`), *disordered* if all its links have different
values at the ends of the slab and it is never flat in it (`LGT.HistoryCells.IsDisordered`), and
*bad* otherwise (`LGT.HistoryCells.IsBad`).

* `LGT.HistoryCells.sq_closedSum_le`: **reflection positivity** in the form of a Schwarz inequality,
  for the reflections of the cells in the two directions of space and in time.
* `LGT.HistoryCells.closedSum_pow_le`: **the chessboard estimate**: with `a` the weight of the
  histories with bad cells in a set `A`, `b` that with bad cells everywhere, and `z` that of all
  histories, `a ^ L³ ≤ b ^ #A · z ^ (L³ - #A)`.

*Proof.* Write the weight as a product over the cells of factors that depend on the variables in the
closed cell: each link gives the square root of its factor to each of its two plaquettes. A plane
of a reflection contains links in space, or a time. So the variables that belong to cells on both
sides are fixed by the reflection, and `LGT.ReflectedProduct.sq_le` applies. A reflection in space
reverses the links in its direction, whose values are inverted. The group need not be abelian.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.HistoryCells

open GroupElement

/-! ### Planes of a reflection -/

section Planes

variable {ℓ : ℕ} [NeZero ℓ]

/-- If the bond `(c, c + 1)`, or the opposite one, is between `m - 1` and `m`, then `m` is fixed by
the reflection `m ↦ 2 (c + 1) - m`. -/
theorem two_mul_eq_of_straddle {c m : ZMod (2 * ℓ)} (h : ¬ (IsRight c m ↔ IsRight c (m - 1))) :
    2 * (c + 1) - m = m := by
  set z := m - c - 1 with hz
  have h1 : m - 1 - c - 1 = z - 1 := by rw [hz]; ring
  have h2 : 2 * z = 0 → 2 * (c + 1) - m = m := fun h3 ↦ by
    have : m = z + (c + 1) := by rw [hz]; ring
    rw [this]
    linear_combination -h3
  apply h2
  by_cases h0 : z = 0
  · rw [h0, mul_zero]
  have h3 : (z - 1).val = z.val - 1 := by
    have hv : z.val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero z).1 h)
    have h4 : z - 1 = ((z.val - 1 : ℕ) : ZMod (2 * ℓ)) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hv), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h4, ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt z))]
  rw [IsRight, IsRight, h1, h3, ← hz] at h
  have h5 : z.val = ℓ := by omega
  rw [← ZMod.natCast_zmod_val z, h5]
  have h6 := ZMod.natCast_self (2 * ℓ)
  push_cast at h6
  exact h6

end Planes

/-! ### The times -/

section Times

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

variable (ℓ r) in
/-- The beginning of a slab of `r` steps. -/
def slabStart : ZMod (2 * ℓ) →+ ZMod (2 * ℓ * r) :=
  ZMod.lift (2 * ℓ) ⟨(AddMonoidHom.mulRight (r : ZMod (2 * ℓ * r))).comp
    (Int.castAddHom (ZMod (2 * ℓ * r))), by
      have h := ZMod.natCast_self (2 * ℓ * r)
      push_cast at h
      simpa using h⟩

theorem slabStart_intCast (k : ℤ) : slabStart ℓ r k = k * r := by
  simp [slabStart]

theorem slabStart_one : slabStart ℓ r 1 = r := by
  have := slabStart_intCast (ℓ := ℓ) (r := r) 1
  simpa using this

theorem slabStart_natCast (k : ℕ) : slabStart ℓ r k = k * r := by
  have := slabStart_intCast (ℓ := ℓ) (r := r) k
  simpa using this

/-- **Two different slabs meet only at their ends.** -/
theorem eq_of_mem_slabs {n n' : ZMod (2 * ℓ)} {j j' : ℕ} (hj : j ≤ r) (hj' : j' ≤ r)
    (h : slabStart ℓ r n + j = slabStart ℓ r n' + j') (hn : n ≠ n') :
    (n' = n - 1 ∧ slabStart ℓ r n + j = slabStart ℓ r n) ∨
      (n = n' - 1 ∧ slabStart ℓ r n + j = slabStart ℓ r n') := by
  have hr : 0 < r := NeZero.pos r
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  set a := (n - n').val with ha
  have ha1 : a < 2 * ℓ := ZMod.val_lt _
  have hna : n - n' = (a : ZMod (2 * ℓ)) := (ZMod.natCast_zmod_val _).symm
  have ha0 : a ≠ 0 := fun h0 ↦ hn (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0))
  have h1 : (((a * r + j : ℤ) - j' : ℤ) : ZMod (2 * ℓ * r)) = 0 := by
    push_cast
    rw [← slabStart_natCast, ← hna, map_sub]
    linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  push_cast at hk
  have h2 : (a : ℤ) * r + j - j' ≤ 2 * ℓ * r := by
    have : ((a : ℤ) + 1) * r ≤ 2 * ℓ * r := by
      have : (a : ℤ) + 1 ≤ 2 * ℓ := by exact_mod_cast ha1
      gcongr
    have : (j : ℤ) ≤ r := by exact_mod_cast hj
    linarith
  have h3 : 0 ≤ (a : ℤ) * r + j - j' := by
    have : (1 : ℤ) * r ≤ a * r := by
      have : (1 : ℤ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha0
      gcongr
    have : (j' : ℤ) ≤ r := by exact_mod_cast hj'
    linarith [Int.natCast_nonneg j]
  have hR : (0 : ℤ) < 2 * ℓ * r := by positivity
  have hk0 : 0 ≤ k := by
    by_contra! h4
    nlinarith
  have hk1 : k ≤ 1 := by
    by_contra! h4
    nlinarith
  have hjr : (j : ℤ) ≤ r := by exact_mod_cast hj
  have hjr' : (j' : ℤ) ≤ r := by exact_mod_cast hj'
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · -- `n = n' + 1`
    left
    have h4 : a = 1 := by
      by_contra h5
      have h6 : (2 : ℤ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
      nlinarith [Int.natCast_nonneg j]
    rw [h4] at hna hk
    have h5 : j = 0 := by push_cast at hk; omega
    refine ⟨?_, by rw [h5, Nat.cast_zero, add_zero]⟩
    rw [Nat.cast_one] at hna
    linear_combination -hna
  · -- `n = n' - 1`
    right
    have h4 : a = 2 * ℓ - 1 := by
      by_contra h5
      have h6 : (a : ℤ) + 2 ≤ 2 * ℓ := by exact_mod_cast (by omega : a + 2 ≤ 2 * ℓ)
      nlinarith [Int.natCast_nonneg j']
    have h7 : (a : ℤ) = 2 * ℓ - 1 := by omega
    have h5 : j' = 0 := by
      rw [h7] at hk
      have : (2 * (ℓ : ℤ) - 1) * r = 2 * ℓ * r - r := by ring
      omega
    refine ⟨?_, by rw [h, h5, Nat.cast_zero, add_zero]⟩
    have h8 : (a : ZMod (2 * ℓ)) = -1 := by
      have h9 := ZMod.natCast_self (2 * ℓ)
      rw [h4, Nat.cast_sub (by omega), h9, Nat.cast_one, zero_sub]
    rw [h8] at hna
    linear_combination hna

end Times

/-! ### The factor of a cell -/

section Factor

variable {G : Type*} [Group G] {L : ℕ}

/-- The plaquette is flat. -/
def Flat (p : ZMod L × ZMod L) (h : (ZMod L × ZMod L) × Bool → G) : Prop :=
  (squarePlaquette p).holonomy h = 1

theorem flat_iff (p : ZMod L × ZMod L) (h : (ZMod L × ZMod L) × Bool → G) : Flat p h ↔
    h (p, false) * h ((p.1 + 1, p.2), true) = h (p, true) * h ((p.1, p.2 + 1), false) := by
  rw [Flat, holonomy_squarePlaquette, mul_assoc, ← mul_inv_rev, mul_inv_eq_one]

theorem flat_congr {p : ZMod L × ZMod L} {h h' : (ZMod L × ZMod L) × Bool → G}
    (H : ∀ e ∈ plaquetteLinks p, h e = h' e) : Flat p h ↔ Flat p h' := by
  rw [flat_iff, flat_iff, H _ (by simp [plaquetteLinks]), H _ (by simp [plaquetteLinks]),
    H _ (by simp [plaquetteLinks]), H _ (by simp [plaquetteLinks])]

/-- **The cell is ordered**: in the slab with the configurations `s 0, …, s r` the links of `p` do
not change, and `p` is flat. -/
def IsOrdered (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → (ZMod L × ZMod L) × Bool → G) : Prop :=
  ∀ j ≤ r, (∀ e ∈ plaquetteLinks p, s j e = s 0 e) ∧ Flat p (s j)

/-- **The cell is disordered**: all links of `p` have different values at the two ends of the slab,
and `p` is never flat in it. -/
def IsDisordered (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → (ZMod L × ZMod L) × Bool → G) : Prop :=
  (∀ e ∈ plaquetteLinks p, s r e ≠ s 0 e) ∧ ∀ j ≤ r, ¬ Flat p (s j)

/-- A cell is bad if it is neither ordered nor disordered. -/
def IsBad (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → (ZMod L × ZMod L) × Bool → G) : Prop :=
  ¬ IsOrdered r p s ∧ ¬ IsDisordered r p s

/-- The kind of a cell depends on the values that it sees. -/
theorem isBad_congr {r : ℕ} {p : ZMod L × ZMod L} {s s' : ℕ → (ZMod L × ZMod L) × Bool → G}
    (H : ∀ j ≤ r, ∀ e ∈ plaquetteLinks p, s j e = s' j e) : IsBad r p s ↔ IsBad r p s' := by
  have h1 : ∀ j ≤ r, (Flat p (s j) ↔ Flat p (s' j)) := fun j hj ↦ flat_congr (H j hj)
  refine and_congr (not_congr (forall₂_congr fun j hj ↦ and_congr
    (forall₂_congr fun e he ↦ ?_) (h1 j hj))) (not_congr (and_congr (forall₂_congr fun e he ↦ ?_)
      (forall₂_congr fun j hj ↦ not_congr (h1 j hj))))
  · rw [H j hj e he, H 0 (Nat.zero_le r) e he]
  · rw [H r le_rfl e he, H 0 (Nat.zero_le r) e he]

/-- The kind of a cell does not change if the time is reversed. -/
theorem isBad_reverse (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → (ZMod L × ZMod L) × Bool → G) :
    IsBad r p (fun j ↦ s (r - j)) ↔ IsBad r p s := by
  have h1 : ∀ Q : ℕ → Prop, (∀ j ≤ r, Q (r - j)) ↔ ∀ j ≤ r, Q j := fun Q ↦
    ⟨fun h j hj ↦ by simpa [Nat.sub_sub_self hj] using h (r - j) (Nat.sub_le r j),
      fun h j _ ↦ h _ (Nat.sub_le r j)⟩
  refine and_congr (not_congr ?_) (not_congr ?_)
  · refine (h1 fun j ↦ (∀ e ∈ plaquetteLinks p, s j e = s (r - 0) e) ∧ Flat p (s j)).trans ?_
    simp only [tsub_zero]
    refine ⟨fun h j hj ↦ ⟨fun e he ↦ ?_, (h j hj).2⟩, fun h j hj ↦ ⟨fun e he ↦ ?_, (h j hj).2⟩⟩
    · rw [(h j hj).1 e he, (h 0 (Nat.zero_le r)).1 e he]
    · rw [(h j hj).1 e he, (h r le_rfl).1 e he]
  · refine and_congr ?_ (h1 fun j ↦ ¬ Flat p (s j))
    simp only [tsub_self, tsub_zero]
    exact forall₂_congr fun e _ ↦ ne_comm

open scoped Classical in
/-- The factor of one step in time at a plaquette. Every link gives the square root of its factor
to each of its two plaquettes, and a plaquette at a time to each of the two steps. -/
def stepFactor (x w : ℝ) (p : ZMod L × ZMod L) (h h' : (ZMod L × ZMod L) × Bool → G) : ℝ :=
  (∏ e ∈ plaquetteLinks p, √(x + if h' e = h e then 1 else 0)) *
    ((if Flat p h then w ^ 2 else 1) * if Flat p h' then w ^ 2 else 1)

theorem stepFactor_nonneg (x w : ℝ) (p : ZMod L × ZMod L)
    (h h' : (ZMod L × ZMod L) × Bool → G) : 0 ≤ stepFactor x w p h h' := by
  unfold stepFactor
  refine mul_nonneg (prod_nonneg fun e _ ↦ Real.sqrt_nonneg _) (mul_nonneg ?_ ?_) <;>
    split_ifs <;> positivity

theorem stepFactor_comm (x w : ℝ) (p : ZMod L × ZMod L) (h h' : (ZMod L × ZMod L) × Bool → G) :
    stepFactor x w p h' h = stepFactor x w p h h' := by
  classical
  unfold stepFactor
  rw [mul_comm (if Flat p h' then _ else _)]
  congr 1
  exact prod_congr rfl fun e _ ↦ by simp only [@eq_comm G (h e) (h' e)]

open scoped Classical in
/-- The factor of a cell, for the configurations `s 0, …, s r` at the times of the slab. For the
symbol `true` the cell has to be bad. -/
def cellFactor (x w : ℝ) (r : ℕ) (p : ZMod L × ZMod L) (v : Bool)
    (s : ℕ → (ZMod L × ZMod L) × Bool → G) : ℝ :=
  (if v = true → IsBad r p s then 1 else 0) *
    ∏ j ∈ range r, stepFactor x w p (s j) (s (j + 1))

/-- **The factor of a cell is invariant under the reflection of the time.** -/
theorem cellFactor_reverse (x w : ℝ) (r : ℕ) (p : ZMod L × ZMod L) (v : Bool)
    (s : ℕ → (ZMod L × ZMod L) × Bool → G) :
    cellFactor x w r p v (fun j ↦ s (r - j)) = cellFactor x w r p v s := by
  classical
  unfold cellFactor
  congr 1
  · simp only [isBad_reverse r p s]
  · rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    rw [stepFactor_comm]
    dsimp only
    rw [show r - (r - 1 - j + 1) = j by omega, show r - (r - 1 - j) = j + 1 by omega]

/-- A reflection of the lattice in space: `θ` on the links, `ρ` on the plaquettes, and `τ` inverts
the values of the links that are reversed. -/
structure IsSpaceReflection (θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool)
    (ρ : ZMod L × ZMod L → ZMod L × ZMod L) (τ : (ZMod L × ZMod L) × Bool → G → G) : Prop where
  link : ∀ e, θ (θ e) = e
  inj : ∀ e, Injective (τ e)
  type : ∀ e, τ (θ e) = τ e
  side : ∀ p e, e ∈ plaquetteLinks p → θ e ∈ plaquetteLinks (ρ p)
  plaq : ∀ p, ρ (ρ p) = p
  flat : ∀ p h, Flat (ρ p) (fun e ↦ τ e (h (θ e))) ↔ Flat p h

/-- **The factor of a cell is invariant under the reflections in space.** -/
theorem IsSpaceReflection.cellFactor_eq {θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool}
    {ρ : ZMod L × ZMod L → ZMod L × ZMod L} {τ : (ZMod L × ZMod L) × Bool → G → G}
    (H : IsSpaceReflection θ ρ τ) (x w : ℝ) (r : ℕ) (p : ZMod L × ZMod L) (v : Bool)
    (s : ℕ → (ZMod L × ZMod L) × Bool → G) :
    cellFactor x w r (ρ p) v (fun j e ↦ τ e (s j (θ e))) = cellFactor x w r p v s := by
  classical
  have h1 : ∀ e, e ∈ plaquetteLinks (ρ p) → θ e ∈ plaquetteLinks p := fun e he ↦ by
    have := H.side _ _ he
    rwa [H.plaq] at this
  have h2 : ∀ (Q : (ZMod L × ZMod L) × Bool → Prop),
      (∀ e ∈ plaquetteLinks (ρ p), Q (θ e)) ↔ ∀ e ∈ plaquetteLinks p, Q e := fun Q ↦
    ⟨fun h e he ↦ by simpa only [H.link] using h _ (H.side p e he), fun h e he ↦ h _ (h1 e he)⟩
  have h3 : IsBad r (ρ p) (fun j e ↦ τ e (s j (θ e))) ↔ IsBad r p s := by
    simp only [IsBad, IsOrdered, IsDisordered, H.flat, ne_eq, (H.inj _).eq_iff]
    rw [h2 fun e ↦ ¬ s r e = s 0 e]
    simp only [fun j ↦ h2 fun e ↦ s j e = s 0 e]
  have h4 : ∀ h h' : (ZMod L × ZMod L) × Bool → G, stepFactor x w (ρ p) (fun e ↦ τ e (h (θ e)))
      (fun e ↦ τ e (h' (θ e))) = stepFactor x w p h h' := fun h h' ↦ by
    unfold stepFactor
    simp only [H.flat, (H.inj _).eq_iff]
    congr 1
    exact prod_bij' (fun e _ ↦ θ e) (fun e _ ↦ θ e) h1 (H.side p) (fun e _ ↦ H.link e)
      (fun e _ ↦ H.link e) fun e _ ↦ rfl
  unfold cellFactor
  simp only [h3, h4]

theorem mem_sideSet {p : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool} : e ∈ plaquetteLinks p ↔
    e = (p, false) ∨ e = ((p.1 + 1, p.2), true) ∨ e = ((p.1, p.2 + 1), false) ∨ e = (p, true) := by
  simp [plaquetteLinks]

/-- The reflection of the links in the first direction. -/
def linkX (c : ZMod L) (e : (ZMod L × ZMod L) × Bool) : (ZMod L × ZMod L) × Bool :=
  if e.2 then ((2 * (c + 1) - e.1.1, e.1.2), true) else ((2 * c + 1 - e.1.1, e.1.2), false)

/-- The reflection of the links in the second direction. -/
def linkY (c : ZMod L) (e : (ZMod L × ZMod L) × Bool) : (ZMod L × ZMod L) × Bool :=
  if e.2 then ((e.1.1, 2 * c + 1 - e.1.2), true) else ((e.1.1, 2 * (c + 1) - e.1.2), false)

/-- The reflection in the first direction. -/
theorem isSpaceReflection_x (c : ZMod L) : IsSpaceReflection (G := G) (linkX c)
    (fun p ↦ (2 * c + 1 - p.1, p.2)) fun e a ↦ if e.2 then a else a⁻¹ where
  link := by rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp [linkX]
  inj := by
    rintro ⟨⟨a, b⟩, _ | _⟩
    · exact inv_injective
    · exact injective_id
  type := by rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp [linkX]
  side p e he := by
    rw [mem_sideSet] at he ⊢
    rcases he with rfl | rfl | rfl | rfl
    · left; simp [linkX]
    · right; right; right
      simp only [linkX, ite_true, Prod.mk.injEq, and_true]
      ring
    · right; right; left; simp [linkX]
    · right; left
      simp only [linkX, ite_true, Prod.mk.injEq, and_true]
      ring
  plaq p := by simp
  flat p h := by
    have e1 : 2 * (c + 1) - (2 * c + 1 - p.1 + 1) = p.1 := by ring
    have e2 : 2 * (c + 1) - (2 * c + 1 - p.1) = p.1 + 1 := by ring
    rw [flat_iff, flat_iff]
    simp only [linkX, ite_true, Bool.false_eq_true, ite_false, sub_sub_cancel, e1, e2, Prod.mk.eta]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact eq_comm

/-- The reflection in the second direction. -/
theorem isSpaceReflection_y (c : ZMod L) : IsSpaceReflection (G := G) (linkY c)
    (fun p ↦ (p.1, 2 * c + 1 - p.2)) fun e a ↦ if e.2 then a⁻¹ else a where
  link := by rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp [linkY]
  inj := by
    rintro ⟨⟨a, b⟩, _ | _⟩
    · exact injective_id
    · exact inv_injective
  type := by rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp [linkY]
  side p e he := by
    rw [mem_sideSet] at he ⊢
    rcases he with rfl | rfl | rfl | rfl
    · right; right; left
      simp only [linkY, Bool.false_eq_true, ite_false, Prod.mk.injEq, and_true, true_and]
      ring
    · right; left; simp [linkY]
    · left
      simp only [linkY, Bool.false_eq_true, ite_false, Prod.mk.injEq, and_true, true_and]
      ring
    · right; right; right; simp [linkY]
  plaq p := by simp
  flat p h := by
    have e1 : 2 * (c + 1) - (2 * c + 1 - p.2 + 1) = p.2 := by ring
    have e2 : 2 * (c + 1) - (2 * c + 1 - p.2) = p.2 + 1 := by ring
    rw [flat_iff, flat_iff]
    simp only [linkY, ite_true, Bool.false_eq_true, ite_false, sub_sub_cancel, e1, e2, Prod.mk.eta]
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
    exact eq_comm

end Factor

/-! ### The chessboard estimate -/

section Chessboard

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The variables: the values of the links at the times of a closed circle. -/
abbrev Site (ℓ r : ℕ) : Type := ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) × ZMod (2 * ℓ * r)

/-- The configurations in the slab of a cell. -/
def slice (g : Site ℓ r → G) (n : ZMod (2 * ℓ)) (j : ℕ)
    (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) : G := g (e, slabStart ℓ r n + j)

/-- The factor of the cell `b`: the plaquette `(b 0, b 1)` in the slab `b 2`. -/
def boxFactor (x w : ℝ) (b : Fin 3 → ZMod (2 * ℓ)) (v : Bool) (g : Site ℓ r → G) : ℝ :=
  cellFactor x w r (b 0, b 1) v (slice g (b 2))

/-- The closed cell. -/
def closedCell (b : Fin 3 → ZMod (2 * ℓ)) : Set (Site ℓ r) :=
  {i | i.1 ∈ plaquetteLinks (b 0, b 1) ∧ ∃ j ≤ r, i.2 = slabStart ℓ r (b 2) + (j : ℕ)}

theorem boxFactor_congr (x w : ℝ) (b : Fin 3 → ZMod (2 * ℓ)) (v : Bool) {g g' : Site ℓ r → G}
    (h : ∀ i ∈ closedCell b, g i = g' i) : boxFactor x w b v g = boxFactor x w b v g' := by
  classical
  have h1 : ∀ j ≤ r, ∀ e ∈ plaquetteLinks (b 0, b 1), slice g (b 2) j e = slice g' (b 2) j e :=
    fun j hj e he ↦ h _ ⟨he, j, hj, rfl⟩
  have h2 : ∀ j ≤ r, Flat (b 0, b 1) (slice g (b 2) j) ↔ Flat (b 0, b 1) (slice g' (b 2) j) :=
    fun j hj ↦ by
      exact flat_congr (h1 j hj)
  unfold boxFactor cellFactor
  congr 1
  · simp only [isBad_congr h1]
  · refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    unfold stepFactor
    simp only [h2 j hj'.le, h2 (j + 1) hj']
    congr 1
    exact prod_congr rfl fun e he ↦ by rw [h1 j hj'.le e he, h1 (j + 1) hj' e he]

/-- The sum over the closed histories, with bad cells where the pattern is `true`. -/
def closedSum (G : Type*) [Group G] [Fintype G] [DecidableEq G] (r : ℕ) [NeZero r] (x w : ℝ)
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) : ℝ :=
  ReflectedProduct.total (I := Site ℓ r) (Y := G) (boxFactor x w) f

theorem closedSum_nonneg (x w : ℝ) (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    0 ≤ closedSum G r x w f := by
  classical
  refine sum_nonneg fun g _ ↦ prod_nonneg fun b _ ↦ mul_nonneg ?_
    (prod_nonneg fun j _ ↦ stepFactor_nonneg x w _ _ _)
  split_ifs <;> norm_num

theorem reflectAt_reflectAt (i : Fin 3) (c : ZMod (2 * ℓ)) (b : Fin 3 → ZMod (2 * ℓ)) :
    reflectAt i c (reflectAt i c b) = b := by
  simp [reflectAt, reflect_reflect]

/-- The common part of the three reflections. -/
theorem sq_closedSum_le_of (x w : ℝ) (i : Fin 3) (c : ZMod (2 * ℓ)) (θ : Site ℓ r → Site ℓ r)
    (τ : Site ℓ r → G → G) (hθ : ∀ i, θ (θ i) = i) (hτ : ∀ i y, τ i (τ (θ i) y) = y)
    (hinv : ∀ b v g, boxFactor x w (reflectAt i c b) v (fun i ↦ τ i (g (θ i))) =
      boxFactor x w b v g)
    (hsupp : ∀ b k, k ∈ closedCell (r := r) b → θ k ∈ closedCell (r := r) (reflectAt i c b))
    (hplane : ∀ k b b', k ∈ closedCell (r := r) b → k ∈ closedCell (r := r) b' →
      IsRight c (b i) → ¬ IsRight c (b' i) → θ k = k ∧ ∀ y, τ k y = y)
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    closedSum G r x w f ^ 2 ≤ closedSum G r x w (foldAt i c f) *
      closedSum G r x w (foldAt i c (f ∘ reflectAt i c)) := by
  refine (ReflectedProduct.sq_le (boxFactor x w) (fun b ↦ IsRight c (b i)) closedCell
    (Involutive.toPerm _ (reflectAt_reflectAt i c)) θ τ (fun b v g g' ↦ boxFactor_congr x w b v)
      (fun b ↦ ?_) (reflectAt_reflectAt i c) hθ hτ hinv hsupp hplane f).trans_eq ?_
  · change IsRight c (reflectAt i c b i) ↔ _
    rw [reflectAt, update_self]
    exact isRight_reflect c (b i)
  · refine congrArg₂ (· * ·) rfl (congrArg (closedSum G r x w) (funext fun b ↦ ?_))
    simp only [foldAt, comp_apply, reflectAt_reflectAt]
    rfl

/-- **The reflections of the time.** -/
theorem sq_closedSum_le_time (x w : ℝ) (c : ZMod (2 * ℓ)) (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    closedSum G r x w f ^ 2 ≤ closedSum G r x w (foldAt 2 c f) *
      closedSum G r x w (foldAt 2 c (f ∘ reflectAt 2 c)) := by
  set u : ZMod (2 * ℓ * r) := slabStart ℓ r (2 * (c + 1)) with hu
  have hrefl : ∀ (n : ZMod (2 * ℓ)) (j : ℕ), j ≤ r →
      u - (slabStart ℓ r n + j) = slabStart ℓ r (reflect c n) + ((r - j : ℕ) : ZMod (2 * ℓ * r)) :=
    fun n j hj ↦ by
      have h1 : (2 * (c + 1) : ZMod (2 * ℓ)) = reflect c n + n + 1 := by unfold reflect; ring
      rw [hu, h1, map_add, map_add, slabStart_one, Nat.cast_sub hj]
      ring
  refine sq_closedSum_le_of x w 2 c (fun k ↦ (k.1, u - k.2)) (fun _ y ↦ y)
    (fun k ↦ by simp) (fun _ _ ↦ rfl) (fun b v g ↦ ?_) (fun b k hk ↦ ?_)
      (fun k b b' hk hk' hb hb' ↦ ⟨?_, fun _ ↦ rfl⟩) f
  · have h1 : boxFactor x w b v g = cellFactor x w r (b 0, b 1) v fun j ↦
        slice g (b 2) (r - j) := (cellFactor_reverse x w r _ v _).symm
    rw [h1]
    unfold boxFactor
    have h2 : ∀ j ≤ r, slice (fun k : Site ℓ r ↦ g (k.1, u - k.2)) (reflectAt 2 c b 2) j =
        slice g (b 2) (r - j) := fun j hj ↦ funext fun e ↦ by
      simp only [slice]
      rw [hrefl _ j hj, reflectAt, update_self, reflect_reflect]
    have h0 : (reflectAt 2 c b 0, reflectAt 2 c b 1) = (b 0, b 1) := by simp [reflectAt]
    rw [h0]
    unfold cellFactor
    rw [isBad_congr fun j hj e _ ↦ congrFun (h2 j hj) e]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    rw [h2 j (mem_range.1 hj).le, h2 (j + 1) (mem_range.1 hj)]
  · obtain ⟨h1, j, hj, h2⟩ := hk
    refine ⟨by simpa [reflectAt] using h1, r - j, Nat.sub_le _ _, ?_⟩
    dsimp only
    rw [h2, hrefl _ j hj, reflectAt, update_self]
  · obtain ⟨-, j, hj, h2⟩ := hk
    obtain ⟨-, j', hj', h2'⟩ := hk'
    have hne : b 2 ≠ b' 2 := fun h ↦ hb' (h ▸ hb)
    have key : ∀ m, k.2 = slabStart ℓ r m → ¬ (IsRight c m ↔ IsRight c (m - 1)) →
        (k.1, u - k.2) = k := fun m hm h ↦ by
      refine Prod.ext rfl ?_
      dsimp only
      rw [hm, hu, ← map_sub, two_mul_eq_of_straddle h]
    rcases eq_of_mem_slabs hj hj' (h2.symm.trans h2') hne with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine key (b 2) (h2.trans h4) fun h ↦ hb' ?_
      rw [h3]
      exact h.1 hb
    · refine key (b' 2) (h2.trans h4) fun h ↦ hb' (h.2 ?_)
      rw [← h3]
      exact hb

/-- The reflections in space, for the direction `i`. -/
theorem sq_closedSum_le_space (x w : ℝ) (i : Fin 3) (hi : i ≠ 2) (c : ZMod (2 * ℓ))
    {θ : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool}
    {ρ : ZMod (2 * ℓ) × ZMod (2 * ℓ) → ZMod (2 * ℓ) × ZMod (2 * ℓ)}
    {τ : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G → G} (H : IsSpaceReflection θ ρ τ)
    (hτ : ∀ e y, τ e (τ e y) = y)
    (hρ : ∀ b : Fin 3 → ZMod (2 * ℓ), ρ (b 0, b 1) = (reflectAt i c b 0, reflectAt i c b 1))
    (hplane : ∀ (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) (b b' : Fin 3 → ZMod (2 * ℓ)),
      e ∈ plaquetteLinks (b 0, b 1) → e ∈ plaquetteLinks (b' 0, b' 1) → IsRight c (b i) →
        ¬ IsRight c (b' i) → θ e = e ∧ ∀ y, τ e y = y) (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    closedSum G r x w f ^ 2 ≤ closedSum G r x w (foldAt i c f) *
      closedSum G r x w (foldAt i c (f ∘ reflectAt i c)) := by
  have h2 : ∀ b : Fin 3 → ZMod (2 * ℓ), reflectAt i c b 2 = b 2 := fun b ↦ by
    rw [reflectAt, update_of_ne hi.symm]
  refine sq_closedSum_le_of x w i c (fun k ↦ (θ k.1, k.2)) (fun k ↦ τ k.1)
    (fun k ↦ by simp [H.link]) (fun k y ↦ by simp only [H.type, hτ]) (fun b v g ↦ ?_)
      (fun b k hk ↦ ?_) (fun k b b' hk hk' hb hb' ↦ ?_) f
  · have h1 := H.cellFactor_eq x w r (b 0, b 1) v (slice g (b 2))
    rw [hρ] at h1
    rw [boxFactor, h2]
    exact h1
  · obtain ⟨h1, j, hj, h3⟩ := hk
    exact ⟨hρ b ▸ H.side _ _ h1, j, hj, by rw [h2]; exact h3⟩
  · obtain ⟨h3, h4⟩ := hplane k.1 b b' hk.1 hk'.1 hb hb'
    exact ⟨Prod.ext h3 rfl, h4⟩

theorem sq_closedSum_le (x w : ℝ) (i : Fin 3) (c : ZMod (2 * ℓ))
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    closedSum G r x w f ^ 2 ≤ closedSum G r x w (foldAt i c f) *
      closedSum G r x w (foldAt i c (f ∘ reflectAt i c)) := by
  -- a link in a cell on the right and in one on the left is in a plane
  have key : ∀ a a' : ZMod (2 * ℓ), IsRight c a → ¬ IsRight c a' →
      ∀ m, (m = a ∨ m = a + 1) → (m = a' ∨ m = a' + 1) → 2 * (c + 1) - m = m :=
    fun a a' ha ha' m h1 h2 ↦ two_mul_eq_of_straddle fun h ↦ by
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact ha' (h2 ▸ ha)
      · rw [h2, add_sub_cancel_right] at h
        exact ha' (h.1 (h2 ▸ ha))
      · rw [add_sub_cancel_right] at h
        exact ha' (h2 ▸ h.2 ha)
      · exact ha' (add_right_cancel h2 ▸ ha)
  fin_cases i
  · refine sq_closedSum_le_space x w 0 (by decide) c (isSpaceReflection_x c)
      (fun e y ↦ by split_ifs <;> simp) (fun b ↦ by simp [reflectAt, reflect])
        (fun e b b' he he' hb hb' ↦ ?_) f
    obtain ⟨⟨m, n⟩, _ | _⟩ := e
    · simp only [mem_sideSet, Prod.mk.injEq, and_true, and_false, or_false, false_or,
        Bool.false_eq_true] at he he'
      exfalso
      refine hb' ?_
      have h1 : m = b 0 := by rcases he with h | h <;> exact h.1
      have h2 : m = b' 0 := by rcases he' with h | h <;> exact h.1
      rwa [← h2, h1]
    · simp only [mem_sideSet, Prod.mk.injEq, and_true, and_false, false_or, reduceCtorEq]
        at he he'
      have h1 := key _ _ hb hb' m (he.symm.imp And.left And.left) (he'.symm.imp And.left And.left)
      exact ⟨by simp only [linkX, ite_true, h1], fun y ↦ rfl⟩
  · refine sq_closedSum_le_space x w 1 (by decide) c (isSpaceReflection_y c)
      (fun e y ↦ by split_ifs <;> simp) (fun b ↦ by simp [reflectAt, reflect])
        (fun e b b' he he' hb hb' ↦ ?_) f
    obtain ⟨⟨m, n⟩, _ | _⟩ := e
    · simp only [mem_sideSet, Prod.mk.injEq, and_true, and_false, or_false, false_or,
        Bool.false_eq_true] at he he'
      have h1 := key _ _ hb hb' n (he.imp And.right And.right) (he'.imp And.right And.right)
      exact ⟨by simp only [linkY, Bool.false_eq_true, ite_false, h1], fun y ↦ rfl⟩
    · simp only [mem_sideSet, Prod.mk.injEq, and_true, and_false, false_or, reduceCtorEq]
        at he he'
      exfalso
      refine hb' ?_
      have h1 : n = b 1 := by rcases he with h | h <;> exact h.2
      have h2 : n = b' 1 := by rcases he' with h | h <;> exact h.2
      rwa [← h2, h1]
  · exact sq_closedSum_le_time x w c f

/-- **The chessboard estimate for the cells.** Let `A` be a set of cells. The weight `a` of the
histories with bad cells in `A`, the weight `z` of all histories, and the weight `b` of those with
bad cells everywhere satisfy `a ^ #cells ≤ b ^ #A · z ^ (#cells - #A)`. -/
theorem closedSum_pow_le (x w : ℝ) (A : Finset (Fin 3 → ZMod (2 * ℓ))) :
    closedSum G r x w (fun b ↦ decide (b ∈ A)) ^ Fintype.card (Fin 3 → ZMod (2 * ℓ)) ≤
      closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ^ #A *
        closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) ^ #Aᶜ := by
  refine (chessboard_torus (closedSum G r x w) (closedSum_nonneg x w) (sq_closedSum_le x w)
    fun b ↦ decide (b ∈ A)).trans_eq ?_
  rw [← prod_mul_prod_compl A]
  congr 1
  · exact (prod_congr rfl fun y hy ↦ congrArg (closedSum G r x w)
      (funext fun _ : Fin 3 → ZMod (2 * ℓ) ↦ decide_eq_true hy)).trans (prod_const _)
  · exact (prod_congr rfl fun y hy ↦ congrArg (closedSum G r x w)
      (funext fun _ : Fin 3 → ZMod (2 * ℓ) ↦ decide_eq_false (mem_compl.1 hy))).trans (prod_const _)

end Chessboard

end LGT.HistoryCells

end
