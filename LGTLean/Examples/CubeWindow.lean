/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleState
import LGTLean.Examples.CubeChains
import LGTLean.Net.SliceClusters

/-!
# The density of the aligned links is not intermediate, in every dimension

The theory in two fields of a finite group on the torus `(ℤ/L)^d`, `L = 2 ℓ`, `d ≥ 2`, with both
phases allowed, confinement and the Higgs phase. Consider the cubes in consecutive half slabs. Two
cubes with a common vertex in one half slab that are not off are in the same phase, and so is one
cube in two consecutive half slabs. Run a window of `ℓ` half slabs forward and back: this gives the
cells of the torus `(ℤ/L)^(d+1)`. A cell is off here if its cube is off in its half slab or in the
next one.

* `LGT.Hypercubic.cubes_pure`: **if the components of the cells that are off are small**, then
  nearly all cubes of the first half slab are in the Higgs phase, or nearly none.
* `LGT.Hypercubic.not_window`: then the density of the aligned links is nearly zero or nearly one.
* `LGT.Hypercubic.sum_window_le`: **intermediate densities have at most the part
  `3 L ^ (d + 1) e^{- L ^ d / (8 N)}` of the weight of the closed histories.** The exponent is
  proportional to the volume of space: a wall transverse to time has this area.
* `LGT.Hypercubic.window_le`: **the same for the square of the ground state.**

The estimate for the components is in `LGTLean/Net/SliceClusters.lean`.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.Hypercubic

open GroupElement MatterVariables ReflectedCells RandomClusters TorusClusters
  SliceClusters

variable {d ℓ : ℕ} [NeZero ℓ]

/-! ### One half slab -/

section Slab

variable {G : Type*} [Group G] {hd : 2 ≤ d} {r N : ℕ}
  {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}

omit [NeZero ℓ] in
/-- Two cells of one box have a common vertex, as cubes. -/
theorem exists_vertex_of_inBox {p a b : Fin d → ZMod (2 * ℓ)} (ha : TorusClusters.InBox p a)
    (hb : TorusClusters.InBox p b) :
    ∃ v, VertexIn a v ∧ VertexIn b v := by
  have key : ∀ a, TorusClusters.InBox p a → VertexIn a fun i ↦ p i + 1 :=
    fun a ha i ↦ by
      rcases ha i with h | h
      · exact .inr (by rw [h])
      · exact .inl h.symm
  exact ⟨_, key a ha, key b hb⟩

open scoped Classical in
/-- The cubes that are off. -/
def offCubes (hd : 2 ≤ d) (r : ℕ) (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    Finset (Fin d → ZMod (2 * ℓ)) := {b | IsOff (fun _ ↦ True) hd r b s}

open scoped Classical in
/-- The cells that are off: the cube is off in its half slab, or in the next one. The time runs
through the window forward and back. -/
def offCells (hd : 2 ≤ d) (r : ℕ)
    (σ : ℕ → ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    Finset (Fin (d + 1) → ZMod (2 * ℓ)) :=
  {x | IsOff (fun _ ↦ True) hd r (Fin.tail x) (σ (foldTime ℓ (x 0))) ∨
    IsOff (fun _ ↦ True) hd r (Fin.tail x) (σ (foldTime ℓ (x 0) + 1))}

theorem mem_offCells {σ : ℕ → ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    {x : Fin (d + 1) → ZMod (2 * ℓ)} : x ∈ offCells hd r σ ↔
      IsOff (fun _ ↦ True) hd r (Fin.tail x) (σ (foldTime ℓ (x 0))) ∨
        IsOff (fun _ ↦ True) hd r (Fin.tail x) (σ (foldTime ℓ (x 0) + 1)) := by
  simp [offCells]

/-- The phase of a cell that is not off. -/
theorem exists_phase_cell {σ : ℕ → ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    (hσ : ∀ n, σ (n + 1) 0 = σ n r) {x : Fin (d + 1) → ZMod (2 * ℓ)} (hx : x ∉ offCells hd r σ) :
    ∃ κ, InPhase hd r (phaseOf κ) (Fin.tail x) (σ (foldTime ℓ (x 0))) ∧
      InPhase hd r (phaseOf κ) (Fin.tail x) (σ (foldTime ℓ (x 0) + 1)) := by
  have h1 : ¬ (IsOff (fun _ ↦ True) hd r (Fin.tail x) (σ (foldTime ℓ (x 0))) ∨
      IsOff (fun _ ↦ True) hd r (Fin.tail x) (σ (foldTime ℓ (x 0) + 1))) :=
    fun h ↦ hx (mem_offCells.2 h)
  rw [not_or] at h1
  obtain ⟨κ, -, h2⟩ := exists_phaseOf h1.1
  obtain ⟨κ', -, h3⟩ := exists_phaseOf h1.2
  obtain rfl := phaseOf_injective (phase_eq_time h2 h3 (hσ _))
  exact ⟨κ, h2, h3⟩

/-- **Cells that are not off and belong to one box are in the same phase.** -/
theorem phase_eq_of_inBox {σ : ℕ → ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    {p x y : Fin (d + 1) → ZMod (2 * ℓ)} (hx : TorusClusters.InBox p x)
    (hy : TorusClusters.InBox p y) {κ κ' : Bool}
    (h : InPhase hd r (phaseOf κ) (Fin.tail x) (σ (foldTime ℓ (x 0))) ∧
      InPhase hd r (phaseOf κ) (Fin.tail x) (σ (foldTime ℓ (x 0) + 1)))
    (h' : InPhase hd r (phaseOf κ') (Fin.tail y) (σ (foldTime ℓ (y 0))) ∧
      InPhase hd r (phaseOf κ') (Fin.tail y) (σ (foldTime ℓ (y 0) + 1))) : κ = κ' := by
  obtain ⟨v, hv, hv'⟩ := exists_vertex_of_inBox (p := Fin.tail p) (a := Fin.tail x)
    (b := Fin.tail y) (fun i ↦ hx i.succ) fun i ↦ hy i.succ
  have h1 : foldTime ℓ (y 0) = foldTime ℓ (x 0) ∨ foldTime ℓ (y 0) = foldTime ℓ (x 0) + 1 ∨
      foldTime ℓ (x 0) = foldTime ℓ (y 0) + 1 := by
    have h2 := foldTime_add_one (p 0)
    rcases hx 0 with h3 | h3 <;> rcases hy 0 with h4 | h4 <;> rw [h3, h4] <;> tauto
  rcases h1 with h1 | h1 | h1
  · rw [h1] at h'
    exact phaseOf_eq_space h.1 h'.1 hv hv'
  · rw [h1] at h'
    exact phaseOf_eq_space h.2 h'.1 hv hv'
  · rw [h1] at h
    exact phaseOf_eq_space h.1 h'.2 hv hv'

/-- Few cubes are off in the first half slab, and nearly all are in the Higgs phase, or nearly
none. -/
def IsPure (hd : 2 ≤ d) (r N : ℕ) (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : Prop :=
  open scoped Classical in
  4 * N * #(offCubes hd r s) < (2 * ℓ) ^ d ∧
    (4 * N * #{b | InPhase hd r (phaseOf true) b s} < (2 * ℓ) ^ d ∨
      4 * N * #{b | ¬ InPhase hd r (phaseOf true) b s} < (2 * ℓ) ^ d)

open scoped Classical in
/-- **Nearly all cubes are in the Higgs phase, or nearly none**, if the components of the cells that
are off are small. -/
theorem cubes_pure {σ : ℕ → ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    (hσ : ∀ n, σ (n + 1) 0 = σ n r)
    (hL : ∀ γ ∈ clusters (boxGraph (2 * ℓ) (d + 1)) (offCells hd r σ), #γ < (2 * ℓ) ^ d)
    (hT : 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ) (d + 1)) (offCells hd r σ),
      (if Meets γ then (2 * d + 1) * #γ else 0) < (2 * ℓ) ^ d) : IsPure hd r N (σ 0) := by
  set K := offCells hd r σ with hK
  set κ : (Fin (d + 1) → ZMod (2 * ℓ)) → ZMod 2 := fun x ↦
    if InPhase hd r (phaseOf true) (Fin.tail x) (σ (foldTime ℓ (x 0))) then 1 else 0 with hκd
  have hval : ∀ {x κ'}, InPhase hd r (phaseOf κ') (Fin.tail x) (σ (foldTime ℓ (x 0))) →
      κ x = if κ' = true then 1 else 0 := fun {x κ'} h ↦ by
    have h1 : InPhase hd r (phaseOf true) (Fin.tail x) (σ (foldTime ℓ (x 0))) ↔ κ' = true := by
      refine ⟨fun h2 ↦ ?_, fun h2 ↦ h2 ▸ h⟩
      have hv : VertexIn (Fin.tail x) (Fin.tail x) := fun i ↦ near_self _
      exact phaseOf_eq_space h h2 hv hv
    simp only [hκd, h1]
  have hκ : ∀ p a b, TorusClusters.InBox p a → TorusClusters.InBox p b → a ∉ K → b ∉ K →
      κ a = κ b := fun p a b ha hb hak hbk ↦ by
    obtain ⟨κ₁, h3⟩ := exists_phase_cell hσ hak
    obtain ⟨κ₂, h4⟩ := exists_phase_cell hσ hbk
    rw [hval h3.1, hval h4.1, phase_eq_of_inBox ha hb h3 h4]
  obtain ⟨c, hc⟩ := SliceClusters.exists_sea hκ hL
  have hoff := card_slice_le (L := 2 * ℓ) (d := d) (K := K)
  set T := ∑ γ ∈ clusters (boxGraph (2 * ℓ) (d + 1)) K,
    if Meets γ then (2 * d + 1) * #γ else 0 with hTd
  have hlt : ∀ {n : ℕ}, n ≤ T → 4 * N * n < (2 * ℓ) ^ d := fun h ↦
    (Nat.mul_le_mul_left _ h).trans_lt hT
  have h0 : ∀ y, κ (at' 0 y) = if InPhase hd r (phaseOf true) y (σ 0) then 1 else 0 := fun y ↦ by
    simp [hκd, at']
  refine ⟨hlt (le_trans (card_le_card fun y hy ↦ mem_filter.2 ⟨mem_univ _,
    mem_offCells.2 (.inl ?_)⟩) hoff), ?_⟩
  · have h2 : IsOff (fun _ ↦ True) hd r y (σ 0) := by simpa [offCubes] using hy
    simpa [at'] using h2
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 c with rfl | rfl
  · refine .inl (hlt (le_trans (card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) hc))
    rw [h0, ite_eq_left (mem_filter.1 hp).2]
    decide
  · refine .inr (hlt (le_trans (card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) hc))
    rw [h0, ite_eq_right (mem_filter.1 hp).2]
    decide

open scoped Classical in
/-- The number of the aligned links. -/
def alignedCard (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : ℕ :=
  #{e | (squares (2 * ℓ) d).Aligned e U}

open scoped Classical in
/-- The links that begin at given cubes. -/
theorem card_links_le {P : Link (2 * ℓ) d → Prop} {B : Finset (Fin d → ZMod (2 * ℓ))}
    (h : ∀ e, P e → e.1 ∈ B) : #{e | P e} ≤ d * #B := by
  refine (card_le_card (t := B ×ˢ univ) fun e he ↦ mem_product.2
    ⟨h e (mem_filter.1 he).2, mem_univ _⟩).trans (le_of_eq ?_)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

open scoped Classical in
/-- **If nearly all cubes are in one phase, then the density of the aligned links is not
intermediate.** -/
theorem not_window (hs : IsPure hd r N s) :
    ¬ (d * (2 * ℓ) ^ d ≤ 2 * N * alignedCard (s 0) ∧
      2 * N * alignedCard (s 0) + d * (2 * ℓ) ^ d ≤ 2 * N * (d * (2 * ℓ) ^ d)) := by
  obtain ⟨h3, h1⟩ := hs
  set V := (2 * ℓ) ^ d with hV
  have hcard : Fintype.card (Fin d → ZMod (2 * ℓ)) = V := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hal : ∀ {e : Link (2 * ℓ) d} {κ}, InPhase hd r (phaseOf κ) e.1 s →
      ((squares (2 * ℓ) d).Aligned e (s 0) ↔ κ = true) := fun {e κ} h ↦ by
    refine (aligned_iff_phase h (e := e) ⟨rfl, fun _ _ ↦ near_self _⟩ (Nat.zero_le r)).trans ?_
    cases κ <;> simp [phaseOf]
  have hE : alignedCard (s 0) + #{e | ¬ (squares (2 * ℓ) d).Aligned e (s 0)} = d * V := by
    rw [alignedCard, card_filter_add_card_filter_not, card_univ, Fintype.card_prod, hcard,
      Fintype.card_fin, mul_comm]
  rintro ⟨h4, h5⟩
  rcases h1 with h8 | h8
  · -- the torus is confined
    have h9 : alignedCard (s 0) ≤ d * (#{b | InPhase hd r (phaseOf true) b s} +
        #(offCubes hd r s)) := by
      refine (card_links_le (B := ({b | InPhase hd r (phaseOf true) b s} : Finset _) ∪
        offCubes hd r s) fun e he ↦ ?_).trans (Nat.mul_le_mul_left _ (card_union_le _ _))
      by_cases h10 : IsOff (fun _ ↦ True) hd r e.1 s
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h10⟩)
      · obtain ⟨κ, -, h11⟩ := exists_phaseOf h10
        obtain rfl := (hal h11).1 he
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h11⟩)
    have h10 := Nat.mul_le_mul_left (2 * N) h9
    have h11 : d * (4 * N * #{b | InPhase hd r (phaseOf true) b s} +
        4 * N * #(offCubes hd r s)) < d * (V + V) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith
  · have h9 : #{e | ¬ (squares (2 * ℓ) d).Aligned e (s 0)} ≤
        d * #{b | ¬ InPhase hd r (phaseOf true) b s} := by
      convert card_links_le (P := fun e ↦ ¬ (squares (2 * ℓ) d).Aligned e (s 0))
        (B := {b | ¬ InPhase hd r (phaseOf true) b s}) fun e he ↦
          mem_filter.2 ⟨mem_univ _, fun h ↦ he ((hal h).2 rfl)⟩
    have h10 := Nat.mul_le_mul_left (2 * N) h9
    have h11 : d * (4 * N * #{b | ¬ InPhase hd r (phaseOf true) b s}) < d * V :=
      Nat.mul_lt_mul_of_pos_left h8 (by omega)
    have h12 := congrArg (2 * N * ·) hE
    simp only [mul_add] at h12
    linarith

end Slab

/-! ### The closed histories -/

variable {G : Type*} [Group G] [Fintype G]

/-- The configurations with an intermediate number `n` of the links with a property. -/
def IsIntermediate (d ℓ N n : ℕ) : Prop :=
  d * (2 * ℓ) ^ d ≤ 2 * N * n ∧ 2 * N * n + d * (2 * ℓ) ^ d ≤ 2 * N * (d * (2 * ℓ) ^ d)

/-- The part of the intermediate densities. -/
def windowPart (d ℓ N : ℕ) : ℝ :=
  3 * (2 * ℓ) ^ (d + 1) * Real.exp (-((2 * ℓ) ^ d / (8 * N)))

/-- The cell of a cube of the folded window, in the space-time of the closed histories. -/
def unfoldCell (m j : ℕ) (x : Fin (d + 1) → ZMod (2 * ℓ)) : SpaceTime (Fin d) ℓ m :=
  fun i ↦ match i with
  | none => ((foldTime ℓ (x 0) + j : ℕ) : ZMod (2 * m))
  | some i => x i.succ

/-- At most two cells of the folded window have the same cell. -/
theorem card_unfoldCell_le {m j : ℕ} (hm : ℓ ≤ m) (hj : j ≤ 1) (c : SpaceTime (Fin d) ℓ m) :
    #{x : Fin (d + 1) → ZMod (2 * ℓ) | unfoldCell m j x = c} ≤ 2 := by
  rcases eq_empty_or_nonempty ({x | unfoldCell m j x = c} : Finset (Fin (d + 1) → ZMod (2 * ℓ)))
    with h | ⟨x₀, hx₀⟩
  · rw [h]
    simp
  have h0 : unfoldCell m j x₀ = c := (mem_filter.1 hx₀).2
  have h1 : ∀ x ∈ ({x | unfoldCell m j x = c} : Finset (Fin (d + 1) → ZMod (2 * ℓ))),
      foldTime ℓ (x 0) = foldTime ℓ (x₀ 0) ∧ Fin.tail x = Fin.tail x₀ := fun x hx ↦ by
    have h2 : unfoldCell m j x = unfoldCell m j x₀ := (mem_filter.1 hx).2.trans h0.symm
    refine ⟨?_, funext fun i ↦ congrFun h2 (some i)⟩
    have h3 : ((foldTime ℓ (x 0) + j : ℕ) : ZMod (2 * m)) =
        ((foldTime ℓ (x₀ 0) + j : ℕ) : ZMod (2 * m)) := congrFun h2 none
    have h4 := foldTime_lt (x 0)
    have h5 := foldTime_lt (x₀ 0)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at h3
    omega
  refine le_trans (card_le_card_of_injOn (fun x ↦ x 0) (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_)
    (card_foldTime_le (ℓ := ℓ) (foldTime ℓ (x₀ 0)))
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h1 x hx).1⟩)
  · rw [← at_tail x, ← at_tail y, (h1 x hx).2, (h1 y hy).2]
    exact congrArg (at' · _) hxy

open scoped Classical in
/-- **The joint bound for the cells of the folded window that are off.** -/
theorem joint_le {hd : 2 ≤ d} {σ a b J h v : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) {m r : ℕ} [NeZero m] [NeZero r] (hm : ℓ ≤ m)
    (H : OffBound G ℓ (fun _ ↦ True) hd σ a b J h (v ^ 4) m r)
    (A : Finset (Fin (d + 1) → ZMod (2 * ℓ))) :
    (∑ g : Hist G d ℓ m r,
      if A ⊆ offCells hd r (fun n ↦ ReflectedCells.slab g (n : ZMod (2 * m))) then
        slabWeight σ a b J h g else 0) ≤
      (∑ g : Hist G d ℓ m r, slabWeight σ a b J h g) * (2 * v) ^ #A := by
  have hW0 := fun g : Hist G d ℓ m r ↦ slabWeight_nonneg (b := b) (h := h) hσ ha hJ g
  set B : Hist G d ℓ m r → SpaceTime (Fin d) ℓ m → Prop := fun g c ↦
    IsOff (fun _ ↦ True) hd r (space c) (ReflectedCells.slab g (c none)) with hB
  have hZ0 : 0 ≤ ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g := sum_nonneg fun g _ ↦ hW0 g
  have h5 := card_unfoldCell_le (d := d) (ℓ := ℓ) (m := m) (j := 0) hm zero_le_one
  have h6 := card_unfoldCell_le (d := d) (ℓ := ℓ) (m := m) (j := 1) hm le_rfl
  have h1 := sum_either_le (B := B) (π₀ := unfoldCell (d := d) (ℓ := ℓ) m 0)
    (π₁ := unfoldCell m 1) hW0 hZ0 hv hv1 (fun S ↦ by convert H S) (fun c ↦ by convert h5 c)
    (fun c ↦ by convert h6 c) A
  refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h1
  have h2 : offCells hd r (fun n ↦ ReflectedCells.slab g (n : ZMod (2 * m))) =
      ({x | B g (unfoldCell m 0 x) ∨ B g (unfoldCell m 1 x)} : Finset _) := by
    ext x
    rw [mem_offCells, mem_filter]
    exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩
  rw [h2]
  congr!

open scoped Classical in
/-- **Intermediate densities are improbable** in the closed histories. -/
theorem sum_window_le {hd : 2 ≤ d} {σ a b J h v : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) {m r : ℕ} [NeZero m] [NeZero r] (hm : ℓ ≤ m)
    (H : OffBound G ℓ (fun _ ↦ True) hd σ a b J h (v ^ 4) m r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 16 * N * largeness d (2 * v) ≤ 1) :
    (∑ g : Hist G d ℓ m r, if IsIntermediate d ℓ N (alignedCard (ReflectedCells.conf g 0)) then
      slabWeight σ a b J h g else 0) ≤
      windowPart d ℓ N * ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g := by
  classical
  have hW0 := fun g : Hist G d ℓ m r ↦ slabWeight_nonneg (b := b) (h := h) hσ ha hJ g
  have hZ0 : 0 ≤ ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g := sum_nonneg fun g _ ↦ hW0 g
  have h0 : ∀ g : Hist G d ℓ m r, ReflectedCells.slab g 0 0 = ReflectedCells.conf g 0 := fun g ↦ by
    funext e
    simp [ReflectedCells.slab, ReflectedCells.conf]
  -- the cells in the window
  set τ : Hist G d ℓ m r → ℕ → ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G :=
    fun g n ↦ ReflectedCells.slab g (n : ZMod (2 * m)) with hτ
  have hτ1 : ∀ g n, τ g (n + 1) 0 = τ g n r := fun g n ↦ by
    funext e
    simp only [hτ, ReflectedCells.slab, Nat.cast_add, Nat.cast_one, map_add,
      HistoryCells.slabStart_one, Nat.cast_zero, add_zero]
  have hbad := joint_le hσ ha hJ hv hv1 hm H
  have h1 := SliceClusters.sum_bad_le (L := 2 * ℓ) hW0 hZ0 (by positivity) hbad hN hsmall
  push_cast at h1
  refine (sum_le_sum fun g _ ↦ ?_).trans h1
  by_cases h2 : IsIntermediate d ℓ N (alignedCard (ReflectedCells.conf g 0))
  · rw [ite_eq_left h2, ite_eq_right fun h3 ↦ ?_]
    refine not_window (cubes_pure (N := N) (hτ1 g) h3.1 h3.2) ?_
    have h4 : τ g 0 0 = ReflectedCells.conf g 0 := by
      rw [← h0]
      simp only [hτ, Nat.cast_zero]
    rw [h4]
    exact h2
  · rw [ite_eq_right h2]
    split_ifs
    exacts [le_rfl, hW0 g]

/-! ### The ground state -/

/-- The sum over the links and matter variables of a function of the links in the unitary gauge. -/
theorem sum_dress {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (Λ : Lattice V E) (F : (E → G) → ℝ) :
    ∑ U : E ⊕ V → G, F (MatterVariables.dress Λ U) = Fintype.card (V → G) * ∑ g, F g := by
  have h1 : ∀ φ : V → G, ∑ g : E → G, F (MatterVariables.dress Λ (Sum.elim g φ)) = ∑ g, F g :=
    fun φ ↦ by
      refine Fintype.sum_equiv (Equiv.piCongrRight fun e ↦ (Equiv.mulLeft (φ (Λ.src e))⁻¹).trans
        (Equiv.mulRight (φ (Λ.dst e)))) _ _ fun g ↦ congrArg F (funext fun e ↦ ?_)
      rw [MatterVariables.dress_apply]
      rfl
  calc _ = ∑ x : (E → G) × (V → G), F (MatterVariables.dress Λ (Sum.elim x.1 x.2)) :=
        Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun U ↦ by
          congr 2
          exact (Sum.elim_comp_inl_inr U).symm
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **Intermediate densities are improbable in the ground state**, for the configurations of the
links. -/
theorem window_le [DecidableEq G] {hd : 2 ≤ d} {σ a b J h v l : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hJ : 0 < J) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (H : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      OffBound G ℓ (fun _ ↦ True) hd σ a b J h (v ^ 4) m r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 16 * N * largeness d (2 * v) ≤ 1) {Ω : (Link (2 * ℓ) d → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω =
      l • Ω) :
    ∑ g with IsIntermediate d ℓ N #{e | g e = 1}, Ω g ^ 2 ≤
      windowPart d ℓ N * ∑ g, Ω g ^ 2 := by
  set Λ := hypercubicTorus (2 * ℓ) d with hΛ
  set Q : (Link (2 * ℓ) d → G) → Prop := fun g ↦ IsIntermediate d ℓ N #{e | g e = 1} with hQ
  have h0 : ∀ U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
      alignedCard U = #{e | MatterVariables.dress Λ U e = 1} := fun U ↦ by
    unfold alignedCard
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact MatterVariables.aligned_iff (Λ := hypercubicTorus (2 * ℓ) d) e U
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (H.and (eventually_ge_atTop ℓ))
  have h1 := CircleLaw.weight_le_of_circle
    (a := fun e : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) ↦ σ * Squares.rate a J e)
    (fun e ↦ mul_pos hσ (by rcases e with e | v; exacts [ha, hJ]))
      ((isTop_dress (hypercubicSquares (2 * ℓ) d) hΩ hl).scale σ)
        (fun U ↦ Q (MatterVariables.dress Λ U)) (m₀ := m₀) (ε := windowPart d ℓ N) fun m hm _ ↦ by
      filter_upwards [(hm₀ m hm).1] with r hr _
      have h2 := sum_window_le hσ.le ha.le hJ.le hv hv1 (hm₀ m hm).2 hr hN hsmall
      have h4 : ∀ g : Hist G d ℓ m r, CircleLaw.law
          (fun e ↦ (r : ℝ)⁻¹ * (σ * Squares.rate a J e / Fintype.card G))
            (fun U ↦ Real.exp ((r : ℝ)⁻¹ * (σ * pot (hypercubicSquares (2 * ℓ) d) b h U))) g =
          slabWeight σ a b J h g := slabLaw_eq_slabWeight hd
      simp only [h4]
      refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h2
      simp only [hQ, ← h0]
      rfl
  have h2 := sum_dress Λ fun g ↦ if Q g then Ω g ^ 2 else 0
  have h3 := sum_dress Λ fun g ↦ Ω g ^ 2
  rw [h3, mul_left_comm] at h1
  rw [sum_filter]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1)
    (Nat.cast_pos.2 (Fintype.card_pos (α := (Fin d → ZMod (2 * ℓ)) → G)))
  rw [← h2, sum_filter]

end LGT.Hypercubic

end
