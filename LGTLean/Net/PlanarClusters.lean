/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterMoments
import LGTLean.Net.ContourFields
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two phases on a square torus

Let `K` be a set of cells of the torus `(ℤ/L)²`, and let the other cells be of two kinds, such that
two of them in one `2 × 2` square are of the same kind.

* `LGT.PlanarClusters.exists_sea`: **if each connected component of `K` has less than `L / 2` cells,
  then all cells outside of `K` are of one kind, up to at most `Σ #γ²` cells**, the sum over the
  components `γ`.
* `LGT.PlanarClusters.sum_bad_plane_le`: if given cells belong to a random set `K` with at most the
  weight `Z u ^ #A`, then a component with at least `L / 2` cells, or a sum `Σ #γ² ≥ L² / (4 N)`,
  has at most the weight `3 L² e^{-L/(4 N)} Z`.

*Proof.* Take the change of the kind from a cell to its neighbour, as an element of `ℤ/2`. Each
component has its own part of this field, the changes at its cells. In a square there are cells of
at most one component, so each part has no flux. A component misses two adjacent columns and a row,
so its part is the gradient of a potential (`LGT.ContourField.exists_potential`), which vanishes
outside of the rows and columns of the component. Outermost contours are not needed.
-/

open Finset Function

noncomputable section

namespace LGT.PlanarClusters

open RandomClusters ContourField

variable {L : ℕ}

/-- The cells of the square at `p`. -/
def box (p : ZMod L × ZMod L) : Finset (ZMod L × ZMod L) :=
  {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}

/-- Two cells are neighbours if they belong to one square. -/
def boxGraph (L : ℕ) : SimpleGraph (ZMod L × ZMod L) where
  Adj a b := a ≠ b ∧ ∃ p, a ∈ box p ∧ b ∈ box p
  symm := ⟨fun _ _ ⟨h, p, h1, h2⟩ ↦ ⟨h.symm, p, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem mem_box {p a : ZMod L × ZMod L} : a ∈ box p ↔
    ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ a = (p.1 + i, p.2 + j) := by
  constructor
  · intro h
    simp only [box, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, 1, by simp⟩]
  · rintro ⟨i, j, hi, hj, rfl⟩
    interval_cases i <;> interval_cases j <;> simp [box]

open scoped Classical in
/-- A cell has at most nine neighbours, if it counts as one. -/
theorem degree_boxGraph_le [NeZero L] (a : ZMod L × ZMod L) : (boxGraph L).degree a ≤ 9 := by
  set φ : Fin 3 × Fin 3 → ZMod L × ZMod L := fun z ↦
    (a.1 + ((z.1 : ℕ) : ZMod L) - 1, a.2 + ((z.2 : ℕ) : ZMod L) - 1) with hφ
  have h1 : (boxGraph L).neighborFinset a ⊆ univ.image φ := fun b hb ↦ by
    have hadj : (boxGraph L).Adj a b := by simpa using hb
    obtain ⟨-, p, h1, h2⟩ := hadj
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_box.1 h1
    obtain ⟨i', j', hi', hj', rfl⟩ := mem_box.1 h2
    refine mem_image.2 ⟨(⟨1 + i' - i, by omega⟩, ⟨1 + j' - j, by omega⟩), mem_univ _, ?_⟩
    simp only [hφ]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [Nat.cast_sub (by omega)] <;> push_cast <;> ring
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (card_le_card h1).trans (card_image_le.trans (by simp))

/-! ### The part of a component -/

variable {K : Finset (ZMod L × ZMod L)} {κ : ZMod L × ZMod L → ZMod 2}

/-- The change of `κ` in the direction `0` or `1`. -/
def change (κ : ZMod L × ZMod L → ZMod 2) (p : ZMod L × ZMod L) (b : Bool) : ZMod 2 :=
  κ p + κ (bif b then (p.1, p.2 + 1) else (p.1 + 1, p.2))

/-- The part of the change at the cells of `γ`. -/
def part (κ : ZMod L × ZMod L → ZMod 2) (γ : Finset (ZMod L × ZMod L)) (p : ZMod L × ZMod L)
    (b : Bool) : ZMod 2 :=
  if p ∈ γ ∨ (bif b then (p.1, p.2 + 1) else (p.1 + 1, p.2)) ∈ γ then change κ p b else 0

/-- On a square with a cell of a component the part is the whole change. -/
theorem part_eq_change (hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (ZMod L × ZMod L)} (hγ : γ ∈ clusters (boxGraph L) K) {p c : ZMod L × ZMod L}
    (hc : c ∈ box p) (hcγ : c ∈ γ) {a : ZMod L × ZMod L} {b : Bool} (ha : a ∈ box p)
    (ha' : (bif b then (a.1, a.2 + 1) else (a.1 + 1, a.2)) ∈ box p) :
    part κ γ a b = change κ a b := by
  have h1 : ∀ d ∈ box p, d ∈ K → d ∈ γ := fun d hd hdK ↦ by
    by_cases h : c = d
    · exact h ▸ hcγ
    · exact mem_of_adj hγ hcγ hdK ⟨h, p, hc, hd⟩
  unfold part
  split_ifs with h
  · rfl
  · push Not at h
    rw [change, hκ p a ha _ ha' (fun h2 ↦ h.1 (h1 _ ha h2)) fun h2 ↦ h.2 (h1 _ ha' h2)]
    exact (CharTwo.add_self_eq_zero _).symm

/-- **The part of a component has no flux.** -/
theorem part_flux (hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (ZMod L × ZMod L)} (hγ : γ ∈ clusters (boxGraph L) K) (p : ZMod L × ZMod L) :
    part κ γ p false + part κ γ (p.1 + 1, p.2) true + part κ γ (p.1, p.2 + 1) false +
      part κ γ p true = 0 := by
  by_cases h : ∃ c ∈ box p, c ∈ γ
  · obtain ⟨c, hc, hcγ⟩ := h
    have h1 := fun {a b} ↦ part_eq_change hκ hγ hc hcγ (a := a) (b := b)
    rw [h1 (by simp [box]) (by simp [box]), h1 (by simp [box]) (by simp [box]),
      h1 (by simp [box]) (by simp [box]), h1 (by simp [box]) (by simp [box])]
    simp only [change, Bool.cond_true, Bool.cond_false]
    linear_combination CharTwo.add_self_eq_zero (κ p) +
      CharTwo.add_self_eq_zero (κ (p.1 + 1, p.2)) +
      CharTwo.add_self_eq_zero (κ (p.1, p.2 + 1)) +
      CharTwo.add_self_eq_zero (κ (p.1 + 1, p.2 + 1))
  · push Not at h
    have h1 : ∀ a b, a ∈ box p → (bif b then (a.1, a.2 + 1) else (a.1 + 1, a.2)) ∈ box p →
        part κ γ a b = 0 := fun a b ha hb ↦ ite_eq_right fun h2 ↦ h2.elim (h a ha) (h _ hb)
    rw [h1 _ _ (by simp [box]) (by simp [box]), h1 _ _ (by simp [box]) (by simp [box]),
      h1 _ _ (by simp [box]) (by simp [box]), h1 _ _ (by simp [box]) (by simp [box])]
    simp

/-- **The parts add up to the whole change.** -/
theorem sum_part (hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b)
    (p : ZMod L × ZMod L) (b : Bool) :
    ∑ γ ∈ clusters (boxGraph L) K, part κ γ p b = change κ p b := by
  set p' : ZMod L × ZMod L := bif b then (p.1, p.2 + 1) else (p.1 + 1, p.2) with hp'
  have hp1 : p ∈ box p := by simp [box]
  have hp2 : p' ∈ box p := by cases b <;> simp [hp', box]
  by_cases h : ∃ c ∈ box p, c ∈ K ∧ (c = p ∨ c = p')
  · obtain ⟨c, hc, hcK, hcp⟩ := h
    have h1 := clusterAt_mem (G := boxGraph L) hcK
    have h2 := self_mem_clusterAt (G := boxGraph L) hcK
    -- a cell of this pair belongs to one component only
    have h3 : ∀ γ ∈ clusters (boxGraph L) K, γ ≠ clusterAt (boxGraph L) K c →
        part κ γ p b = 0 := fun γ hγ hne ↦ by
      have h4 : ∀ d ∈ box p, d ∈ γ → False := fun d hd hdγ ↦ by
        have h5 : c ∈ γ := by
          by_cases h6 : d = c
          · exact h6 ▸ hdγ
          · exact mem_of_adj hγ hdγ hcK ⟨h6, p, hd, hc⟩
        exact disjoint_left.1 (disjoint_clusters hγ h1 hne) h5 h2
      exact ite_eq_right fun h3 ↦ h3.elim (h4 _ hp1) (h4 _ hp2)
    rw [sum_eq_single_of_mem _ h1 h3]
    exact part_eq_change hκ h1 hc h2 hp1 hp2
  · push Not at h
    have h1 : p ∉ K := fun hK ↦ (h p hp1 hK).1 rfl
    have h2 : p' ∉ K := fun hK ↦ (h p' hp2 hK).2 rfl
    rw [change, ← hp', hκ p p hp1 p' hp2 h1 h2, CharTwo.add_self_eq_zero]
    refine sum_eq_zero fun γ hγ ↦ ite_eq_right fun h3 ↦ ?_
    exact h3.elim (fun h4 ↦ h1 (subset_of_mem_clusters hγ h4))
      fun h4 ↦ h2 (subset_of_mem_clusters hγ h4)

variable [NeZero L]

/-- Few cells miss two adjacent columns and a row. -/
theorem exists_free {γ : Finset (ZMod L × ZMod L)} (hL : 2 * #γ < L) :
    (∃ x, ∀ p ∈ γ, p.1 ≠ x ∧ p.1 ≠ x + 1) ∧ ∃ y, ∀ p ∈ γ, p.2 ≠ y := by
  have hcard : #(univ : Finset (ZMod L)) = L := by rw [card_univ, ZMod.card]
  constructor
  · have h1 : #(γ.image Prod.fst ∪ γ.image fun p ↦ p.1 - 1) < #(univ : Finset (ZMod L)) := by
      rw [hcard]
      refine lt_of_le_of_lt ((card_union_le _ _).trans
        (add_le_add card_image_le card_image_le)) (by omega)
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card h1
    rw [mem_union, not_or] at hx
    exact ⟨x, fun p hp ↦ ⟨fun h ↦ hx.1 (mem_image.2 ⟨p, hp, h⟩),
      fun h ↦ hx.2 (mem_image.2 ⟨p, hp, by rw [h]; ring⟩)⟩⟩
  · have h1 : #(γ.image Prod.snd) < #(univ : Finset (ZMod L)) := by
      rw [hcard]
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card h1
    exact ⟨y, fun p hp h ↦ hy (mem_image.2 ⟨p, hp, h⟩)⟩

/-- **The potential of a component**: it vanishes outside of its rows and columns. -/
theorem exists_potential_part (hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (ZMod L × ZMod L)} (hγ : γ ∈ clusters (boxGraph L) K) (hL : 2 * #γ < L) :
    ∃ ψ : ZMod L × ZMod L → ZMod 2, (∀ p b, change ψ p b = part κ γ p b) ∧
      ∀ p, ψ p ≠ 0 → p ∈ γ.image Prod.fst ×ˢ γ.image Prod.snd := by
  obtain ⟨⟨x₀, hx₀⟩, y₀, hy₀⟩ := exists_free hL
  -- the same field on the three-dimensional torus
  set q : TorusSite 3 L → ZMod L × ZMod L := fun x ↦ (x 0, x 1) with hq
  set f : Face L → ZMod 2 := fun e ↦ if e.2 = 0 then part κ γ (q e.1) false else
    if e.2 = 1 then part κ γ (q e.1) true else 0 with hf
  have h0 : ∀ x : TorusSite 3 L, q (x + torusUnit 0) = ((q x).1 + 1, (q x).2) := fun x ↦
    Prod.ext (add_torusUnit_self x 0) (add_torusUnit_ne x (by decide))
  have h1 : ∀ x : TorusSite 3 L, q (x + torusUnit 1) = ((q x).1, (q x).2 + 1) := fun x ↦
    Prod.ext (add_torusUnit_ne x (by decide)) (add_torusUnit_self x 1)
  have h2 : ∀ x : TorusSite 3 L, q (x + torusUnit 2) = q x := fun x ↦
    Prod.ext (add_torusUnit_ne x (by decide)) (add_torusUnit_ne x (by decide))
  have f0 : ∀ x, f (x, 0) = part κ γ (q x) false := fun x ↦ by simp [hf]
  have f1 : ∀ x, f (x, 1) = part κ γ (q x) true := fun x ↦ by simp [hf]
  have f2 : ∀ x, f (x, 2) = 0 := fun x ↦ by simp [hf]
  have hflux : FluxFree f := fun x i j ↦ by
    have h3 := part_flux hκ hγ (q x)
    have h4 := fun y : ZMod 2 ↦ CharTwo.add_self_eq_zero y
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, f0, f1, f2, h0, h1, h2, add_zero,
        zero_add]
    · linear_combination h4 (part κ γ (q x) false) +
        h4 (part κ γ ((q x).1 + 1, (q x).2) false)
    · exact h3
    · exact h4 _
    · linear_combination h3
    · linear_combination h4 (part κ γ (q x) true) + h4 (part κ γ ((q x).1, (q x).2 + 1) true)
    · exact h4 _
    · exact h4 _
    · exact h4 _
  have hcol : ∀ p : ZMod L × ZMod L, (∀ c ∈ γ, c.1 ≠ p.1) → part κ γ p true = 0 := fun p hp ↦
    ite_eq_right fun h ↦ h.elim (fun h ↦ hp _ h rfl) fun h ↦ hp _ h rfl
  have hrow : ∀ p : ZMod L × ZMod L, (∀ c ∈ γ, c.2 ≠ p.2) → part κ γ p false = 0 := fun p hp ↦
    ite_eq_right fun h ↦ h.elim (fun h ↦ hp _ h rfl) fun h ↦ hp _ h rfl
  have hgrad := exists_potential hflux (h₀ := x₀) (h₁ := y₀) (fun x i hx ↦ by
    have h3 : ∀ c ∈ γ, c.1 ≠ (q x).1 := fun c hc h ↦ (hx₀ c hc).1 (h.trans hx)
    fin_cases i
    · change f (x, 0) = 0
      rw [f0]
      refine ite_eq_right fun h ↦ h.elim (fun h ↦ h3 _ h rfl) fun h ↦ (hx₀ _ h).2 ?_
      change x 0 + 1 = x₀ + 1
      rw [hx]
    · change f (x, 1) = 0
      rw [f1, hcol _ h3]
    · exact f2 x) fun x hx ↦ by
      rw [f0, hrow _ fun c hc h ↦ hy₀ c hc (h.trans hx)]
  set Ψ : TorusSite 3 L → ZMod 2 := fun x ↦ lineSum f x (x₀ - x 0).val with hΨ
  -- back to the plane
  set i : ZMod L × ZMod L → TorusSite 3 L := fun p ↦ ![p.1, p.2, 0] with hi
  have i0 : ∀ p : ZMod L × ZMod L, i p + torusUnit 0 = i (p.1 + 1, p.2) := fun p ↦ by
    funext c
    fin_cases c <;> simp [hi, torusUnit]
  have i1 : ∀ p : ZMod L × ZMod L, i p + torusUnit 1 = i (p.1, p.2 + 1) := fun p ↦ by
    funext c
    fin_cases c <;> simp [hi, torusUnit]
  have hch : ∀ p b, change (Ψ ∘ i) p b = part κ γ p b := fun p b ↦ by
    cases b
    · have h3 := congrFun hgrad (i p, 0)
      simp only [grad, i0, f0] at h3
      exact h3
    · have h3 := congrFun hgrad (i p, 1)
      simp only [grad, i1, f1] at h3
      exact h3
  refine ⟨Ψ ∘ i, hch, fun p hp ↦ ?_⟩
  -- a row without cells of the component
  have hzero : ∀ p : ZMod L × ZMod L, (∀ c ∈ γ, c.2 ≠ p.2) → (Ψ ∘ i) p = 0 := fun p hp ↦ by
    change ∑ j ∈ range _, f (i p + j • torusUnit 0, 0) = 0
    refine sum_eq_zero fun j _ ↦ ?_
    rw [f0]
    refine hrow _ fun c hc ↦ ?_
    change c.2 ≠ (i p + j • torusUnit 0 : TorusSite 3 L) 1
    rw [line_ne _ _ (by decide)]
    exact hp c hc
  by_contra hmem
  rw [mem_product, not_and_or] at hmem
  rcases hmem with h3 | h3
  · have h4 : ∀ c ∈ γ, c.1 ≠ p.1 := fun c hc h ↦ h3 (mem_image.2 ⟨c, hc, h⟩)
    -- the potential is constant in the column
    have h5 : ∀ n : ℕ, (Ψ ∘ i) (p.1, y₀ + n) = 0 := fun n ↦ by
      induction n with
      | zero => exact hzero _ (by simpa using hy₀)
      | succ n ih =>
        have h6 := hch (p.1, y₀ + n) true
        rw [hcol (p.1, y₀ + n) h4, change, ih, zero_add] at h6
        have h7 : (p.1, y₀ + ((n + 1 : ℕ) : ZMod L)) = (p.1, y₀ + n + 1) := by
          push_cast
          rw [add_assoc]
        rw [h7]
        exact h6
    have h6 := h5 (p.2 - y₀).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h6
    exact hp h6
  · exact hp (hzero p fun c hc h ↦ h3 (mem_image.2 ⟨c, hc, h⟩))

/-- A function without changes is constant. -/
theorem eq_of_change {ψ : ZMod L × ZMod L → ZMod 2} (h : ∀ p b, change ψ p b = 0)
    (p p' : ZMod L × ZMod L) : ψ p = ψ p' := by
  have h1 : ∀ (x y : ZMod L) (n : ℕ), ψ (x + n, y) = ψ (x, y) := fun x y n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := CharTwo.add_eq_zero.1 (h (x + n, y) false)
      rw [← ih, h2]
      push_cast
      rw [add_assoc]
      rfl
  have h2 : ∀ (x y : ZMod L) (n : ℕ), ψ (x, y + n) = ψ (x, y) := fun x y n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := CharTwo.add_eq_zero.1 (h (x, y + n) true)
      rw [← ih, h2]
      push_cast
      rw [add_assoc]
      rfl
  have h3 := h1 p.1 p.2 (p'.1 - p.1).val
  have h4 := h2 p'.1 p.2 (p'.2 - p.2).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h3 h4
  exact h3.symm.trans h4.symm

open scoped Classical in
/-- **All cells are of one kind, up to those near the components.** -/
theorem exists_sea (hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b)
    (hL : ∀ γ ∈ clusters (boxGraph L) K, 2 * #γ < L) :
    ∃ c : ZMod 2, #{p | κ p ≠ c} ≤ ∑ γ ∈ clusters (boxGraph L) K, #γ ^ 2 := by
  have h1 := fun γ : clusters (boxGraph L) K ↦
    exists_potential_part hκ γ.property (hL _ γ.property)
  choose ψ hψ1 hψ2 using h1
  have h2 : ∀ p b, change (fun p ↦ κ p + ∑ γ, ψ γ p) p b = 0 := fun p b ↦ by
    have h3 : change (fun p ↦ κ p + ∑ γ, ψ γ p) p b = change κ p b + ∑ γ, change (ψ γ) p b := by
      simp only [change, sum_add_distrib]
      ring
    rw [h3, ← sum_part hκ p b, sum_congr rfl fun γ _ ↦ hψ1 γ p b,
      ← sum_coe_sort (clusters (boxGraph L) K) fun γ ↦ part κ γ p b]
    exact CharTwo.add_self_eq_zero _
  refine ⟨κ 0 + ∑ γ, ψ γ 0, ?_⟩
  have h3 : ({p | κ p ≠ κ 0 + ∑ γ, ψ γ 0} : Finset (ZMod L × ZMod L)) ⊆
      univ.biUnion fun γ : clusters (boxGraph L) K ↦
        γ.val.image Prod.fst ×ˢ γ.val.image Prod.snd := fun p hp ↦ by
    have h4 : κ p + ∑ γ, ψ γ p = κ 0 + ∑ γ, ψ γ 0 := eq_of_change h2 p 0
    have h5 : ∑ γ, ψ γ p ≠ 0 := fun h ↦ by
      rw [h, add_zero] at h4
      exact (mem_filter.1 hp).2 h4
    obtain ⟨γ, -, h6⟩ := exists_ne_zero_of_sum_ne_zero h5
    exact mem_biUnion.2 ⟨γ, mem_univ _, hψ2 γ p h6⟩
  refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
  rw [← sum_coe_sort (clusters (boxGraph L) K) fun γ ↦ #γ ^ 2]
  refine sum_le_sum fun γ _ ↦ ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul card_image_le card_image_le

/-! ### The weight of large components -/

/-- The numbers in `LGT.PlanarClusters.sum_bad_plane_le`. -/
theorem window_numbers_le {ℓ N : ℕ} {u : ℝ} (hℓ0 : (0 : ℝ) < ℓ) (hN : 1 ≤ N)
    (hx0 : 0 ≤ ((9 : ℕ) : ℝ) ^ 2 * u) (hx : ((9 : ℕ) : ℝ) ^ 2 * u ≤ 1 / (200 * N)) :
    (((9 : ℕ) : ℝ) ^ 2 * u) ^ ℓ ≤ Real.exp (-(ℓ / (2 * N))) ∧
      Real.exp (-((2 * ℓ : ℝ) ^ 2 / (4 * N) / ℓ) + (2 * ℓ) ^ 2 *
        (8 * (Real.exp 1 * (((9 : ℕ) : ℝ) ^ 2 * u))) / ℓ) ≤ Real.exp (-(ℓ / (2 * N))) := by
  have hN0 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  set w := ((9 : ℕ) : ℝ) ^ 2 * u with hw
  have h0 : w * (200 * N) ≤ 1 := (le_div_iff₀ (by positivity)).1 hx
  constructor
  · have h5 : w ≤ Real.exp (-(1 / 2)) := by
      have h6 := Real.add_one_le_exp (-(1 / 2 : ℝ))
      nlinarith
    refine (pow_le_pow_left₀ hx0 h5 ℓ).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h6 : (ℓ : ℝ) / (2 * N) ≤ ℓ / 2 := div_le_div_of_nonneg_left hℓ0.le two_pos (by linarith)
    linarith
  · refine Real.exp_le_exp.2 ?_
    have h6 : -((2 * ℓ : ℝ) ^ 2 / (4 * N) / ℓ) + (2 * ℓ) ^ 2 * (8 * (Real.exp 1 * w)) / ℓ =
        -(ℓ / N) + 32 * ℓ * (Real.exp 1 * w) := by
      field_simp
      ring
    rw [h6]
    have h7 : Real.exp 1 * w ≤ 3 * (1 / (200 * N)) :=
      mul_le_mul Real.exp_one_lt_three.le hx hx0 (by norm_num)
    have h8 : 32 * ℓ * (3 * (1 / (200 * N))) ≤ (ℓ : ℝ) / (2 * N) := by
      rw [show 32 * ℓ * (3 * (1 / (200 * (N : ℝ)))) = (ℓ : ℝ) / (2 * N) * (192 / 200) by
        field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 32 * (ℓ : ℝ))
    have h10 : (ℓ : ℝ) / N = 2 * (ℓ / (2 * N)) := by field_simp
    linarith

open scoped Classical in
/-- **Large components in one plane are improbable.** -/
theorem sum_bad_plane_le {ℓ : ℕ} [NeZero ℓ] {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {R : Ω → Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))} {Z u : ℝ} (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hbad : ∀ A, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 ^ 14 * N * u ≤ 1) :
    (∑ ω, if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), 2 * #γ < 2 * ℓ) ∧
        4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 < (2 * ℓ) ^ 2 then 0 else W ω) ≤
      3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N))) * Z := by
  have hdeg : ∀ v, (boxGraph (2 * ℓ)).degree v ≤ 9 := fun v ↦ by
    convert degree_boxGraph_le v
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hN0 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hx : ((9 : ℕ) : ℝ) ^ 2 * u ≤ 1 / (200 * N) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ N)]
  have hx2 : ((9 : ℕ) : ℝ) ^ 2 * u ≤ 1 / 200 :=
    hx.trans (div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith))
  have hx0 : 0 ≤ ((9 : ℕ) : ℝ) ^ 2 * u := by positivity
  have h1 := sum_large_cluster_le (G := boxGraph (2 * ℓ)) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (by norm_num) (by linarith) ℓ
  have h2 := sum_sq_clusters_le (G := boxGraph (2 * ℓ)) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (by norm_num) (by nlinarith) hℓ ((2 * ℓ) ^ 2 / (4 * N))
  have hcard : (Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) : ℝ) = (2 * ℓ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [hcard] at h1 h2
  have hV : (1 : ℝ) ≤ (2 * ℓ) ^ 2 := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
    nlinarith
  have h3 : ∀ ω, (if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), 2 * #γ < 2 * ℓ) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 < (2 * ℓ) ^ 2 then 0 else W ω) ≤
      (if ∃ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), ℓ ≤ #γ then W ω else 0) +
      (if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ≤ ℓ) ∧ ((2 * ℓ : ℝ) ^ 2 / (4 * N)) ≤
        ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), (#γ : ℝ) ^ 2 then W ω else 0) := fun ω ↦ by
    have g0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then W ω else 0 := fun P _ ↦ by
      split_ifs
      exacts [hW ω, le_rfl]
    by_cases h4 : (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), 2 * #γ < 2 * ℓ) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 < (2 * ℓ) ^ 2
    · rw [ite_eq_left h4]
      exact add_nonneg (g0 _) (g0 _)
    · rw [ite_eq_right h4]
      by_cases h5 : ∃ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), ℓ ≤ #γ
      · rw [ite_eq_left h5]
        exact le_add_of_nonneg_right (g0 _)
      · push Not at h5
        have h6 : (2 * ℓ) ^ 2 ≤ 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 :=
          not_lt.1 fun h ↦ h4 ⟨fun γ hγ ↦ by have := h5 γ hγ; omega, h⟩
        have h7 : (2 * ℓ : ℝ) ^ 2 ≤
            4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), (#γ : ℝ) ^ 2 := by exact_mod_cast h6
        have h8 : (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ≤ ℓ) ∧
            ((2 * ℓ : ℝ) ^ 2 / (4 * N)) ≤
              ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), (#γ : ℝ) ^ 2 :=
          ⟨fun γ hγ ↦ (h5 γ hγ).le, by
            rw [div_le_iff₀' (by positivity)]
            exact h7⟩
        rw [ite_eq_left h8]
        exact le_add_of_nonneg_left (g0 _)
  obtain ⟨h4, h5⟩ := window_numbers_le hℓ0 hN hx0 hx
  calc _ ≤ _ := sum_le_sum fun ω _ ↦ h3 ω
    _ ≤ 2 * (2 * ℓ) ^ 2 * Z * Real.exp (-(ℓ / (2 * N))) + Z * Real.exp (-(ℓ / (2 * N))) := by
        rw [sum_add_distrib]
        exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_left h5 hZ))
    _ ≤ _ := by
        have h6 : 0 ≤ Z * Real.exp (-(ℓ / (2 * N))) := by positivity
        nlinarith

end LGT.PlanarClusters

end
