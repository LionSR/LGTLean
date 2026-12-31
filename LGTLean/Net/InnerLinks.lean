/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells
import LGTLean.Net.LinkRemoval
import Mathlib.Algebra.CharP.Two

/-!
# The inner links of a box with fixed boundary

The box of `LGTLean/Net/CubicCells.lean`, where the direction `2` is the time. A cycle that has no
inner link in space, except possibly one at the middle vertex `x₀`, but has some inner link,
contains half of a line in time from the boundary to the height of `x₀`
(`LGT.CubicCells.exists_half_line`): a line in time can only end in the boundary or at `x₀`.

So in the box with fixed links in the boundary the couplings of the inner links can be taken away
from the mean of a plaquette, up to an error that contains the sum of the couplings in space and the
couplings in time to the power of the half height (`LGT.CubicCells.coupledMean_plaq_le`), and the
mean of a link at `x₀` without its own coupling is at most this error
(`LGT.CubicCells.coupledMean_link_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open Box Linking Ising

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-- The vertex of a column at a height. -/
def columnVertex (a : Fin (n 0 + 1)) (b : Fin (n 1 + 1)) (z : Fin (n 2 + 1)) : BoxVertex n
  | 0 => a
  | 1 => b
  | 2 => z

/-- The link in time above the height `z` in a column. -/
def timeLink (a : Fin (n 0 + 1)) (b : Fin (n 1 + 1)) (z : Fin (n 2)) : BoxLink n :=
  ⟨(columnVertex a b z.castSucc, 2), z.isLt⟩

theorem timeLink_injective (a : Fin (n 0 + 1)) (b : Fin (n 1 + 1)) :
    Function.Injective (timeLink (n := n) a b) := fun z z' h ↦ by
  have h1 := congrFun (congrArg (fun l : BoxLink n ↦ l.val.1) h) 2
  exact Fin.castSucc_injective _ h1

/-- The integer point of a column at a height. -/
def columnPoint (a b z : ℤ) : Fin 3 → ℤ := ![a, b, z]

theorem cellPoint_timeLink (a : Fin (n 0 + 1)) (b : Fin (n 1 + 1)) (z : Fin (n 2)) :
    cellPoint (timeLink a b z) = (columnPoint a b z, 2) :=
  Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) rfl

theorem columnPoint_sub_unit (a b z : ℤ) : columnPoint a b z - unit 2 = columnPoint a b (z - 1) :=
  (vec_sub_unit a b z).2.2

/-- A cycle has an even number of links at every point. -/
theorem sum_coeff_eq_zero {c : BoxLink n → 𝔽} (hc : c ∈ cycles 𝔽 linkSrc linkDst Set.univ)
    (y : Fin 3 → ℤ) : ∑ i, (coeff c (y, i) + coeff c (y - unit i, i)) = 0 := by
  rw [← diff_dotProduct]
  exact ((mem_cycles _ _).1 hc).2 _

/-- **Half of a line in time.** -/
theorem exists_half_line {c : BoxLink n → 𝔽} (hc : c ∈ cycles 𝔽 linkSrc linkDst Set.univ)
    {i : BoxLink n} (hi : ∀ j, 0 < (i.val.1 j : ℕ) ∧ (i.val.1 j : ℕ) < n j)
    (hspace : ∀ l, ¬IsBoundary l → l.val.2 ≠ 2 → l ≠ i → c l = 0)
    (hne : ∃ l, ¬IsBoundary l ∧ c l ≠ 0) :
    ∃ (a : Fin (n 0 + 1)) (b : Fin (n 1 + 1)),
      ((0 < (a : ℕ) ∧ (a : ℕ) < n 0) ∧ 0 < (b : ℕ) ∧ (b : ℕ) < n 1) ∧
        ((∀ z : Fin (n 2), (z : ℕ) < i.val.1 2 → c (timeLink a b z) ≠ 0) ∨
          ∀ z : Fin (n 2), (i.val.1 2 : ℕ) < z → c (timeLink a b z) ≠ 0) := by
  set h : ℕ := (i.val.1 2 : ℕ) with hh
  have hhn : h < n 2 := (hi 2).2
  -- no links in space at a point inside of the box that is not the middle
  have key : ∀ (y : Fin 3 → ℤ) (k : Fin 3), k ≠ 2 → (∀ j ≠ k, 0 < y j ∧ y j < n j) →
      (∃ j, j ≠ k ∧ y j ≠ i.val.1 j) → coeff c (y, k) = 0 := fun y k hk hy hyi ↦ by
    by_contra h1
    obtain ⟨l, hl, hl'⟩ := exists_of_coeff_ne_zero h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
    refine hl' (hspace l (fun ⟨j, hj, hj'⟩ ↦ ?_) hk fun h2 ↦ ?_)
    · have h2 := hy j hj
      dsimp only at h2
      omega
    · obtain ⟨j, -, hj⟩ := hyi
      exact hj (by rw [h2])
  have hstep : ∀ (a b z : ℤ), 0 < a ∧ a < n 0 → 0 < b ∧ b < n 1 → 0 < z → z < n 2 → z ≠ h →
      coeff c (columnPoint a b z, 2) = coeff c (columnPoint a b (z - 1), 2) :=
    fun a b z ha hb hz hz' hzh ↦ by
      have h1 := sum_coeff_eq_zero hc (columnPoint a b z)
      obtain ⟨e0, e1, -⟩ := vec_sub_unit a b z
      have hyi : ∀ (k : Fin 3), k ≠ 2 → ∀ y : Fin 3 → ℤ, y 2 = z →
          ∃ j, j ≠ k ∧ y j ≠ i.val.1 j := fun k hk y hy ↦ ⟨2, hk.symm, by rw [hy]; exact hzh⟩
      have k1 : coeff c (columnPoint a b z, 0) = 0 := key _ 0 (by decide) (fun j hj ↦ by
        fin_cases j
        exacts [(hj rfl).elim, hb, ⟨hz, hz'⟩]) (hyi 0 (by decide) _ rfl)
      have k2 : coeff c (columnPoint a b z - unit 0, 0) = 0 := by
        rw [columnPoint, e0]
        exact key _ 0 (by decide) (fun j hj ↦ by
          fin_cases j
          exacts [(hj rfl).elim, hb, ⟨hz, hz'⟩]) (hyi 0 (by decide) _ rfl)
      have k3 : coeff c (columnPoint a b z, 1) = 0 := key _ 1 (by decide) (fun j hj ↦ by
        fin_cases j
        exacts [ha, (hj rfl).elim, ⟨hz, hz'⟩]) (hyi 1 (by decide) _ rfl)
      have k4 : coeff c (columnPoint a b z - unit 1, 1) = 0 := by
        rw [columnPoint, e1]
        exact key _ 1 (by decide) (fun j hj ↦ by
          fin_cases j
          exacts [ha, (hj rfl).elim, ⟨hz, hz'⟩]) (hyi 1 (by decide) _ rfl)
      rw [Fin.sum_univ_three, k1, k2, k3, k4, columnPoint_sub_unit, add_zero, add_zero, zero_add]
        at h1
      exact CharTwo.add_eq_zero.1 h1
  -- the two halves of a column
  have hlow : ∀ (a b : ℤ), 0 < a ∧ a < n 0 → 0 < b ∧ b < n 1 → ∀ z : ℕ, z < h →
      coeff c (columnPoint a b z, 2) = coeff c (columnPoint a b 0, 2) := fun a b ha hb z ↦ by
    induction z with
    | zero => exact fun _ ↦ rfl
    | succ z ih =>
      intro hz
      rw [hstep a b _ ha hb (by omega) (by omega) (by omega), ← ih (by omega)]
      congr 3
      push_cast
      ring
  have hupp : ∀ (a b : ℤ), 0 < a ∧ a < n 0 → 0 < b ∧ b < n 1 → ∀ z : ℕ, h ≤ z → z < n 2 →
      coeff c (columnPoint a b z, 2) = coeff c (columnPoint a b h, 2) := fun a b ha hb z hz ↦ by
    induction z, hz using Nat.le_induction with
    | base => exact fun _ ↦ rfl
    | succ z hz ih =>
      intro hz'
      rw [hstep a b _ ha hb (by omega) (by omega) (by omega), ← ih (by omega)]
      congr 3
      push_cast
      ring
  -- one link in time of an inner column is enough
  have hcol : ∀ (a : Fin (n 0 + 1)) (b : Fin (n 1 + 1)),
      ((0 < (a : ℕ) ∧ (a : ℕ) < n 0) ∧ 0 < (b : ℕ) ∧ (b : ℕ) < n 1) → ∀ z : ℕ, z < n 2 →
        coeff c (columnPoint a b z, 2) ≠ 0 →
          (∀ z : Fin (n 2), (z : ℕ) < h → c (timeLink a b z) ≠ 0) ∨
            ∀ z : Fin (n 2), h < (z : ℕ) → c (timeLink a b z) ≠ 0 := fun a b hab z hz h1 ↦ by
    have ha : (0 : ℤ) < (a : ℕ) ∧ ((a : ℕ) : ℤ) < n 0 := by omega
    have hb : (0 : ℤ) < (b : ℕ) ∧ ((b : ℕ) : ℤ) < n 1 := by omega
    rcases lt_or_ge z h with h2 | h2
    · refine .inl fun z' hz' ↦ ?_
      rw [← coeff_cellPoint c, cellPoint_timeLink, hlow _ _ ha hb _ hz', ← hlow _ _ ha hb _ h2]
      exact h1
    · refine .inr fun z' hz' ↦ ?_
      rw [← coeff_cellPoint c, cellPoint_timeLink, hupp _ _ ha hb _ hz'.le z'.isLt,
        ← hupp _ _ ha hb _ h2 hz]
      exact h1
  obtain ⟨l, hl, hcl⟩ := hne
  by_cases hl2 : l.val.2 = 2
  · -- a link in time
    have h1 : ∀ j ≠ 2, 0 < (l.val.1 j : ℕ) ∧ (l.val.1 j : ℕ) < n j := fun j hj ↦ by
      have h2 := (l.val.1 j).isLt
      by_contra h3
      exact hl ⟨j, by rwa [hl2], by omega⟩
    have hz : (l.val.1 2 : ℕ) < n 2 := by
      have := l.property
      rwa [hl2] at this
    refine ⟨l.val.1 0, l.val.1 1, ⟨h1 0 (by decide), h1 1 (by decide)⟩,
      hcol _ _ ⟨h1 0 (by decide), h1 1 (by decide)⟩ (l.val.1 2) hz ?_⟩
    have h2 : cellPoint l =
        (columnPoint (l.val.1 0 : ℕ) (l.val.1 1 : ℕ) (l.val.1 2 : ℕ), 2) :=
      Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) hl2
    rwa [← coeff_cellPoint c, h2] at hcl
  · -- the link `i` in space
    have hli : l = i := by
      by_contra h1
      exact hcl (hspace l hl hl2 h1)
    subst hli
    have hab := And.intro (hi 0) (hi 1)
    refine ⟨l.val.1 0, l.val.1 1, hab, ?_⟩
    have h1 := sum_coeff_eq_zero hc (cellPoint l).1
    have hy : (cellPoint l).1 = columnPoint (l.val.1 0 : ℕ) (l.val.1 1 : ℕ) h :=
      funext fun j ↦ by fin_cases j <;> rfl
    have hin : ∀ j, 0 < (cellPoint l).1 j ∧ (cellPoint l).1 j < n j := fun j ↦ by
      have := hi j
      change (0 : ℤ) < (l.val.1 j : ℕ) ∧ ((l.val.1 j : ℕ) : ℤ) < n j
      omega
    -- the other links in space at the middle
    have k1 : ∀ k, k ≠ 2 → coeff c ((cellPoint l).1 - unit k, k) = 0 := fun k hk ↦ by
      by_contra h2
      obtain ⟨l', hl', hc'⟩ := exists_of_coeff_ne_zero h2
      obtain ⟨h3, h4⟩ := Prod.mk.inj hl'
      refine hc' (hspace l' (fun ⟨j, hj, hj'⟩ ↦ ?_) (by rwa [← h4] at hk) fun h5 ↦ ?_)
      · rw [h4] at hj
        have h6 := congrFun h3 j
        have h7 := hin j
        simp only [Pi.sub_apply, unit, Pi.single_eq_of_ne hj, sub_zero] at h6
        rw [← h6] at h7
        omega
      · have h6 := congrFun h3 k
        rw [h5] at h6
        simp only [unit, cellPoint, Pi.sub_apply, Pi.single_eq_same] at h6
        omega
    have k2 : ∀ k, k ≠ 2 → k ≠ l.val.2 → coeff c ((cellPoint l).1, k) = 0 := fun k hk hkl ↦ by
      by_contra h2
      obtain ⟨l', hl', hc'⟩ := exists_of_coeff_ne_zero h2
      obtain ⟨h3, h4⟩ := Prod.mk.inj hl'
      refine hc' (hspace l' (fun ⟨j, hj, hj'⟩ ↦ ?_) (by rwa [← h4] at hk) fun h5 ↦ ?_)
      · have h6 := congrFun h3 j
        have h7 := hin j
        rw [← h6] at h7
        omega
      · exact hkl (by rw [← h4, h5])
    have k3 : coeff c ((cellPoint l).1, l.val.2) = c l := coeff_cellPoint c l
    have h2 : coeff c ((cellPoint l).1, 2) + coeff c ((cellPoint l).1 - unit 2, 2) ≠ 0 :=
        fun h2 ↦ by
      rw [Fin.sum_univ_three, h2, add_zero, k1 0 (by decide), k1 1 (by decide), add_zero,
        add_zero] at h1
      obtain h3 | h3 | h3 : l.val.2 = 0 ∨ l.val.2 = 1 ∨ l.val.2 = 2 := by
        generalize l.val.2 = k
        revert k
        decide
      · rw [k2 1 (by decide) (by rw [h3]; decide), add_zero, ← h3, k3] at h1
        exact hcl h1
      · rw [k2 0 (by decide) (by rw [h3]; decide), zero_add, ← h3, k3] at h1
        exact hcl h1
      · exact hl2 h3
    rw [hy, columnPoint_sub_unit] at h2
    have h0 : 0 < h := (hi 2).1
    by_cases h3 : coeff c (columnPoint (l.val.1 0 : ℕ) (l.val.1 1 : ℕ) h, 2) = 0
    · rw [h3, zero_add] at h2
      refine hcol _ _ hab (h - 1) (by omega) ?_
      rwa [show ((h - 1 : ℕ) : ℤ) = h - 1 by omega]
    · exact hcol _ _ hab h hhn h3

/-! ### The couplings of the inner links -/

/-- The boundary of a chain of plaquettes and links. -/
theorem chainBoundary_boxSet (f : BoxPlaq n ⊕ BoxLink n → 𝔽) :
    chainBoundary (boxSet n) f = boxBoundary n (f ∘ .inl) + f ∘ .inr := by
  rw [boxBoundary_eq_chainBoundary, chainBoundary, Fintype.sum_sum_type]
  congr 1
  funext l
  rw [Finset.sum_apply]
  simp [boxSet, indicatorTwo]

/-- The links of a chain whose boundary is that of a plaquette form a cycle. -/
theorem links_mem_cycles {f : BoxPlaq n ⊕ BoxLink n → 𝔽} {S : BoxPlaq n → 𝔽}
    {c : BoxLink n → 𝔽} (h : chainBoundary (boxSet n) f = boxBoundary n S + c) :
    f ∘ Sum.inr + c ∈ cycles 𝔽 linkSrc linkDst (Set.univ : Set (BoxLink n)) := by
  rw [← range_boxBoundary]
  refine ⟨f ∘ .inl + S, ?_⟩
  rw [chainBoundary_boxSet] at h
  have h2 : ∀ x : BoxLink n → 𝔽, x + x = 0 := fun x ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
  rw [map_add]
  calc boxBoundary n (f ∘ .inl) + boxBoundary n S
      = (boxBoundary n (f ∘ .inl) + f ∘ .inr) + (f ∘ .inr + boxBoundary n S) := by
        rw [add_assoc, ← add_assoc (f ∘ .inr) (f ∘ .inr), h2, zero_add]
    _ = f ∘ .inr + c + (boxBoundary n S + boxBoundary n S) := by rw [h]; abel
    _ = f ∘ .inr + c := by rw [h2, add_zero]

/-- The inner links in space, and the two halves of the inner columns below and above the height
`h`. -/
def obstacle (h : ℕ) : BoxLink n ⊕ (Fin (n 0 + 1) × Fin (n 1 + 1)) × Bool →
    Finset (BoxPlaq n ⊕ BoxLink n)
  | .inl l => {.inr l}
  | .inr (ab, false) => (univ.filter fun z : Fin (n 2) ↦ (z : ℕ) < h).map
      ⟨fun z ↦ .inr (timeLink ab.1 ab.2 z), Sum.inr_injective.comp (timeLink_injective _ _)⟩
  | .inr (ab, true) => (univ.filter fun z : Fin (n 2) ↦ h < (z : ℕ)).map
      ⟨fun z ↦ .inr (timeLink ab.1 ab.2 z), Sum.inr_injective.comp (timeLink_injective _ _)⟩

/-- The index set of the obstacles: inner links in space and inner columns. -/
def IsObstacle : BoxLink n ⊕ (Fin (n 0 + 1) × Fin (n 1 + 1)) × Bool → Prop
  | .inl l => ¬IsBoundary l ∧ l.val.2 ≠ 2
  | .inr (ab, _) => (0 < (ab.1 : ℕ) ∧ (ab.1 : ℕ) < n 0) ∧ 0 < (ab.2 : ℕ) ∧ (ab.2 : ℕ) < n 1

instance (x : BoxLink n ⊕ (Fin (n 0 + 1) × Fin (n 1 + 1)) × Bool) : Decidable (IsObstacle x) := by
  rcases x with l | ⟨ab, b⟩ <;> unfold IsObstacle <;> infer_instance

/-- **An inner link in a cycle needs an obstacle.** The cycle is `f`, or `f` and the link `i` at the
middle, on the links. -/
theorem exists_obstacle {f : BoxPlaq n ⊕ BoxLink n → 𝔽} {c : BoxLink n → 𝔽}
    (hc : c ∈ cycles 𝔽 linkSrc linkDst Set.univ) {i : BoxLink n}
    (hi : ∀ j, 0 < (i.val.1 j : ℕ) ∧ (i.val.1 j : ℕ) < n j) (hfc : ∀ l ≠ i, f (.inr l) = c l)
    (hne : ∃ l, ¬IsBoundary l ∧ c l ≠ 0) :
    ∃ x ∈ univ.filter IsObstacle, ∀ e ∈ obstacle (i.val.1 2) x, f e ≠ 0 := by
  by_cases h1 : ∀ l, ¬IsBoundary l → l.val.2 ≠ 2 → l ≠ i → c l = 0
  · obtain ⟨a, b, hab, h2⟩ := exists_half_line hc hi h1 hne
    have hti : ∀ z : Fin (n 2), (z : ℕ) ≠ i.val.1 2 → timeLink a b z ≠ i := fun z hz h3 ↦
      hz (by rw [← h3]; rfl)
    rcases h2 with h2 | h2
    · refine ⟨.inr ((a, b), false), mem_filter.2 ⟨mem_univ _, hab⟩, fun e he ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := mem_map.1 he
      have hz := (mem_filter.1 hz).2
      change f (.inr (timeLink a b z)) ≠ 0
      rw [hfc _ (hti z (by omega))]
      exact h2 z hz
    · refine ⟨.inr ((a, b), true), mem_filter.2 ⟨mem_univ _, hab⟩, fun e he ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := mem_map.1 he
      have hz := (mem_filter.1 hz).2
      change f (.inr (timeLink a b z)) ≠ 0
      rw [hfc _ (hti z (by omega))]
      exact h2 z hz
  · push Not at h1
    obtain ⟨l, hl, hl2, hli, h2⟩ := h1
    refine ⟨.inl l, mem_filter.2 ⟨mem_univ _, hl, hl2⟩, fun e he ↦ ?_⟩
    rw [mem_singleton.1 he, hfc l hli]
    exact h2

/-- The inner links of the box. -/
def innerLinks (n : Fin 3 → ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  (univ.filter fun l : BoxLink n ↦ ¬IsBoundary l).map ⟨.inr, Sum.inr_injective⟩

/-- The error if the couplings of the inner links are at most `a` in space and at most `q` in time,
and `h` is the height of the middle. -/
def linkError (n : Fin 3 → ℕ) (h : ℕ) (a q : ℝ) : ℝ :=
  Fintype.card (BoxLink n) * a + ((n 0 + 1) * (n 1 + 1) : ℕ) * (q ^ h + q ^ (n 2 - 1 - h))

theorem sum_obstacle_le {t : BoxPlaq n ⊕ BoxLink n → ℝ} (ht : ∀ e, 0 ≤ t e) {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hta : ∀ l, ¬IsBoundary l → l.val.2 ≠ 2 → t (.inr l) ≤ a)
    (htq : ∀ l, ¬IsBoundary l → l.val.2 = 2 → t (.inr l) ≤ q) {h : ℕ} (hh : h < n 2) :
    ∑ x ∈ univ.filter IsObstacle, ∏ e ∈ obstacle (n := n) h x, t e ≤ linkError n h a q := by
  have hcol : ∀ (ab : Fin (n 0 + 1) × Fin (n 1 + 1)) (z : Fin (n 2)),
      ((0 < (ab.1 : ℕ) ∧ (ab.1 : ℕ) < n 0) ∧ 0 < (ab.2 : ℕ) ∧ (ab.2 : ℕ) < n 1) →
        t (.inr (timeLink ab.1 ab.2 z)) ≤ q := fun ab z hab ↦ by
    refine htq _ (fun ⟨j, hj, hj'⟩ ↦ ?_) rfl
    change j ≠ 2 at hj
    change (columnVertex ab.1 ab.2 z.castSucc j : ℕ) = 0 ∨
      (columnVertex ab.1 ab.2 z.castSucc j : ℕ) = n j at hj'
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by
      clear hj hj'
      revert j
      decide
    · change (ab.1 : ℕ) = 0 ∨ (ab.1 : ℕ) = n 0 at hj'
      omega
    · change (ab.2 : ℕ) = 0 ∨ (ab.2 : ℕ) = n 1 at hj'
      omega
    · exact hj rfl
  have hlow : (univ.filter fun z : Fin (n 2) ↦ (z : ℕ) < h).card = h := by
    rw [Fin.card_filter_val_lt, min_eq_right hh.le]
  have hupp : (univ.filter fun z : Fin (n 2) ↦ h < (z : ℕ)).card = n 2 - 1 - h := by
    have h1 : (univ.filter fun z : Fin (n 2) ↦ h < (z : ℕ)) = Ioi (⟨h, hh⟩ : Fin (n 2)) := by
      ext z
      simp [Fin.lt_def]
    rw [h1, Fin.card_Ioi]
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul univ _ a fun l _ ↦ ?_).trans (by rw [card_univ, nsmul_eq_mul])
    split_ifs with h1
    · rw [obstacle, prod_singleton]
      exact hta l h1.1 h1.2
    · exact ha
  · refine (sum_le_card_nsmul univ _ (q ^ h + q ^ (n 2 - 1 - h)) fun ab _ ↦ ?_).trans
      (by rw [card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    rw [Fintype.sum_bool, add_comm]
    by_cases h1 : (0 < (ab.1 : ℕ) ∧ (ab.1 : ℕ) < n 0) ∧ 0 < (ab.2 : ℕ) ∧ (ab.2 : ℕ) < n 1
    · rw [ite_eq_left (show IsObstacle (.inr (ab, false)) from h1),
        ite_eq_left (show IsObstacle (.inr (ab, true)) from h1), obstacle, obstacle, prod_map,
        prod_map]
      refine add_le_add ?_ ?_
      · refine (prod_le_prod₀ (fun z _ ↦ ht _) fun z _ ↦ hcol ab z h1).trans ?_
        rw [prod_const, hlow]
      · refine (prod_le_prod₀ (fun z _ ↦ ht _) fun z _ ↦ hcol ab z h1).trans ?_
        rw [prod_const, hupp]
    · rw [ite_eq_right (show ¬IsObstacle (.inr (ab, false)) from h1),
        ite_eq_right (show ¬IsObstacle (.inr (ab, true)) from h1), add_zero]
      positivity

/-- **The inner links can be taken away from the mean of a plaquette.** -/
theorem coupledMean_plaq_le {t : BoxPlaq n ⊕ BoxLink n → ℝ} (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e ≤ 1) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hta : ∀ l, ¬IsBoundary l → l.val.2 ≠ 2 → t (.inr l) ≤ a)
    (htq : ∀ l, ¬IsBoundary l → l.val.2 = 2 → t (.inr l) ≤ q) {x₀ : BoxVertex n}
    (hx₀ : ∀ j, 0 < (x₀ j : ℕ) ∧ (x₀ j : ℕ) < n j) (p : BoxPlaq n) :
    coupledMean (boxSet n) t (spin (boxSet n (.inl p))) ≤
      coupledMean (boxSet n) (without (innerLinks n) t) (spin (boxSet n (.inl p))) +
        linkError n (x₀ 2) a q := by
  refine (coupledMean_le_removal ht ht1 (innerLinks n) (univ.filter IsObstacle)
    (obstacle (x₀ 2)) fun f hf hB ↦ ?_).trans
      (add_le_add le_rfl (sum_obstacle_le ht ha hq hta htq (hx₀ 2).2))
  have h1 : boxBoundary n (Pi.single p 1) = indicatorTwo (boxSet n (.inl p)) := funext fun l ↦ by
    rw [boxBoundary_apply, sum_eq_single p (fun p' _ hp' ↦ by rw [Pi.single_eq_of_ne hp', zero_mul])
      fun h ↦ (h (mem_univ p)).elim, Pi.single_eq_same, one_mul]
  have hc := links_mem_cycles (S := Pi.single p 1) (c := 0) (hf.trans (by rw [h1, add_zero]))
  rw [add_zero] at hc
  refine exists_obstacle hc (i := ⟨(x₀, 2), (hx₀ 2).2⟩) hx₀ (fun _ _ ↦ rfl) ?_
  obtain ⟨e, he, hfe⟩ := hB
  obtain ⟨l, hl, rfl⟩ := mem_map.1 he
  exact ⟨l, (mem_filter.1 hl).2, hfe⟩

/-- **The mean of a link at the middle** without its own coupling is small. -/
theorem coupledMean_link_le {t : BoxPlaq n ⊕ BoxLink n → ℝ} (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e ≤ 1) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hta : ∀ l, ¬IsBoundary l → l.val.2 ≠ 2 → t (.inr l) ≤ a)
    (htq : ∀ l, ¬IsBoundary l → l.val.2 = 2 → t (.inr l) ≤ q) {i : BoxLink n}
    (hi : ∀ j, 0 < (i.val.1 j : ℕ) ∧ (i.val.1 j : ℕ) < n j) (hti : t (.inr i) = 0) :
    coupledMean (boxSet n) t (spin (boxSet n (.inr i))) ≤ linkError n (i.val.1 2) a q := by
  refine (coupledMean_le_of_contains ht ht1 (univ.filter IsObstacle)
    (obstacle (i.val.1 2)) fun f hf hf0 ↦ ?_).trans (sum_obstacle_le ht ha hq hta htq (hi 2).2)
  have hc := links_mem_cycles (S := 0) (c := Pi.single i 1) (hf.trans (by
    rw [map_zero, zero_add]
    exact indicatorTwo_singleton i))
  refine exists_obstacle hc hi (fun l hl ↦ ?_) ⟨i, fun ⟨j, _, hj⟩ ↦ ?_, ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
    rfl
  · have := hi j
    omega
  · rw [Pi.add_apply, Pi.single_eq_same, Function.comp_apply, hf0 _ hti, zero_add]
    exact one_ne_zero

end LGT.CubicCells

end
